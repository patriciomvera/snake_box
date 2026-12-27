import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s37536 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3424567) (lf 155655) (lf 155655)) (node (lf 1433647) (lf 1135030264486920288) (lf 1433647) (lf 1433647)) (node (lf 98531217821732469624815622) (lf 999897534305124384) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1117024664420122792) (lf 8781541979780278698016) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 116560313417880) (lf 3359079) (lf 116560313417880) (lf 116560313417880)) (node (lf 1466515) (lf 138554572406908) (lf 1466515) (lf 1466515)) (node (lf 14295916741) (lf 891820483057057843) (lf 14295916741) (lf 14295916741)) (node (lf 132507192107185) (lf 1071960072789819452) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1302559) (lf 878307490654584856) (lf 1302559) (lf 1302559)) (node (lf 105016045559963) (lf 6641611585233067819048) (lf 105016045559963) (lf 105016045559963)) (node (lf 16846119067) (lf 1071978764487606323) (lf 16846119067) (lf 16846119067)) (lf 16980599019)) (node (node (lf 106113677861009) (lf 954870335063883822) (lf 106113677861009) (lf 106113677861009)) (node (lf 4228341791) (lf 693632411363393550) (lf 4228341791) (lf 4228341791)) (node (lf 123710025212065) (lf 6936768489915630878746) (lf 123710025212065) (lf 123710025212065)) (lf 3252619))) (node (node (node (lf 13355901063) (lf 3547567) (lf 13355901063) (lf 13355901063)) (node (lf 131404458762415) (lf 1144050657881211000) (lf 131404458762415) (lf 131404458762415)) (node (lf 876635) (lf 891811144321777712) (lf 876635) (lf 876635)) (node (lf 16846282987) (lf 846773492338098224) (lf 16846282987) (lf 16846282987))) (node (node (lf 1261038684137005078) (lf 3391859) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 466995) (lf 9150422813661565763608) (lf 466995) (lf 466995)) (node (lf 14430134471) (lf 1062957272185798724) (lf 14430134471) (lf 14430134471)) (node (lf 2056403) (lf 891820486949388356) (lf 2056403) (lf 2056403))) (node (node (lf 88521357582479) (lf 963877533110681628) (lf 88521357582479) (lf 88521357582479)) (node (lf 33539064438813) (lf 9150422829054728552500) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103322218701) (lf 720654011073822734) (lf 139103322218701) (lf 139103322218701)) (lf 70926889361469)) (node (node (lf 15302230184) (lf 1144021519816441908) (lf 15302230184) (lf 15302230184)) (node (lf 35738221944865) (lf 990869989521514510) (lf 35738221944865) (lf 35738221944865)) (node (lf 15906676963) (lf 846761400931418138) (lf 15906676963) (lf 15906676963)) (lf 3162383))) (node (node (node (lf 96216999387271) (lf 3178833) (lf 96216999387271) (lf 96216999387271)) (node (lf 1369129474381430828) (lf 963857191340261406) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 129757137707204) (lf 96765613596720) (lf 129757137707204) (lf 129757137707204)) (node (lf 139104396091621) (lf 8707755012281399296048) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10404369013426501148690) (lf 3473789) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1466519) (lf 9297933718055750565916) (lf 1466519) (lf 1466519)) (node (lf 15101239449) (lf 1071965574978715718) (lf 15101239449) (lf 15101239449)) (node (lf 16712114405) (lf 990900775847329862) (lf 16712114405) (lf 16712114405))) (node (node (lf 8191210140627843072142) (lf 1026927928028200990) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 95509714816837451367415836) (lf 1080987068756918336) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 69825364451359) (lf 8117414147233648443406) (lf 69825364451359) (lf 69825364451359)) (lf 1139548161054703804)) (node (node (lf 3288670247) (lf 1026927930309902400) (lf 3288670247) (lf 3288670247)) (node (lf 106115557105825) (lf 1112497969947000858) (lf 106115557105825) (lf 106115557105825)) (node (lf 1892455) (lf 8707854079378573721626) (lf 1892455) (lf 1892455)) (lf 3391773))) (node (node (node (lf 1204243) (lf 3539287) (lf 1204243) (lf 1204243)) (node (lf 132504104607913) (lf 954873081829687368) (lf 132504104607913) (lf 132504104607913)) (node (lf 14698586323) (lf 990895284127760444) (lf 14698586323) (lf 14698586323)) (node (lf 1648386740300103726) (lf 7305793462074738245692) (lf 1648386740300103726) (lf 1648386740300103726))) (node (node (lf 4093911069) (lf 109964250185800) (lf 4093911069) (lf 4093911069)) (node (lf 8120639513) (lf 6862999530218191224862) (lf 8120639513) (lf 8120639513)) (node (lf 6241869907) (lf 130849266335795) (lf 6241869907) (lf 6241869907)) (node (lf 2023655) (lf 122054381387856) (lf 2023655) (lf 2023655))) (node (node (lf 10625756967207516209176) (lf 1135014319756378152) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 139101174472861) (lf 9298167937122211463254) (lf 139101174472861) (lf 139101174472861)) (node (lf 9371954918371161129118) (lf 1062927584633421838) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 9408965512754617893054)) (node (node (lf 1417261) (lf 1008922877850550356) (lf 1417261) (lf 1417261)) (node (lf 1613893) (lf 846764694902824992) (lf 1613893) (lf 1613893)) (node (lf 16712081639) (lf 846764696245076000) (lf 16712081639) (lf 16712081639)) (lf 3391789)))) (node (node (node (node (lf 1204359) (lf 3359035) (lf 1204359) (lf 1204359)) (node (lf 61026049777679) (lf 131956697751652) (lf 61026049777679) (lf 61026049777679)) (node (lf 8486430125394151096454) (lf 1062937480976498720) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117024664285675688) (lf 1062937480238071840) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 2080563207) (lf 3178861) (lf 2080563207) (lf 2080563207)) (node (lf 11363716799950966136882) (lf 6862891440528599253016) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16443416773) (lf 107757508788275) (lf 16443416773) (lf 16443416773)) (node (lf 1007733) (lf 8781641074365243818044) (lf 1007733) (lf 1007733))) (node (node (lf 18144022421519) (lf 1026927927625547800) (lf 18144022421519) (lf 18144022421519)) (node (lf 138001394393243) (lf 9298167911833444024360) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725718605853) (lf 129750962987116) (lf 68725718605853) (lf 68725718605853)) (lf 17114816731)) (node (node (lf 7084274890716363292816) (lf 1116999921649516590) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 12953575611) (lf 792711603165724686) (lf 12953575611) (lf 12953575611)) (node (lf 6913040483) (lf 8117360110635189665818) (lf 6913040483) (lf 6913040483)) (lf 3547567))) (node (node (node (lf 145138219417606) (lf 3260741) (lf 145138219417606) (lf 145138219417606)) (node (lf 12819226767) (lf 774704907478728732) (lf 12819226767) (lf 12819226767)) (node (lf 1794253) (lf 96765009854512) (lf 1794253) (lf 1794253)) (node (lf 1941613) (lf 8781496952580097933360) (lf 1941613) (lf 1941613))) (node (node (lf 12416458905) (lf 3252619) (lf 12416458905) (lf 12416458905)) (node (lf 417831) (lf 1080987066072563736) (lf 417831) (lf 417831)) (node (lf 122609976631495) (lf 1112519962998456388) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007157) (lf 1071964470836330564) (lf 2007157) (lf 2007157))) (node (node (lf 122608365609119) (lf 1035935127148740636) (lf 122608365609119) (lf 122608365609119)) (node (lf 35738221977629) (lf 1080987067951611956) (lf 35738221977629) (lf 35738221977629)) (node (lf 139103053652125) (lf 6936768483318561112078) (lf 139103053652125) (lf 139103053652125)) (lf 114852675792889672658288700)) (node (node (lf 1368103) (lf 963877535123947578) (lf 1368103) (lf 1368103)) (node (lf 70922862469153) (lf 1062927584633184270) (lf 70922862469153) (lf 70922862469153)) (node (lf 15906676963) (lf 8191237158922709663770) (lf 15906676963) (lf 15906676963)) (lf 3293455))) (node (node (node (lf 783713206245908614) (lf 3342673) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 132503030849709) (lf 1008898685172187176) (lf 132503030849709) (lf 132503030849709)) (node (lf 16040845519) (lf 882808885621522483) (lf 16040845519) (lf 16040845519)) (node (lf 139104127590573) (lf 999895880608383024) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 120409073901723) (lf 3441023) (lf 120409073901723) (lf 120409073901723)) (node (lf 2023575) (lf 8412526031313100505116) (lf 2023575) (lf 2023575)) (node (lf 16711950537) (lf 135802974634054) (lf 16711950537) (lf 16711950537)) (node (lf 16980549845) (lf 108860241739846) (lf 16980549845) (lf 16980549845))) (node (node (lf 35736342749213) (lf 1144021518340046878) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115557187741) (lf 1144046259633373248) (lf 106115557187741) (lf 106115557187741)) (node (lf 12913288357932669026334) (lf 846754803861651470) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 2089087)) (node (node (lf 1384615) (lf 1135014321366990912) (lf 1384615) (lf 1384615)) (node (lf 869299194305118368) (lf 990876586591281178) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 13208400238163494748198) (lf 1062934183045595162) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3440927))) (node (node (node (lf 1237139) (lf 3342685) (lf 1237139) (lf 1237139)) (node (lf 8855301943827497320616) (lf 131954818285640) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 51132995625029) (lf 999902479355985980) (lf 51132995625029) (lf 51132995625029)) (node (lf 132507192058031) (lf 8707746011679214305340) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10478164998020239958042) (lf 125357412974692) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 16711622837) (lf 9297969747952281223198) (lf 16711622837) (lf 16711622837)) (node (lf 8255168603) (lf 8590590003) (lf 8255168603) (lf 8255168603)) (node (lf 1693419988264583224) (lf 8707863122861712195676) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 88521357598865) (lf 900827139401121836) (lf 88521357598865) (lf 88521357598865)) (node (lf 139100905906333) (lf 9298194964217533874272) (lf 139100905906333) (lf 139100905906333)) (node (lf 53332690051153) (lf 8707863079980758712334) (lf 53332690051153) (lf 53332690051153)) (lf 70927023808609)) (node (node (lf 7315365933) (lf 1135023667417153620) (lf 7315365933) (lf 7315365933)) (node (lf 1459221260487139394) (lf 882803943993278496) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16711999657) (lf 8781496943784004911136) (lf 16711999657) (lf 16711999657)) (lf 3457327)))) (node (node (node (node (lf 1105927) (lf 3506491) (lf 1105927) (lf 1105927)) (node (lf 91277957943850287122137102) (lf 131956831969382) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 44535120453701) (lf 87969520574496) (lf 44535120453701) (lf 44535120453701)) (node (lf 8255283307) (lf 8707854082677108604960) (lf 8255283307) (lf 8255283307))) (node (node (lf 14429642899) (lf 3162479) (lf 14429642899) (lf 14429642899)) (node (lf 12685090997) (lf 9297861658262689251352) (lf 12685090997) (lf 12685090997)) (node (lf 14832804037) (lf 990899676335603763) (lf 14832804037) (lf 14832804037)) (node (lf 1007667) (lf 999902479959965756) (lf 1007667) (lf 1007667))) (node (node (lf 52228882915343) (lf 1144021517937393688) (lf 52228882915343) (lf 52228882915343)) (node (lf 1548349) (lf 1144046258291195948) (lf 1548349) (lf 1548349)) (node (lf 68725718556701) (lf 6493947546356924235790) (lf 68725718556701) (lf 68725718556701)) (lf 9372081034554964132026)) (node (node (lf 8265006124671624741008) (lf 900827139937992756) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12819325103) (lf 882803942785318926) (lf 12819325103) (lf 12819325103)) (node (lf 15504023779) (lf 792718205402873882) (lf 15504023779) (lf 15504023779)) (lf 3227913))) (node (node (node (lf 2195484) (lf 3211591) (lf 2195484) (lf 2195484)) (node (lf 131404458745999) (lf 1008892088102420508) (lf 131404458745999) (lf 131404458745999)) (node (lf 1925327) (lf 990888683031461936) (lf 1925327) (lf 1925327)) (node (lf 1639378441399517284) (lf 8117450194722365145136) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1269787) (lf 3449251) (lf 1269787) (lf 1269787)) (node (lf 93696104730989123072213014) (lf 6641539521041959993372) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711868629) (lf 135802840416324) (lf 16711868629) (lf 16711868629)) (node (lf 8121131061) (lf 8781641078763290329156) (lf 8121131061) (lf 8121131061))) (node (node (lf 122606218076303) (lf 1135014318951071772) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723839311901) (lf 1080969476167958586) (lf 68723839311901) (lf 68723839311901)) (node (lf 9298167940976811278492) (lf 8117360104038119899150) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 139105067180253)) (node (node (lf 6912532515) (lf 131954483085370) (lf 6912532515) (lf 6912532515)) (node (lf 96718788228421268288176160) (lf 98415821193230) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1941733) (lf 891797393983979546) (lf 1941733) (lf 1941733)) (lf 3408153))) (node (node (node (lf 927837191354310790) (lf 3473749) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 106114751783057) (lf 131953073455150) (lf 106114751783057) (lf 106114751783057)) (node (lf 184724396580936) (lf 891816085010481203) (lf 184724396580936) (lf 184724396580936)) (node (lf 9298240007368015970476) (lf 8191345257408394657840) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 981886983818403986) (lf 107212988088350) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 3825639465) (lf 8265006121918684200988) (lf 3825639465) (lf 3825639465)) (node (lf 1117015867253227720) (lf 135804450734160) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 16443416757) (lf 999907977518104646) (lf 16443416757) (lf 16443416757))) (node (node (lf 53330676293663) (lf 900827139132686376) (lf 53330676293663) (lf 53330676293663)) (node (lf 139100906021045) (lf 9298167929425630068808) (lf 139100906021045) (lf 139100906021045)) (node (lf 123710025162911) (lf 8191237152325639897102) (lf 123710025162911) (lf 123710025162911)) (lf 140204578824415)) (node (node (lf 1515689) (lf 1008916280780783688) (lf 1515689) (lf 1515689)) (node (lf 565315) (lf 1071941381091909658) (lf 565315) (lf 565315)) (node (lf 16040911047) (lf 792721500716531744) (lf 16040911047) (lf 16040911047)) (lf 3326241))) (node (node (node (lf 14161240211) (lf 3342687) (lf 14161240211) (lf 14161240211)) (node (lf 8855301943827363070096) (lf 1026943870007279712) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1531287651155091538) (lf 1062952874139287612) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 140203773452463) (lf 8117459208518689669180) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12684861595) (lf 136352529252472) (lf 12684861595) (lf 12684861595)) (node (lf 16711622825) (lf 8265006123018195828766) (lf 16711622825) (lf 16711622825)) (node (lf 14967087323) (lf 999920075568562268) (lf 14967087323) (lf 14967087323)) (node (lf 2039993) (lf 8781713150650979549278) (lf 2039993) (lf 2039993))) (node (node (lf 123705863954577) (lf 1026927928967725100) (lf 123705863954577) (lf 123705863954577)) (node (lf 9298010295745849426076) (lf 1135043461646352504) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 53332689952801) (lf 6936696432321592819738) (lf 53332689952801) (lf 53332689952801)) (lf 70926889590849)) (node (node (lf 15906250925) (lf 131955758227542) (lf 15906250925) (lf 15906250925)) (node (lf 1026932878649893058) (lf 891811143248035872) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16711983305) (lf 8117450185926272122912) (lf 16711983305) (lf 16711983305)) (lf 3375413)))) (node (node (node (node (lf 4764852231) (lf 3375425) (lf 4764852231) (lf 4764852231)) (node (lf 16040468655) (lf 136355549569144) (lf 16040468655) (lf 16040468655)) (node (lf 13490512069) (lf 1112492473865175088) (lf 13490512069) (lf 13490512069)) (node (lf 15906726115) (lf 8781713116566119088160) (lf 15906726115) (lf 15906726115))) (node (node (lf 7895918115861830975622) (lf 3309935) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548469) (lf 8486313005409049673752) (lf 1548469) (lf 1548469)) (node (lf 12618104422856248672278) (lf 999906881429028932) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2007251) (lf 8117459212916736180292) (lf 2007251) (lf 2007251))) (node (node (lf 88521357615255) (lf 878304192388087836) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723839311931) (lf 1080987067548958766) (lf 68723839311931) (lf 68723839311931)) (node (lf 12839492372788973043740) (lf 8707556835206096961550) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 68727732019261)) (node (node (lf 15369347241) (lf 1035935128759353396) (lf 15369347241) (lf 15369347241)) (node (lf 17114325167) (lf 78070694699022) (lf 17114325167) (lf 17114325167)) (node (lf 64328745918533) (lf 8117414153830718210074) (lf 64328745918533) (lf 64328745918533)) (lf 3244301))) (node (node (node (lf 1171471) (lf 3195211) (lf 1171471) (lf 1171471)) (node (lf 35737416622125) (lf 810734804009386014) (lf 35737416622125) (lf 35737416622125)) (node (lf 1053962173398220994) (lf 1062947930162167856) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 1639378441399468076) (lf 882802292578353200) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 10404224882845128286226) (lf 3187075) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1515671) (lf 9297870667660967264284) (lf 1515671) (lf 1515671)) (node (lf 15101255833) (lf 999907980940656710) (lf 15101255833) (lf 15101255833)) (node (lf 7852564565) (lf 999906878006476868) (lf 7852564565) (lf 7852564565))) (node (node (lf 7010483411371519295630) (lf 878307491057238046) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 95507501207548606221221916) (lf 9150620990736868098106) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 69825498701915) (lf 792711608333107214) (lf 69825498701915) (lf 69825498701915)) (lf 139104664527037)) (node (node (lf 11745419399) (lf 900827140743299136) (lf 11745419399) (lf 11745419399)) (node (lf 106115691421857) (lf 846761396367941658) (lf 106115691421857) (lf 106115691421857)) (node (lf 134706081079493) (lf 1062934181703188506) (lf 134706081079493) (lf 134706081079493)) (lf 3522841))) (node (node (node (lf 11812348046) (lf 3408215) (lf 11812348046) (lf 11812348046)) (node (lf 106114751766673) (lf 900825488254632000) (lf 106114751766673) (lf 106114751766673)) (node (lf 184724396580936) (lf 103366106153020) (lf 184724396580936) (lf 184724396580936)) (node (lf 69826438324271) (lf 8707863098672456384560) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 51129505521691) (lf 107214061830190) (lf 51129505521691) (lf 51129505521691)) (node (lf 4362543129) (lf 9371954881531346681884) (lf 4362543129) (lf 4362543129)) (node (lf 1117015867253129368) (lf 129749620490291) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 974951) (lf 1071977664975962192) (lf 974951) (lf 974951))) (node (node (lf 53330676293657) (lf 1026927928699289640) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115557138589) (lf 1144046260170244168) (lf 106115557138589) (lf 106115557138589)) (node (lf 140202699514015) (lf 891790796914212878) (lf 140202699514015) (lf 140202699514015)) (lf 1148555360443678942)) (node (node (lf 15704899756) (lf 1117002671837872200) (lf 15704899756) (lf 15704899756)) (node (lf 1614019) (lf 792721498770374688) (lf 1614019) (lf 1614019)) (node (lf 9076870067985174806694) (lf 8781442900588476366880) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424553))) (node (node (node (lf 98966516727954) (lf 3391845) (lf 98966516727954) (lf 98966516727954)) (node (lf 417827) (lf 1135030261064368224) (lf 417827) (lf 417827)) (node (lf 14295916741) (lf 103362683437107) (lf 14295916741) (lf 14295916741)) (node (lf 9372026984762365821102) (lf 891816088902877244) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14832378013) (lf 878294296514854936) (lf 14832378013) (lf 14832378013)) (node (lf 11585104751533025091634) (lf 9150593953745941037086) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14967070931) (lf 1112518865097424988) (lf 14967070931) (lf 14967070931)) (lf 8389615707)) (node (node (lf 123705863938201) (lf 1144021519279570988) (lf 123705863938201) (lf 123705863938201)) (node (lf 4362592303) (lf 135800423866400) (lf 4362592303) (lf 4362592303)) (node (lf 70925010313249) (lf 8117288053041151606810) (lf 70925010313249) (lf 70925010313249)) (lf 14167680482238421270592)) (node (node (lf 12685025453) (lf 1026943873429831776) (lf 12685025453) (lf 12685025453)) (node (lf 56630687899719) (lf 135800424103968) (lf 56630687899719) (lf 56630687899719)) (node (lf 16712081577) (lf 882793496485330976) (lf 16712081577) (lf 16712081577)) (lf 3506485))))) (node (node (node (node (node (lf 548871) (lf 3473719) (lf 548871) (lf 548871)) (node (lf 26941189316623) (lf 1144037459110920259) (lf 26941189316623) (lf 26941189316623)) (node (lf 12027736550504384708614) (lf 1112511164489383968) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1080990369708572840) (lf 891800695740088352) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 1237015) (lf 3408231) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 139654084034686) (lf 1482805) (lf 1482805)) (node (lf 14832804037) (lf 891820490371940420) (lf 14832804037) (lf 14832804037)) (node (lf 16175194289) (lf 103362683600956) (lf 16175194289) (lf 16175194289))) (node (node (lf 18144022454295) (lf 900827138058944536) (lf 18144022454295) (lf 18144022454295)) (node (lf 138001528627387) (lf 8486313014205142695976) (lf 138001528627387) (lf 138001528627387)) (node (lf 9224371956933029675162) (lf 1071986461069115443) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 16980599003)) (node (node (lf 123705863905425) (lf 1008913530592428078) (lf 123705863905425) (lf 123705863905425)) (node (lf 8523341883) (lf 806229005224329230) (lf 8523341883) (lf 8523341883)) (node (lf 15101321377) (lf 7231916395095520575514) (lf 15101321377) (lf 15101321377)) (lf 3326211))) (node (node (node (lf 13356032135) (lf 3178821) (lf 13356032135) (lf 13356032135)) (node (lf 131403519221903) (lf 1144052856904466556) (lf 131403519221903) (lf 131403519221903)) (node (lf 181426532859970) (lf 891809491229130800) (lf 181426532859970) (lf 181426532859970)) (node (lf 1958123) (lf 8117414165925346115632) (lf 1958123) (lf 1958123))) (node (node (lf 10805780631) (lf 3473779) (lf 10805780631) (lf 10805780631)) (node (lf 516153) (lf 9297996766251510611992) (lf 516153) (lf 516153)) (node (lf 14967038151) (lf 1112518863486812228) (lf 14967038151) (lf 14967038151)) (node (lf 2056371) (lf 990899676335702084) (lf 2056371) (lf 2056371))) (node (node (lf 122606352326807) (lf 1008892084880957468) (lf 122606352326807) (lf 122606352326807)) (node (lf 68723570860077) (lf 9297996781644673400884) (lf 68723570860077) (lf 68723570860077)) (node (lf 123709890863261) (lf 8117288046444081840142) (lf 123709890863261) (lf 123709890863261)) (lf 68727329366109)) (node (node (lf 15302295720) (lf 878307492936286266) (lf 15302295720) (lf 15302295720)) (node (lf 70922862567473) (lf 990890333842407438) (lf 70922862567473) (lf 70922862567473)) (node (lf 15369789637) (lf 7305793443383040573466) (lf 15369789637) (lf 15369789637)) (lf 3211535))) (node (node (node (lf 96217938927759) (lf 3211601) (lf 96217938927759) (lf 96217938927759)) (node (lf 1369129474381414440) (lf 1008893187614048286) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14966972615) (lf 98418102894640) (lf 14966972615) (lf 14966972615)) (node (lf 132507057823917) (lf 8781541988576371720240) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 102815008792731) (lf 3539325) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564839) (lf 8264925057125391384604) (lf 1564839) (lf 1564839)) (node (lf 16711852233) (lf 108860241657907) (lf 16711852233) (lf 16711852233)) (node (lf 16712114389) (lf 999907975236288582) (lf 16712114389) (lf 16712114389))) (node (node (lf 8191210140077751713934) (lf 131954482855966) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 95509714830349899516968988) (lf 9298167925027583557696) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 69825364418591) (lf 8191201123528620867598) (lf 69825364418591) (lf 69825364418591)) (lf 1139548161054572732)) (node (node (lf 3825606697) (lf 1035935129564659776) (lf 3825606697) (lf 3825606697)) (node (lf 106115288670369) (lf 84667764465690) (lf 106115288670369) (lf 106115288670369)) (node (lf 61029808365639) (lf 8781641055673546145818) (lf 61029808365639) (lf 61029808365639)) (lf 3490077))) (node (node (node (lf 1812127763) (lf 3195229) (lf 1812127763) (lf 1812127763)) (node (lf 132503030800529) (lf 1008916277358231624) (lf 132503030800529) (lf 132503030800529)) (node (lf 14430134419) (lf 990895280101228604) (lf 14430134419) (lf 14430134419)) (node (lf 1648386740300070958) (lf 882808886426894396) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 6241394717) (lf 116561319952468) (lf 6241394717) (lf 6241394717)) (node (lf 12953526453) (lf 8264952079822667284510) (lf 12953526453) (lf 12953526453)) (node (lf 8255152219) (lf 130853897093200) (lf 8255152219) (lf 8255152219)) (node (lf 2023639) (lf 1071986461069115472) (lf 2023639) (lf 2023639))) (node (node (lf 88521357631633) (lf 1144021519011135528) (lf 88521357631633) (lf 88521357631633)) (node (lf 103915996946589) (lf 9150621006130030886998) (lf 103915996946589) (lf 103915996946589)) (node (lf 9371954918370892693662) (lf 1071934784022380558) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 70927023841401)) (node (node (lf 4094042157) (lf 1035944475614822484) (lf 4094042157) (lf 4094042157)) (node (lf 55531042054213) (lf 846775146974248992) (lf 55531042054213) (lf 55531042054213)) (node (lf 16175128777) (lf 8117414157129253093408) (lf 16175128777) (lf 16175128777)) (lf 3359023)))) (node (node (node (node (lf 1597575) (lf 3391803) (lf 1597575) (lf 1597575)) (node (lf 61027123585039) (lf 1117018065000661092) (lf 61027123585039) (lf 61027123585039)) (node (lf 8486466154191170060422) (lf 1112518861070893088) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925227) (lf 1071944679627030560) (lf 1925227) (lf 1925227))) (node (node (lf 5838725143) (lf 3195245) (lf 5838725143) (lf 5838725143)) (node (lf 1387172460663054386) (lf 7084252369413516525592) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 1745093) (lf 107764152664132) (lf 1745093) (lf 1745093)) (node (lf 958547) (lf 990895280705208380) (lf 958547) (lf 958547))) (node (node (lf 52229017165847) (lf 131954482806808) (lf 52229017165847) (lf 52229017165847)) (node (lf 12819325083) (lf 9371954888128416448552) (lf 12819325083) (lf 12819325083)) (node (lf 68725987057749) (lf 130850474541107) (lf 68725987057749) (lf 68725987057749)) (lf 17114816699)) (node (node (lf 8264866511433774596240) (lf 1135014320159031342) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 12953575599) (lf 806241099852414990) (lf 12953575599) (lf 12953575599)) (node (lf 7181475939) (lf 8191147086930162090010) (lf 7181475939) (lf 7181475939)) (lf 3383707))) (node (node (node (lf 145140366901254) (lf 3293509) (lf 145140366901254) (lf 145140366901254)) (node (lf 16040583343) (lf 810733704497758236) (lf 16040583343) (lf 16040583343)) (node (lf 1925325) (lf 135801497845808) (lf 1925325) (lf 1925325)) (node (lf 68726792478821) (lf 846773495559323696) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 1319065) (lf 3375481) (lf 1319065) (lf 1319065)) (node (lf 417815) (lf 9150593950447406153752) (lf 417815) (lf 417815)) (node (lf 9076798001593970114710) (lf 107760730013747) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389599349) (lf 107760730112068) (lf 8389599349) (lf 8389599349))) (node (node (lf 87421577519247) (lf 131951864864796) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723839311925) (lf 9150620987438333214772) (lf 68723839311925) (lf 68723839311925)) (node (lf 9298167940976811344076) (lf 7231916388498450808846) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 114852675792889672121417788)) (node (node (lf 2751782947) (lf 1008913531397734458) (lf 2751782947) (lf 2751782947)) (node (lf 96716463925156082222497824) (lf 1062947927880466446) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15369789637) (lf 8707745992987516633114) (lf 15369789637) (lf 15369789637)) (lf 3326223))) (node (node (node (lf 927828394321764486) (lf 3375445) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 106114751783081) (lf 864785696119324716) (lf 106114751783081) (lf 106114751783081)) (node (lf 14966972559) (lf 882808893070671932) (lf 14966972559) (lf 14966972559)) (node (lf 9298240007368016167116) (lf 1062946276331094064) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 837756402579759250) (lf 3309953) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 9076653869361316282518) (lf 8486313007608072929308) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15101141145) (lf 120952453726259) (lf 15101141145) (lf 15101141145)) (node (lf 16980549813) (lf 8191345269503022563398) (lf 16980549813) (lf 16980549813))) (node (node (lf 53328528793629) (lf 878300894658461736) (lf 53328528793629) (lf 53328528793629)) (node (lf 139101174472891) (lf 9371900862525073948744) (lf 139101174472891) (lf 139101174472891)) (node (lf 12913288357932668993566) (lf 7305793436785970806798) (lf 12913288357932668993566) (lf 12913288357932668993566)) (lf 70927023726687)) (node (node (lf 11879653543) (lf 1144021520621748288) (lf 11879653543) (lf 11879653543)) (node (lf 869299194305052832) (lf 990890334647713818) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 13208400242012120989734) (lf 6936768493214165762080) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3490079))) (node (node (node (lf 1269907) (lf 3162463) (lf 1269907) (lf 1269907)) (node (lf 8855234388183685070992) (lf 1117002668415320136) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 64327672045637) (lf 1112511166368432188) (lf 64327672045637) (lf 64327672045637)) (node (lf 140203907735727) (lf 8781532987974186729532) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10805813403) (lf 126456924602470) (lf 10805813403) (lf 10805813403)) (node (lf 12953526441) (lf 8486340030305348829214) (lf 12953526441) (lf 12953526441)) (node (lf 6376087579) (lf 12013535312) (lf 6376087579) (lf 6376087579)) (node (lf 1693423836756623416) (lf 999920072146010204) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 106113677910169) (lf 954870334929666092) (lf 106113677910169) (lf 106113677910169)) (node (lf 7084401006900703232156) (lf 1117024664016584800) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 70925010329693) (lf 999877191192526862) (lf 70925010329693) (lf 70925010329693)) (lf 70927023808577)) (node (node (lf 1351139265865973805) (lf 1144030866671910996) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 125908377247941) (lf 882793495881351200) (lf 125908377247941) (lf 125908377247941)) (node (lf 16712081637) (lf 846764699466301472) (lf 16712081637) (lf 16712081637)) (lf 3178801)))) (node (node (node (node (lf 122887) (lf 3277117) (lf 122887) (lf 122887)) (node (lf 11879702695) (lf 1117019164512288870) (lf 11879702695) (lf 11879702695)) (node (lf 4899528773) (lf 98417029152800) (lf 4899528773) (lf 4899528773)) (node (lf 7449960547) (lf 8781641058972081029152) (lf 7449960547) (lf 7449960547))) (node (node (lf 10671546503) (lf 3211631) (lf 10671546503) (lf 10671546503)) (node (lf 1515701) (lf 8264852997332330070040) (lf 1515701) (lf 1515701)) (node (lf 16443482325) (lf 990899682174271556) (lf 16443482325) (lf 16443482325)) (node (lf 811091) (lf 1062952874743267388) (lf 811091) (lf 811091))) (node (node (lf 52228882882575) (lf 878288799225069596) (lf 52228882882575) (lf 52228882882575)) (node (lf 35738222026805) (lf 8486313017503677579310) (lf 35738222026805) (lf 35738222026805)) (node (lf 12839492374438441861204) (lf 6936669404126758780942) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 2072701)) (node (node (lf 8265006124671490523280) (lf 954870335466537012) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 12819325087) (lf 1112496869630050318) (lf 12819325087) (lf 12819325087)) (node (lf 1053968771944571074) (lf 7231970438291049119770) (lf 1053968771944571074) (lf 1053968771944571074)) (lf 3326217))) (node (node (node (lf 2195500) (lf 3227975) (lf 2195500) (lf 2195500)) (node (lf 8781505959783715618958) (lf 131951865495580) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1794243) (lf 999895880608145456) (lf 1794243) (lf 1794243)) (node (lf 1639370194860933164) (lf 8191237171017337569328) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 17044376608787) (lf 3473785) (lf 17044376608787) (lf 17044376608787)) (node (lf 1515699) (lf 6862900449926877265948) (lf 1515699) (lf 1515699)) (node (lf 14430150809) (lf 108863664291910) (lf 14430150809) (lf 14430150809)) (node (lf 8389566565) (lf 990899678751719492) (lf 8389566565) (lf 8389566565))) (node (node (lf 122608365592731) (lf 1144000075715338268) (lf 122608365592731) (lf 122608365592731)) (node (lf 68723570810925) (lf 9371846811632964010042) (lf 68723570810925) (lf 68723570810925)) (node (lf 9298154428528259072156) (lf 8191147080333092323342) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 139105067180221)) (node (node (lf 6912598055) (lf 1116999922454822970) (lf 6912598055) (lf 6912598055)) (node (lf 96718788228421268019740704) (lf 792718200235491354) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16443547845) (lf 8117459189826991996954) (lf 16443547845) (lf 16443547845)) (lf 3424537))) (node (node (node (lf 97317584773263) (lf 3490133) (lf 97317584773263) (lf 97317584773263)) (node (lf 132504104607919) (lf 900818891184865332) (lf 132504104607919) (lf 132504104607919)) (node (lf 184724396580936) (lf 891816092325429308) (lf 184724396580936) (lf 184724396580936)) (node (lf 9298226494919463764140) (lf 8707854091473201627184) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 981886983952621714) (lf 107213659177000) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 3825639449) (lf 9298023790048298139676) (lf 3825639449) (lf 3825639449)) (node (lf 1008923978503880856) (lf 122052099571763) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 9298276040562678857908) (lf 1062958372301406278) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 35736342732825) (lf 954870334661230632) (lf 35736342732825) (lf 35736342732825)) (node (lf 103916399599773) (lf 9371954905720602493000) (lf 103916399599773) (lf 103916399599773)) (node (lf 140202833862815) (lf 8707745986390446866446) (lf 140202833862815) (lf 140202833862815)) (lf 140204578824383)) (node (node (lf 12416589993) (lf 1026930679290298440) (lf 12416589993) (lf 12416589993)) (node (lf 581699) (lf 1071955127940530202) (lf 581699) (lf 581699)) (node (lf 16040911015) (lf 8117360113933724549152) (lf 16040911015) (lf 16040911015)) (lf 3457315))) (node (node (node (lf 12147990681) (lf 3490145) (lf 12147990681) (lf 12147990681)) (node (lf 1466419) (lf 1035951069262037088) (lf 1466419) (lf 1466419)) (node (lf 1531287650685304900) (lf 1112518862949941308) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 9372026984762366017742) (lf 8191246184813662093372) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14832345243) (lf 138551552508028) (lf 14832345243) (lf 14832345243)) (node (lf 9150449853405299277976) (lf 9371846796239801221150) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 14832853203) (lf 1062970465587003443) (lf 14832853203) (lf 14832853203)) (node (lf 2056315) (lf 1062971566440939614) (lf 2056315) (lf 2056315))) (node (node (lf 123708011454623) (lf 131954482970668) (lf 123708011454623) (lf 123708011454623)) (node (lf 9298023808193998979228) (lf 1144050660901109880) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 70925010329633) (lf 7231844337501482516506) (lf 70925010329633) (lf 70925010329633)) (lf 70926889394241)) (node (node (lf 1548461) (lf 1117010368419266646) (lf 1548461) (lf 1548461)) (node (lf 1026937276696404162) (lf 87966299349024) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16711983273) (lf 8191237162221244547104) (lf 16711983273) (lf 16711983273)) (lf 3391797)))) (node (node (node (node (lf 10134610055) (lf 3408193) (lf 10134610055) (lf 10134610055)) (node (lf 97318524477583) (lf 138554572824700) (lf 97318524477583) (lf 97318524477583)) (node (lf 13490512069) (lf 882803945067020336) (lf 13490512069) (lf 13490512069)) (node (lf 16846266603) (lf 1062937481580478496) (lf 16846266603) (lf 16846266603))) (node (node (lf 1253401) (lf 3342703) (lf 1253401) (lf 1253401)) (node (lf 16443220149) (lf 9297969744653746339864) (lf 16443220149) (lf 16443220149)) (node (lf 12618104419007622332438) (lf 1112511166905303108) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2007219) (lf 8191246189211708604484) (lf 2007219) (lf 2007219))) (node (node (lf 88521357615247) (lf 878307490923020316) (lf 88521357615247) (lf 88521357615247)) (node (lf 33539064504365) (lf 9298167915131978907694) (lf 33539064504365) (lf 33539064504365)) (node (lf 12839492374438441811996) (lf 6493974567954688507918) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 70926889558125)) (node (node (lf 15369412777) (lf 131954483036212) (lf 15369412777) (lf 15369412777)) (node (lf 17114325151) (lf 98415820800014) (lf 17114325151) (lf 17114325151)) (node (lf 13134604257418382426180) (lf 8191201130125690634266) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3260685))) (node (node (node (lf 148436083138566) (lf 3244363) (lf 148436083138566) (lf 148436083138566)) (node (lf 35737416622121) (lf 864777999537930270) (lf 35737416622121) (lf 35737416622121)) (node (lf 14832738501) (lf 1062946277069520944) (lf 14832738501) (lf 14832738501)) (node (lf 139104396091627) (lf 891809488611885104) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10404368998033204142098) (lf 3219847) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 2023609) (lf 9371657643955939688476) (lf 2023609) (lf 2023609)) (node (lf 16711868569) (lf 1112511167039520838) (lf 16711868569) (lf 16711868569)) (node (lf 7852564533) (lf 8781713136357328388164) (lf 7852564533) (lf 7852564533))) (node (node (lf 8191075032088930599054) (lf 954870333990141982) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 95509714830349899919687724) (lf 9298276008120105762874) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 69825498701911) (lf 7231970431693979353102) (lf 69825498701911) (lf 69825498701911)) (lf 139104664395965)) (node (node (lf 15503581351) (lf 954870336271843392) (lf 15503581351) (lf 15503581351)) (node (lf 106115691323553) (lf 846775146571595802) (lf 106115691323553) (lf 106115691323553)) (node (lf 16443613413) (lf 1071941381092147226) (lf 16443613413) (lf 16443613413)) (lf 3162395))) (node (node (node (lf 96767761850510) (lf 3424599) (lf 96767761850510) (lf 96767761850510)) (node (lf 132504104607917) (lf 1008911879311720512) (lf 132504104607917) (lf 132504104607917)) (node (lf 5839167571) (lf 103362079621180) (lf 5839167571) (lf 5839167571)) (node (lf 69826438291503) (lf 8781650074967428808752) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 4093878299) (lf 107214464483380) (lf 4093878299) (lf 4093878299)) (node (lf 8120705081) (lf 9150611967044938924060) (lf 8120705081) (lf 8120705081)) (node (lf 1117015867118911640) (lf 129754385449040) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 974935) (lf 120954869743696) (lf 974935) (lf 974935))) (node (node (lf 10625756950164884652056) (lf 1035935127954047016) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139101174472885) (lf 9372062992111659581512) (lf 139101174472885) (lf 139101174472885)) (node (lf 9371954918371161194702) (lf 891790800135438350) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 1148555360443678910)) (node (node (lf 128655344124076) (lf 1135017070347386952) (lf 128655344124076) (lf 128655344124076)) (node (lf 1630403) (lf 806241101060374560) (lf 1630403) (lf 1630403)) (node (lf 16175128805) (lf 792721503937757216) (lf 16175128805) (lf 16175128805)) (lf 3457321))) (node (node (node (lf 116558702772370) (lf 3457381) (lf 116558702772370) (lf 116558702772370)) (node (lf 417811) (lf 1144037460319125600) (lf 417811) (lf 417811)) (node (lf 1745107) (lf 103366106546236) (lf 1745107) (lf 1745107)) (node (lf 9372026984762097385646) (lf 990895278289190972) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 121508719763613) (lf 878296495538143256) (lf 121508719763613) (lf 121508719763613)) (node (lf 94905178124558541550665754) (lf 9371954882630858309662) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16846151899) (lf 1071977664975962163) (lf 16846151899) (lf 16846151899)) (lf 8389615675)) (node (node (lf 106113677893777) (lf 878300895061114926) (lf 106113677893777) (lf 106113677893777)) (node (lf 4362592287) (lf 98418102820912) (lf 4362592287) (lf 4362592287)) (node (lf 70925010214945) (lf 8191075029336124031002) (lf 70925010214945) (lf 70925010214945)) (lf 3162371)) (node (node (lf 15906250925) (lf 1035951072684589152) (lf 15906250925) (lf 15906250925)) (node (lf 12027736550504451858498) (lf 990879885126164512) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16174882985) (lf 891800692518862880) (lf 16174882985) (lf 16174882985)) (lf 3522869))))) (node (node (node (node (node (lf 548883) (lf 3506487) (lf 548883) (lf 548883)) (node (lf 61026184060967) (lf 1144037463741677664) (lf 61026184060967) (lf 61026184060967)) (node (lf 8486466157489772093634) (lf 1062937480237834272) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1117019166727536808) (lf 990879885126402080) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 2080579607) (lf 3457383) (lf 2080579607) (lf 2080579607)) (node (lf 1387141674337476658) (lf 1144052853481914492) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 16443482325) (lf 891820486345408580) (lf 16443482325) (lf 16443482325)) (node (lf 16175177905) (lf 8191345264005464424508) (lf 16175177905) (lf 16175177905))) (node (node (lf 18144022454287) (lf 954870333587488792) (lf 18144022454287) (lf 18144022454287)) (node (lf 12685107355) (lf 9150422822457658785832) (lf 12685107355) (lf 12685107355)) (node (lf 1810525) (lf 1071986465699643500) (lf 1810525) (lf 1810525)) (lf 16980598971)) (node (node (lf 123708011454617) (lf 1026927929101942830) (lf 123708011454617) (lf 123708011454617)) (node (lf 4228243487) (lf 720654009127665678) (lf 4228243487) (lf 4228243487)) (node (lf 15101304993) (lf 7305703371390492999706) (lf 15101304993) (lf 15101304993)) (lf 3416479))) (node (node (node (lf 891803995751956615) (lf 3195205) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 11745419407) (lf 131951597060120) (lf 11745419407) (lf 11745419407)) (node (lf 1695949) (lf 96762392371248) (lf 1695949) (lf 1695949)) (node (lf 1925347) (lf 8191201142220318539824) (lf 1925347) (lf 1925347))) (node (node (lf 1253527) (lf 3506547) (lf 1253527) (lf 1253527)) (node (lf 466983) (lf 8265006119719660945432) (lf 466983) (lf 466983)) (node (lf 14967038103) (lf 1071964470836232243) (lf 14967038103) (lf 14967038103)) (node (lf 1859795) (lf 999906875724660804) (lf 1859795) (lf 1859795))) (node (node (lf 105014166282383) (lf 1008913529384468508) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723570860061) (lf 1080969475765305396) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103322218653) (lf 8707583856803861233678) (lf 139103322218653) (lf 139103322218653)) (lf 68726792364093)) (node (node (lf 15302295724) (lf 900827140340645946) (lf 15302295724) (lf 15302295724)) (node (lf 70922862567457) (lf 999877188910473230) (lf 70922862567457) (lf 70922862567457)) (node (lf 1876195) (lf 882790194729222170) (lf 1876195) (lf 1876195)) (lf 3244303))) (node (node (node (lf 113811198713999) (lf 3244369) (lf 113811198713999) (lf 113811198713999)) (node (lf 106114751783085) (lf 131951999713310) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040714439) (lf 96765614153776) (lf 16040714439) (lf 16040714439)) (node (lf 139104396091565) (lf 891809491833110576) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 102814874558611) (lf 3359103) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564823) (lf 6862999529118679597084) (lf 1564823) (lf 1564823)) (node (lf 14295834777) (lf 108863664685126) (lf 14295834777) (lf 14295834777)) (node (lf 16712114357) (lf 1062958370958999622) (lf 16712114357) (lf 16712114357))) (node (node (lf 1318945) (lf 1116999920575774750) (lf 1318945) (lf 1318945)) (node (lf 106115557187765) (lf 1117024661869101120) (lf 106115557187765) (lf 106115557187765)) (node (lf 12913288357932669026390) (lf 8707709957593427836942) (lf 12913288357932669026390) (lf 12913288357932669026390)) (lf 1139548160517701820)) (node (node (lf 1333096279248805926) (lf 131954483134528) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 7121298999747529801888) (lf 98416626106394) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 61029808136231) (lf 8707863086577828479002) (lf 61029808136231) (lf 61029808136231)) (lf 3359007))) (node (node (node (lf 5570256915) (lf 3277149) (lf 5570256915) (lf 5570256915)) (node (lf 132504104607889) (lf 1026930675867746376) (lf 132504104607889) (lf 132504104607889)) (node (lf 8043744303020015894674) (lf 999902477677985843) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140203907735787) (lf 8117450201319434911804) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 51131384602653) (lf 117660831580246) (lf 51131384602653) (lf 51131384602653)) (node (lf 12416622761) (lf 8486313008707584557086) (lf 12416622761) (lf 12416622761)) (node (lf 6241869851) (lf 130849870561360) (lf 6241869851) (lf 6241869851)) (node (lf 2039929) (lf 129750962896976) (lf 2039929) (lf 2039929))) (node (node (lf 106113677910173) (lf 878304193461829676) (lf 106113677910173) (lf 106113677910173)) (node (lf 139100905971885) (lf 1144046261109768278) (lf 139100905971885) (lf 139100905971885)) (node (lf 9371950412022486253726) (lf 78073916162062) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 70927023841377)) (node (node (lf 59927477755949) (lf 131955624009812) (lf 59927477755949) (lf 59927477755949)) (node (lf 1459212463588810818) (lf 1112492472791433248) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 16175128745) (lf 8191201133424225517600) (lf 16175128745) (lf 16175128745)) (lf 3408175)))) (node (node (node (node (lf 1597587) (lf 3440955) (lf 1597587) (lf 1597587)) (node (lf 11142112670088899641358) (lf 1135032463510175844) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 8486466157489704943750) (lf 1071944679626792992) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449976939) (lf 87969520812064) (lf 7449976939) (lf 7449976939))) (node (node (lf 10671562903) (lf 3309933) (lf 10671562903) (lf 10671562903)) (node (lf 1387172460931489842) (lf 8264843990133075312664) (lf 1387172460931489842) (lf 1387172460931489842)) (node (lf 2007253) (lf 107760126132292) (lf 2007253) (lf 2007253)) (node (lf 958515) (lf 8707863105269526151228) (lf 958515) (lf 958515))) (node (node (lf 34636831121423) (lf 1116999920173121560) (lf 34636831121423) (lf 34636831121423)) (node (lf 16845856923) (lf 1080969475228434476) (lf 16845856923) (lf 16845856923)) (node (lf 53332555767837) (lf 130853897240686) (lf 53332555767837) (lf 53332555767837)) (lf 16846250171)) (node (node (lf 8265006124671624773784) (lf 1144021519413788718) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12953575583) (lf 1112485874513608718) (lf 12953575583) (lf 12953575583)) (node (lf 6778806307) (lf 8707655920994969059354) (lf 6778806307) (lf 6778806307)) (lf 3178761))) (node (node (node (lf 145140367032326) (lf 3342661) (lf 145140367032326) (lf 145140367032326)) (node (lf 16040452239) (lf 864776900026302492) (lf 16040452239) (lf 16040452239)) (node (lf 1695939) (lf 990888681219186736) (lf 1695939) (lf 1695939)) (node (lf 59930565189677) (lf 7305793455477668479024) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 1515673) (lf 3408249) (lf 1515673) (lf 1515673)) (node (lf 516119) (lf 9150620972045170425880) (lf 516119) (lf 516119)) (node (lf 15101255893) (lf 107764153057348) (lf 15101255893) (lf 15101255893)) (node (lf 8121131109) (lf 8191345268403510935620) (lf 8121131109) (lf 8121131109))) (node (node (lf 122606218076311) (lf 131954482839580) (lf 122606218076311) (lf 122606218076311)) (node (lf 35738221912093) (lf 1144046258828066868) (lf 35738221912093) (lf 35738221912093)) (node (lf 8265136760400524181660) (lf 7305703364793423233038) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 114852565098911132447113276)) (node (node (lf 3154452519) (lf 1026927929907249210) (lf 3154452519) (lf 3154452519)) (node (lf 96718788228421268288241712) (lf 1071955127135223822) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16443613413) (lf 8781532969282489057306) (lf 16443613413) (lf 16443613413)) (lf 3490067))) (node (node (node (lf 927837190414786694) (lf 3391829) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 97318524493969) (lf 131952939237420) (lf 97318524493969) (lf 97318524493969)) (node (lf 16040714383) (lf 882808889044140092) (lf 16040714383) (lf 16040714383)) (node (lf 9298240007368016167084) (lf 1071953475720052784) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 981871590655615122) (lf 107212585435160) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1515577) (lf 9150395794262824747036) (lf 1515577) (lf 1515577)) (node (lf 16711950489) (lf 120958292295760) (lf 16711950489) (lf 16711950489)) (node (lf 16443547861) (lf 8707854103567829532742) (lf 16443547861) (lf 16443547861))) (node (node (lf 35736342749209) (lf 878304193193394216) (lf 35736342749209) (lf 35736342749209)) (node (lf 103916399665325) (lf 9371909869724328706120) (lf 103916399665325) (lf 103916399665325)) (node (lf 12913288357382577635358) (lf 882783597659455502) (lf 12913288357382577635358) (lf 12913288357382577635358)) (lf 70927023726655)) (node (node (lf 12416589993) (lf 954873085252239432) (lf 12416589993) (lf 12416589993)) (node (lf 869299194036617376) (lf 1062947928685772826) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16040911075) (lf 7231916398394055458848) (lf 16040911075) (lf 16040911075)) (lf 3211553))) (node (node (node (lf 1728659) (lf 3211615) (lf 1728659) (lf 1728659)) (node (lf 8855301943827497320592) (lf 1135017066924834888) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 12544308438262509879364) (lf 1062952873400696883) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 132507191861423) (lf 882808889648119868) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 103914654638235) (lf 16107307075) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953526425) (lf 9150422816960100646942) (lf 12953526425) (lf 12953526425)) (node (lf 6107586587) (lf 8590909520) (lf 6107586587) (lf 6107586587)) (node (lf 2040053) (lf 8781713149551467921500) (lf 2040053) (lf 2040053))) (node (node (lf 123705863954585) (lf 963877534184423468) (lf 123705863954585) (lf 123705863954585)) (node (lf 9298023808194401697964) (lf 1135039062526099552) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 53332690051105) (lf 1062927585975828494) (lf 53332690051105) (lf 53332690051105)) (lf 70927023611969)) (node (node (lf 1450157) (lf 1008923977362178134) (lf 1450157) (lf 1450157)) (node (lf 8412670172896167502018) (lf 1112496870838009888) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16175112393) (lf 7305793446681575456800) (lf 16175112393) (lf 16175112393)) (lf 3211569)))) (node (node (node (node (lf 581639) (lf 3309885) (lf 581639) (lf 581639)) (node (lf 12819243183) (lf 1135033563021803622) (lf 12819243183) (lf 12819243183)) (node (lf 5436416071) (lf 846773490995847216) (lf 5436416071) (lf 5436416071)) (node (lf 8255299691) (lf 990879887542419488) (lf 8255299691) (lf 8255299691))) (node (node (lf 14429708439) (lf 3244399) (lf 14429708439) (lf 14429708439)) (node (lf 16443187381) (lf 9297870665461944008728) (lf 16443187381) (lf 16443187381)) (node (lf 1761367) (lf 990899678147739716) (lf 1761367) (lf 1761367)) (node (lf 111830139851395718072385586) (lf 1071960073998024764) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 86441664369572614550798358) (lf 878294296783290396) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 35738222026797) (lf 9150422825756193669166) (lf 35738222026797) (lf 35738222026797)) (node (lf 12839366271999406669852) (lf 7231817309306648477710) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 70926889607277)) (node (node (lf 1306097771362959395) (lf 1008913530995081268) (lf 1306097771362959395) (lf 1306097771362959395)) (node (lf 17114325179) (lf 891790796242968590) (lf 17114325179) (lf 17114325179)) (node (lf 1876069) (lf 7305757414586021543962) (lf 1876069) (lf 1876069)) (lf 3178765))) (node (node (node (lf 17985536028) (lf 3342663) (lf 17985536028) (lf 17985536028)) (node (lf 1450033) (lf 1134992877669023772) (lf 1450033) (lf 1450033)) (node (lf 1925315) (lf 999897535378866224) (lf 1925315) (lf 1925315)) (node (lf 1639378441399517228) (lf 8707746005082144538672) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 32437673631771) (lf 3506553) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564857) (lf 8264852999531353325596) (lf 1564857) (lf 1564857)) (node (lf 15101255881) (lf 135802974240838) (lf 15101255881) (lf 15101255881)) (node (lf 8389566549) (lf 8707863109667572662340) (lf 8389566549) (lf 8389566549))) (node (node (lf 122606218043535) (lf 1144021518205829148) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723570810909) (lf 1080987068354265146) (lf 68723570810909) (lf 68723570810909)) (node (lf 9298167940976408625308) (lf 8707655914397899292686) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 139105067049149)) (node (node (lf 11745435815) (lf 1135014320964337722) (lf 11745435815) (lf 11745435815)) (node (lf 96718788228420168508112928) (lf 806241100657721370) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 2007269) (lf 990876586591518746) (lf 2007269) (lf 2007269)) (lf 3473689))) (node (node (node (lf 96767761850510) (lf 3539285) (lf 96767761850510) (lf 96767761850510)) (node (lf 132503030849681) (lf 1008905282241953844) (lf 132503030849681) (lf 132503030849681)) (node (lf 22549241928) (lf 1112497972228702268) (lf 22549241928) (lf 22549241928)) (node (lf 9298240007367613317292) (lf 8781641067768174051376) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1286173) (lf 94567664214060) (lf 1286173) (lf 1286173)) (node (lf 8120639541) (lf 9371846795140289593372) (lf 8120639541) (lf 8120639541)) (node (lf 1117015867253227672) (lf 122057803939920) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 991351) (lf 999920069864292432) (lf 991351) (lf 991351))) (node (node (lf 53328528777241) (lf 963877533915988008) (lf 53328528777241) (lf 53328528777241)) (node (lf 139100906021021) (lf 9371972920119112007752) (lf 139100906021021) (lf 139100906021021)) (node (lf 140202699579599) (lf 8781532962685419290638) (lf 140202699579599) (lf 140202699579599)) (lf 140204578693311)) (node (node (lf 12550791341) (lf 1035937878545055816) (lf 12550791341) (lf 12550791341)) (node (lf 680003) (lf 1112519960179884058) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 8191147090228696973344) (lf 15503777959) (lf 15503777959)) (lf 3375401))) (node (node (node (lf 14295670937) (lf 3514795) (lf 14295670937) (lf 14295670937)) (node (lf 434227) (lf 131956428898400) (lf 434227) (lf 434227)) (node (lf 1531287651155091524) (lf 1071960072789655603) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 9372026984762366017710) (lf 8707755018878469062716) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 121508719730843) (lf 139651064135806) (lf 121508719730843) (lf 121508719730843)) (node (lf 1531963) (lf 8265105202209998159902) (lf 1531963) (lf 1531963)) (node (lf 16846135515) (lf 1062970470351863900) (lf 16846135515) (lf 16846135515)) (node (lf 8523849851) (lf 1071978765695696990) (lf 8523849851) (lf 8523849851))) (node (node (lf 88521223381137) (lf 1116999921515298860) (lf 88521223381137) (lf 88521223381137)) (node (lf 1564735) (lf 1144052859924365436) (lf 1564735) (lf 1564735)) (node (lf 70925010313297) (lf 7305631313796454940698) (lf 70925010313297) (lf 70925010313297)) (lf 70926620958785)) (node (node (lf 1941677) (lf 1135024766928781398) (lf 1941677) (lf 1941677)) (node (lf 1026937276964839618) (lf 98417028759584) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15369576617) (lf 8707745996286051516448) (lf 15369576617) (lf 15369576617)) (lf 3424565)))) (node (node (node (node (lf 11208351879) (lf 3440961) (lf 11208351879) (lf 11208351879)) (node (lf 131403519221927) (lf 139654084452478) (lf 131403519221927) (lf 131403519221927)) (node (lf 1646791) (lf 1112496871911751728) (lf 1646791) (lf 1646791)) (node (lf 1941739) (lf 7231970450385677025328) (lf 1941739) (lf 1941739))) (node (node (lf 2214797335) (lf 3482023) (lf 2214797335) (lf 2214797335)) (node (lf 16443220149) (lf 8264979098121896673304) (lf 16443220149) (lf 16443220149)) (node (lf 12618104422856248573974) (lf 1062957271447273523) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2056439) (lf 8707755023276515573828) (lf 2056439) (lf 2056439))) (node (node (lf 105014166282395) (lf 900827138327379996) (lf 105014166282395) (lf 105014166282395)) (node (lf 33539064504349) (lf 8264979113515059462196) (lf 33539064504349) (lf 33539064504349)) (node (lf 139103322218709) (lf 6936696425724523053070) (lf 139103322218709) (lf 139103322218709)) (lf 70926889492573)) (node (node (lf 15369412781) (lf 1116999922052169780) (lf 15369412781) (lf 15369412781)) (node (lf 1581121) (lf 78073312182286) (lf 1581121) (lf 1581121)) (node (lf 1603345246266892386) (lf 8707709964190497603610) (lf 1603345246266892386) (lf 1603345246266892386)) (lf 3293453))) (node (node (node (lf 148437156880390) (lf 3260747) (lf 148437156880390) (lf 148437156880390)) (node (lf 35737416605737) (lf 900806796556959774) (lf 35737416605737) (lf 35737416605737)) (node (lf 15906480325) (lf 1071953475719815216) (lf 15906480325) (lf 15906480325)) (node (lf 139104127639781) (lf 8117459201921619902512) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 10404369013426501156891) (lf 3391869) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1564851) (lf 6420223628153316507676) (lf 1564851) (lf 1564851)) (node (lf 15101239497) (lf 1062958375723958342) (lf 15101239497) (lf 15101239497)) (node (lf 7852433461) (lf 1062957272789778500) (lf 7852433461) (lf 7852433461))) (node (node (lf 8191210140627843104918) (lf 963877533244899358) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 95509714830349899919687708) (lf 8265042170506912530496) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 53332690001951) (lf 7305757407988951777294) (lf 53332690001951) (lf 53332690001951)) (lf 139104127525053)) (node (node (lf 1035923583082487942) (lf 963877535526600768) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 106115557171377) (lf 882803943590625306) (lf 106115557171377) (lf 106115557171377)) (node (lf 15906676933) (lf 84670985928730) (lf 15906676933) (lf 15906676933)) (lf 3195163))) (node (node (node (lf 96767761850510) (lf 3473751) (lf 96767761850510) (lf 96767761850510)) (node (lf 132503030833297) (lf 131954281414720) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107603027) (lf 135802303152188) (lf 6107603027) (lf 6107603027)) (node (lf 1648386740300103782) (lf 999895882890199088) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 6241361947) (lf 107214867136570) (lf 6241361947) (lf 6241361947)) (node (lf 3825541145) (lf 9298194926834138529820) (lf 3825541145) (lf 3825541145)) (node (lf 1794139) (lf 129750358917200) (lf 1794139) (lf 1794139)) (node (lf 2040055) (lf 1062971565098647632) (lf 2040055) (lf 2040055))) (node (node (lf 10625756967207516225564) (lf 131954482937896) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115557073053) (lf 9372081006510169096264) (lf 106115557073053) (lf 106115557073053)) (node (lf 8265145767599913156766) (lf 990869989521752078) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 1148555360443547838)) (node (node (lf 15704998060) (lf 1144024269602144328) (lf 15704998060) (lf 15704998060)) (node (lf 1728707) (lf 792721503333777440) (lf 1728707) (lf 1728707)) (node (lf 16711999717) (lf 7231970441589584003104) (lf 16711999717) (lf 16711999717)) (lf 3506473))) (node (node (node (lf 116560313385106) (lf 3506533) (lf 116560313385106) (lf 116560313385106)) (node (lf 1482931) (lf 131956831551590) (lf 1482931) (lf 1482931)) (node (lf 121510330785989) (lf 103362683920444) (lf 121510330785989) (lf 121510330785989)) (node (lf 9372022478413690945710) (lf 999902477678149692) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14832607389) (lf 878297595049787416) (lf 14832607389) (lf 14832607389)) (node (lf 11585104751532957909018) (lf 9150611968144450551838) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14967070875) (lf 1071977669606621276) (lf 14967070875) (lf 14967070875)) (lf 8523833451)) (node (node (lf 123705863938193) (lf 878307492130979886) (lf 123705863938193) (lf 123705863938193)) (node (lf 8523358271) (lf 135802302988339) (lf 8523358271) (lf 8523358271)) (node (lf 12987084341976450596896) (lf 8707583863400931000346) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3195139)) (node (node (lf 130304812916909) (lf 131956429316192) (lf 130304812916909) (lf 130304812916909)) (node (lf 12027664485213765386246) (lf 990890335050367008) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16711753897) (lf 8117459193125526880288) (lf 16711753897) (lf 16711753897)) (lf 3359031))))) (node (node (node (node (node (lf 1161964990027153414) (lf 3522871) (lf 1161964990027153414) (lf 1161964990027153414)) (node (lf 61026184060943) (lf 1035953271707844708) (lf 61026184060943) (lf 61026184060943)) (node (lf 7896134315035445444742) (lf 1062947929088426016) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1117024664419893416) (lf 999887084515360800) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 5838675991) (lf 3539303) (lf 5838675991) (lf 5838675991)) (node (lf 11363716799950966136882) (lf 6641530511643681980440) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1810645) (lf 1112497972765573188) (lf 1810645) (lf 1810645)) (node (lf 132507124990128) (lf 8707854098070271393852) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 52229017165851) (lf 1008913529116033048) (lf 52229017165851) (lf 52229017165851)) (node (lf 16845873339) (lf 9371846801737359360040) (lf 16845873339) (lf 16845873339)) (node (lf 51133398294557) (lf 129750962896947) (lf 51133398294557) (lf 51133398294557)) (lf 17114816747)) (node (node (lf 123708011454609) (lf 131954482987054) (lf 123708011454609) (lf 123708011454609)) (node (lf 8523341855) (lf 806232303759261710) (lf 8523341855) (lf 8523341855)) (node (lf 123709958095008) (lf 792718202181648410) (lf 123709958095008) (lf 123709958095008)) (lf 3514795))) (node (node (node (lf 4899282969) (lf 3227973) (lf 4899282969) (lf 4899282969)) (node (lf 16040452263) (lf 711654512695427100) (lf 16040452263) (lf 16040452263)) (node (lf 1679555) (lf 98418102501424) (lf 1679555) (lf 1679555)) (node (lf 2056427) (lf 8707709976285125509168) (lf 2056427) (lf 2056427))) (node (node (lf 10805780631) (lf 3539315) (lf 10805780631) (lf 10805780631)) (node (lf 516147) (lf 9371846792941266337816) (lf 516147) (lf 516147)) (node (lf 14430036119) (lf 1071964475467087940) (lf 14430036119) (lf 14430036119)) (node (lf 9224480056518695862450) (lf 1062957271447371844) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 122606352326799) (lf 1026927927893983260) (lf 122606352326799) (lf 122606352326799)) (node (lf 35738221977645) (lf 9371846808334429126708) (lf 35738221977645) (lf 35738221977645)) (node (lf 139103053717661) (lf 720654014295048206) (lf 139103053717661) (lf 139103053717661)) (lf 114852675792889672658419804)) (node (node (lf 125356406571176) (lf 954870335869190202) (lf 125356406571176) (lf 125356406571176)) (node (lf 70922862534689) (lf 999897533097164814) (lf 70922862534689) (lf 70922862534689)) (node (lf 130307497681093) (lf 8117450182627737239578) (lf 130307497681093) (lf 130307497681093)) (lf 3260687))) (node (node (node (lf 113811198828687) (lf 3293521) (lf 113811198828687) (lf 113811198828687)) (node (lf 97318524526737) (lf 900812294115098664) (lf 97318524526737) (lf 97318524526737)) (node (lf 13893165199) (lf 135801498239024) (lf 13893165199) (lf 13893165199)) (node (lf 132507057627309) (lf 990888681219424304) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 102815008776339) (lf 3383707) (lf 102815008776339) (lf 102815008776339)) (node (lf 2023615) (lf 8264952078723155656732) (lf 2023615) (lf 2023615)) (node (lf 16711852185) (lf 108860242059334) (lf 16711852185) (lf 16711852185)) (node (lf 16980549861) (lf 1071965570347958342) (lf 16980549861) (lf 16980549861))) (node (node (lf 18144022470681) (lf 1135014319085289502) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115557187757) (lf 1135039060378615872) (lf 106115557187757) (lf 106115557187757)) (node (lf 12913153249393756520478) (lf 8781496933888400261134) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 1139544861982818492)) (node (node (lf 11879653543) (lf 1116999922857476160) (lf 11879653543) (lf 11879653543)) (node (lf 869299194305118384) (lf 135800021450778) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 13208400242012121219110) (lf 8781713113267584204826) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3408159))) (node (node (node (lf 10109185075051814371347) (lf 3293533) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 7084346957107568115856) (lf 1035937875122503752) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1744981) (lf 999902483382517820) (lf 1744981) (lf 1744981)) (node (lf 140203907735783) (lf 8191237177614407335996) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 6241624093) (lf 123158389719136) (lf 6241624093) (lf 6241624093)) (node (lf 12416622745) (lf 9150395795362336374814) (lf 12416622745) (lf 12416622745)) (node (lf 6376087635) (lf 135805658841168) (lf 6376087635) (lf 6376087635)) (node (lf 13872528070710259515448) (lf 130850474541136) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 123705863954589) (lf 878307491996762156) (lf 123705863954589) (lf 123705863954589)) (node (lf 139100905971869) (lf 1080990369439334496) (lf 139100905971869) (lf 139100905971869)) (node (lf 1843297) (lf 8707854072781503954958) (lf 1843297) (lf 1843297)) (lf 70927023841345)) (node (node (lf 7315267629) (lf 1117009268907638868) (lf 7315267629) (lf 7315267629)) (node (lf 1459221259681833026) (lf 882793492458659872) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 16711999689) (lf 8707709967489032486944) (lf 16711999689) (lf 16711999689)) (lf 3440943)))) (node (node (node (node (lf 13020315782) (lf 3473723) (lf 13020315782) (lf 13020315782)) (node (lf 11142328850567662002214) (lf 1144039662764933220) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1646665) (lf 1071955128343183392) (lf 1646665) (lf 1646665)) (node (lf 7315742819) (lf 8191345248612301635616) (lf 7315742819) (lf 7315742819))) (node (node (lf 10671546515) (lf 3342701) (lf 10671546515) (lf 10671546515)) (node (lf 12685090997) (lf 9150287705672744402968) (lf 12685090997) (lf 12685090997)) (node (lf 134705007206597) (lf 135802840023108) (lf 134705007206597) (lf 134705007206597)) (node (lf 1007735) (lf 8781650081564498575420) (lf 1007735) (lf 1007735))) (node (node (lf 52229017165839) (lf 1135014318682636312) (lf 52229017165839) (lf 52229017165839)) (node (lf 9224227824150620029082) (lf 9371846803936382615596) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725987057693) (lf 5903651735997144842254) (lf 68725987057693) (lf 68725987057693)) (lf 16846119099)) (node (node (lf 8265006124671624773776) (lf 878307492533633076) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 17114341567) (lf 846754799298174990) (lf 17114341567) (lf 17114341567)) (node (lf 7181459491) (lf 8781442897289941483546) (lf 7181459491) (lf 7181459491)) (lf 3211529))) (node (node (node (lf 145140367032344) (lf 3162439) (lf 145140367032344) (lf 145140367032344)) (node (lf 131403384938639) (lf 900805697045331996) (lf 131403384938639) (lf 131403384938639)) (node (lf 1794255) (lf 990890336124108848) (lf 1794255) (lf 1794255)) (node (lf 68726792429613) (lf 882802289357127728) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 12416458905) (lf 3424633) (lf 12416458905) (lf 12416458905)) (node (lf 319511) (lf 1144046256949018648) (lf 319511) (lf 319511)) (node (lf 14430150857) (lf 107760730431556) (lf 14430150857) (lf 14430150857)) (node (lf 8121131093) (lf 8707854102468317904964) (lf 8121131093) (lf 8121131093))) (node (node (lf 105014032031887) (lf 1116999920441557020) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723839311917) (lf 9298276004821570879540) (lf 68723839311917) (lf 68723839311917)) (node (lf 9298167940976811344028) (lf 792711605111881742) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 114852675792886373586534460)) (node (node (lf 6912548903) (lf 1035935129162006586) (lf 6912548903) (lf 6912548903)) (node (lf 96718788228421268288241696) (lf 78073915924494) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906676933) (lf 882790197950447642) (lf 15906676933) (lf 15906676933)) (lf 3375385))) (node (node (node (lf 927837191354318991) (lf 3424597) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 132503030849705) (lf 900815592649981998) (lf 132503030849705) (lf 132503030849705)) (node (lf 1071978770998018190) (lf 1112496872717058108) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8855504637150434525356) (lf 96765613834288) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 981886983952629915) (lf 107212853870620) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4362543157) (lf 9150422815860589019164) (lf 4362543157) (lf 4362543157)) (node (lf 16711753881) (lf 120954265763920) (lf 16711753881) (lf 16711753881)) (node (lf 16443547829) (lf 990900778263347270) (lf 16443547829) (lf 16443547829))) (node (node (lf 53328528793625) (lf 878307491728326696) (lf 53328528793625) (lf 53328528793625)) (node (lf 103916399665309) (lf 9150593976835685220424) (lf 103916399665309) (lf 103916399665309)) (node (lf 140202833862871) (lf 8117450176030667472910) (lf 140202833862871) (lf 140202833862871)) (lf 115457138711704186634616894)) (node (node (lf 1450153) (lf 963880284506996808) (lf 1450153) (lf 1450153)) (node (lf 869298094524989600) (lf 1112518860668239898) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 15504007367) (lf 7305703374689027883040) (lf 15504007367) (lf 15504007367)) (lf 3277089))) (node (node (node (lf 10403111059) (lf 3318163) (lf 10403111059) (lf 10403111059)) (node (lf 8855301943827497287824) (lf 1144024266179592264) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1531274456545771588) (lf 1062952878165819452) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 140203773485287) (lf 891816085681651772) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 121506840682651) (lf 16107724944) (lf 121506840682651) (lf 121506840682651)) (node (lf 16711688377) (lf 9297996769550045495326) (lf 16711688377) (lf 16711688377)) (node (lf 8255135771) (lf 16576938064) (lf 8255135771) (lf 8255135771)) (node (lf 16712114361) (lf 1062970466929311836) (lf 16712114361) (lf 16712114361))) (node (node (lf 106113677910161) (lf 1008913530458210348) (lf 106113677910161) (lf 106113677910161)) (node (lf 9298023808194401632412) (lf 1144046261780856928) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 70925010329681) (lf 6493974574551758274586) (lf 70925010329681) (lf 70925010329681)) (lf 70926889590881)) (node (node (lf 12685025453) (lf 1026938375871692886) (lf 12685025453) (lf 12685025453)) (node (lf 954875284611965122) (lf 891800691847618592) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 16175112361) (lf 882793493264105504) (lf 16175112361) (lf 16175112361)) (lf 3309873)))) (node (node (node (node (lf 1543626759) (lf 3350935) (lf 1543626759) (lf 1543626759)) (node (lf 11879702671) (lf 1144040762276560998) (lf 11879702671) (lf 11879702671)) (node (lf 5436416069) (lf 846775148047990832) (lf 5436416069) (lf 5436416069)) (node (lf 16040960235) (lf 999887086797176864) (lf 16040960235) (lf 16040960235))) (node (node (lf 14429642887) (lf 3285391) (lf 14429642887) (lf 14429642887)) (node (lf 16443187381) (lf 6862999526919656341528) (lf 16443187381) (lf 16443187381)) (node (lf 52232641372183) (lf 1112510067393658948) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056437) (lf 891820483728162884) (lf 2056437) (lf 2056437))) (node (node (lf 86441664369572614550765582) (lf 878300893853155356) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 35738222026781) (lf 9371846805035894243374) (lf 35738222026781) (lf 35738222026781)) (node (lf 12839492374438441861148) (lf 693632413309550606) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 68727732019293)) (node (node (lf 12148121769) (lf 1026927929504596020) (lf 12148121769) (lf 12148121769)) (node (lf 12819226783) (lf 891811142040076302) (lf 12819226783) (lf 12819226783)) (node (lf 59930162520133) (lf 846761397710192666) (lf 59930162520133) (lf 59930162520133)) (lf 3195149))) (node (node (node (lf 17985536028) (lf 3162443) (lf 17985536028) (lf 17985536028)) (node (lf 26941189365801) (lf 1144000076923781148) (lf 26941189365801) (lf 26941189365801)) (node (lf 1925339) (lf 1062946276330856496) (lf 1925339) (lf 1925339)) (node (lf 13429788191944845590572) (lf 8781532981377116962864) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 50029859676187) (lf 3539321) (lf 50029859676187) (lf 50029859676187)) (node (lf 1515687) (lf 9150296715071022415900) (lf 1515687) (lf 1515687)) (node (lf 16711950551) (lf 990900781685899334) (lf 16711950551) (lf 16711950551)) (node (lf 8389566517) (lf 8781650085962545086532) (lf 8389566517) (lf 8389566517))) (node (node (lf 122608365592719) (lf 878294296917508126) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723570745373) (lf 9150593969139103825978) (lf 68723570745373) (lf 68723570745373)) (node (lf 1826911) (lf 8781442890692871716878) (lf 1826911) (lf 1826911)) (lf 139104664527069)) (node (node (lf 15503532199) (lf 1144021520219095098) (lf 15503532199) (lf 15503532199)) (node (lf 106115691421873) (lf 792718204798894106) (lf 106115691421873) (lf 106115691421873)) (node (lf 1876165) (lf 999883785980477466) (lf 1876165) (lf 1876165)) (lf 3490073))) (node (node (node (lf 10738606222) (lf 3359063) (lf 10738606222) (lf 10738606222)) (node (lf 106114751766697) (lf 1008908580776837178) (lf 106114751766697) (lf 106114751766697)) (node (lf 22549364817) (lf 103359462211635) (lf 22549364817) (lf 22549364817)) (node (lf 1957999) (lf 990888683635441712) (lf 1957999) (lf 1957999))) (node (node (lf 2214830107) (lf 107213927612460) (lf 2214830107) (lf 2214830107)) (node (lf 4362543145) (lf 1080987066340999196) (lf 4362543145) (lf 4362543145)) (node (lf 1117010369560772760) (lf 135804584968272) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 1040503) (lf 1062970465587003472) (lf 1040503) (lf 1040503))) (node (node (lf 53330676293661) (lf 1008913530189774888) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115557138605) (lf 9371981927318366765128) (lf 106115557138605) (lf 106115557138605)) (node (lf 140202699579551) (lf 882783600880680974) (lf 140202699579551) (lf 140202699579551)) (lf 140203773386943)) (node (node (lf 12483674284) (lf 131954818703432) (lf 12483674284) (lf 12483674284)) (node (lf 811075) (lf 84670985691162) (lf 811075) (lf 811075)) (node (lf 131407143297191) (lf 8707655924293503942688) (lf 131407143297191) (lf 131407143297191)) (lf 3408169))) (node (node (node (lf 14295670941) (lf 3375461) (lf 14295670941) (lf 14295670941)) (node (lf 483379) (lf 1117015862554853472) (lf 483379) (lf 483379)) (node (lf 14832804051) (lf 1112519962461585468) (lf 14832804051) (lf 14832804051)) (node (lf 8855513644349823500462) (lf 8781541995173441486908) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12684894365) (lf 878287699444989976) (lf 12684894365) (lf 12684894365)) (node (lf 67624059232283) (lf 1080987066475216926) (lf 67624059232283) (lf 67624059232283)) (node (lf 14832853147) (lf 1062970466325332060) (lf 14832853147) (lf 14832853147)) (node (lf 8389615723) (lf 1071986462277091436) (lf 8389615723) (lf 8389615723))) (node (node (lf 106113677893785) (lf 1135014320024813612) (lf 106113677893785) (lf 106113677893785)) (node (lf 4362592315) (lf 135799215906830) (lf 4362592315) (lf 4362592315)) (node (lf 53332555735073) (lf 720660608143589402) (lf 53332555735073) (lf 53332555735073)) (lf 14167680482238421467232)) (node (node (lf 15906349229) (lf 1144031966183538774) (lf 15906349229) (lf 15906349229)) (node (lf 1630279) (lf 87968916832288) (lf 1630279) (lf 1630279)) (node (lf 16712081609) (lf 8781532972581023940640) (lf 16712081609) (lf 16712081609)) (lf 3473717)))) (node (node (node (node (lf 13355835527) (lf 3522881) (lf 13355835527) (lf 13355835527)) (node (lf 105015240155279) (lf 1135043458626453624) (lf 105015240155279) (lf 105015240155279)) (node (lf 1646789) (lf 891809487940640816) (lf 1646789) (lf 1646789)) (node (lf 16040943843) (lf 7305757426680649449520) (lf 16040943843) (lf 16040943843))) (node (node (lf 3825475609) (lf 3359091) (lf 3825475609) (lf 3825475609)) (node (lf 2007221) (lf 8486340027006813945880) (lf 2007221) (lf 2007221)) (node (lf 14967038163) (lf 1062957276212330564) (lf 14967038163) (lf 14967038163)) (node (lf 2056419) (lf 8781541999571487998020) (lf 2056419) (lf 2056419))) (node (node (lf 122606352326811) (lf 954870333855924252) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723570860085) (lf 8486340042399976734772) (lf 68723570860085) (lf 68723570860085)) (node (lf 123709890928797) (lf 7231844330904412749838) (lf 123709890928797) (lf 123709890928797)) (lf 70926889492541)) (node (node (lf 12081004712) (lf 1135014320561684532) (lf 12081004712) (lf 12081004712)) (node (lf 35738356260913) (lf 135799216144398) (lf 35738356260913) (lf 35738356260913)) (node (lf 1603345245797105732) (lf 8781496940485470027802) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3326221))) (node (node (node (lf 148437157003279) (lf 3342667) (lf 148437157003279) (lf 148437157003279)) (node (lf 1369121227842879528) (lf 954849992085504030) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 15906611405) (lf 1112519961656279088) (lf 15906611405) (lf 15906611405)) (node (lf 139104127639725) (lf 8191246178216592326704) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10404369013426366930962) (lf 3416479) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1466535) (lf 9150341751067296202780) (lf 1466535) (lf 1466535)) (node (lf 16711950549) (lf 1071965570347876403) (lf 16711950549) (lf 16711950549)) (node (lf 16980582645) (lf 1071964472044535876) (lf 16980582645) (lf 16980582645))) (node (node (lf 8191210140627843104910) (lf 1008913529518686238) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 95509714830349899919622172) (lf 9371846814931498893376) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 69825498701855) (lf 846754800640425998) (lf 69825498701855) (lf 69825498701855)) (lf 1139548161054703836)) (node (node (lf 1384489) (lf 1008913531800387648) (lf 1384489) (lf 1384489)) (node (lf 106115557171361) (lf 891811142845382682) (lf 106115557171361) (lf 106115557171361)) (node (lf 16443547845) (lf 8191345245313766752282) (lf 16443547845) (lf 16443547845)) (lf 3277083))) (node (node (node (lf 11812470929) (lf 3490135) (lf 11812470929) (lf 11812470929)) (node (lf 106114751733905) (lf 1135012668878323776) (lf 106114751733905) (lf 106114751733905)) (node (lf 14430150867) (lf 990895278289027123) (lf 14430150867) (lf 14430150867)) (node (lf 1648378493627318318) (lf 1062946277673500720) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 51131384569883) (lf 107215269789760) (lf 51131384569883) (lf 51131384569883)) (node (lf 8120639529) (lf 1144046257217454108) (lf 8120639529) (lf 8120639529)) (node (lf 6376104027) (lf 135805524607056) (lf 6376104027) (lf 6376104027)) (node (lf 2089207) (lf 1071978764487606352) (lf 2089207) (lf 2089207))) (node (node (lf 10625756967207516225560) (lf 1116999921246863400) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 139101174472877) (lf 1080987070233313366) (lf 139101174472877) (lf 139101174472877)) (node (lf 9371954918371161194654) (lf 999877188910710798) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 1148553160883421374)) (node (node (lf 15704998062) (lf 963886881576763476) (lf 15704998062) (lf 15704998062)) (node (lf 1859779) (lf 1112485875721568288) (lf 1859779) (lf 1859779)) (node (lf 15504023721) (lf 7305757417884556427296) (lf 15504023721) (lf 15504023721)) (lf 3522857))) (node (node (node (lf 116560313417874) (lf 3539301) (lf 116560313417874) (lf 116560313417874)) (node (lf 1532083) (lf 136355549151352) (lf 1532083) (lf 1532083)) (node (lf 14832804051) (lf 135802303545404) (lf 14832804051) (lf 14832804051)) (node (lf 16175194349) (lf 1062952873400860732) (lf 16175194349) (lf 16175194349))) (node (node (lf 990895282853224602) (lf 878300893584719896) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12819341499) (lf 9298275992726942973982) (lf 12819341499) (lf 12819341499)) (node (lf 14698569883) (lf 1062971569863491678) (lf 14698569883) (lf 14698569883)) (lf 17114833147)) (node (node (lf 123708011454621) (lf 900827139535339566) (lf 123708011454621) (lf 123708011454621)) (node (lf 4228341807) (lf 135805658841139) (lf 4228341807) (lf 4228341807)) (node (lf 15101321437) (lf 8781370839695903424538) (lf 15101321437) (lf 15101321437)) (lf 3227907)) (node (node (lf 15906349229) (lf 1117015865977405536) (lf 15906349229) (lf 15906349229)) (node (lf 12027736542807803314182) (lf 999887084515123232) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1117024664420122824) (lf 8707755003485306273824) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3408183))))))
set_option maxRecDepth 524288 in
private def p37536 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb2c00e822500a1164630486070b221762853c6bf0e81426627e81312131429685280d701c63662852cde301ba35c2851c78f214322ec3cb4a5f87521c7452f509f87ba10e21f8c3d907e14276732871d1cd9426e0f090209e13077c44bc27f1e1121964df89cb0ed2271a414c865112e20a284cc0cd212f0024025509581b6039c6df50938236406a848c7090eb9423e3928634a11b08a416550678a6214b438286c920cd0c3e13f8393061d421e0709086a1170024844c22d1e0d421e07380db1af142162bc8516a10709fc1875081850601f283fc3a1048141f631386a6a02703748098d96a0571604278902aa0f70e8c19f50798c46076a83bc18f03160bb41e3507588be1a9a839ce7b20e31c7474148a191421a52837c06b00fd41b600480d2a0d708b480a5069874638323e5c8750f95419e23f9063a0c61a9a832c1312025416e21d83d90a56123c23e905a90b722c442d506387be189421c50618c4e417e31286a6a0bb08b48164fdb89e23f6a3e8c8170fa1416e21c90598c42187c35350578742057282ac4910a69414e243852aa0a30f2c516504f8346413614982caa0971c7c764504981f214b2823c00d0871411604d807aa08713f406750418eae15827aac43b1ea940fe21c903d87be1a9a81dc2ed078940e62b58516a06f0bac1e35035852601f2819c4fd01a5204e44b8812a063205c3cf47cf912e1f3a817c22d202d218e45d8862a05b188c33c502b890e14b2814c00b204f188c21c502589e21582811c05f009d4086116901f8c46076280ec08b1e8d406e0358744a033121c03d501785ea405631181dea02701ac808c4fd0199403e37186df0ac9403637186df0ab5402e09b839900a1402621584250ba21a0c33b5007890e14ba802c22300993fae0938fea87d7107c37884db07d617fa801c305019d400603d835900f91efe44b87be9fe33fc40194fff8156122c03d4ffd83f2099a7fcc7251ff13fee035807a9ff307a40738ff78c6a3fd678980349fe70a040074ff19e2618d27f7cfe11e0d3fb62e8841b08113fae11680509fd308b402647ef90de1fba7f3c06b1fcb046c0664fe3824e15727dcc43b1f713cde21f8f369fc3048409282ca9df306bc77c488d8aee11622b1c86f1119157e2b1842f0abd3f7e21884370ab93dce36f83951ee51d7636f875c9fbb03746e94fdb8b0214c241fc83f08453f667dd88429faf00cc2298fd58f3e205c4244fd3871e0f1a7e8c8a90f213f3e233852a911722ec4454f779eee0a227e6c5f909b13f2e0718d8885f709dc05a82fa9f9309dc17d48c5918e23127e3c4eb022202ea7e2c2c507993f0e0bf83ca9f8305ec1e54fbf9f6600ca7dec7a31f7722ec4124fb989060fba7dbc7bb0f293ed601883e51f671e7c40b882c9f6321ac45c88409f5f1b6477c481f903e208446147f591621fd2404c8c710113de67bc82888fe702ac03d47858f0a1fcc1444fad8b421a9a7d5c08b08b6126a7d4cf8505113e9e1b4864e9f4b1b7c2a7875d058a12aa7bdcf7b05111fee13b8381016a1b5417080850ff53e8e251855c9f4311dc35342878daa0b541434f9f815601e27cec3990ced3e2e3638f8a9f330bac1c78261078d3d1e36a86af1e1e1ba442bcf9910ad3c7e0e282b11e3e1f523fdc11505623d1c3e447898f121fea144c27505113e6e36f86ff0eb1213645f884c8ffb0ac437487fd1f33231c45547db913a1f6a7cbc2e3078d3e5632283ce915f22c44574f938d8e1d0a7c8c7b711693e3e37f87409f1b1f6c44e88b29f1719043a04f8985be3e1e36a82750d620a1e37482871f0b3dd44564f83873604e209fc48700fd04ee09d82c5027d1e1e22d878710a611c23e6c79711761f327c0c6cb0e853dfe3c4881e9efb0e3c1e647b391621eca442c89d11093dee7bc80a0913f1ebc050478b8f16227c34a4f799eea1ec27bbc81b1eeb22fc3f94f738e161d727b8c78b0ffa0ac23ecc8b10fb1220646388809edf02847b6c2b11e3e1eba7b5c6a305951ed63ed889d0f69206640c83aa9ed31b7c1cc875d0ebe1a8c10e82ca9ecf1bfc39f81fd0e851ede3c387b69ecb09fc36f870b0d4d3d8e1bf8f618df60be613b82f89ebf220446387d49ebb231c42b4f5b8dfe1d6a7acc61d03b11d1e2c280ab01f2064a3a2c4f701990f3e3a386970e890f2e1e782b507953d5e5a28b710ece2dca7aac0f91ea712442964f51823e3d3e03580cc9e9b0e3c3ae4f4b8946101a7a4c8a9104d127636d849c8423084415887e71e8f22c4400440987b610223f4c89d0fd13d1611f8f438f2e22ec3f64f41843219da3c0c0330f321e0441383e69e7f0b8c1e44f3d8f363cee44b88649e731b1c3534f378c3a10e279ac7030e853cce27c86a69e630c0408e80ca9e5f1cdc3534f2d80323cae103803c9e5313f421c4f27842e0132792c2ed07993c8e24c869510b23c8645f88a0905f22e44174f1f918e1ff278ec01900793c6e1cd86ff1e193c663ca8f1791721e823ddc8b90f753c563de88bb0f453c4e446886f0f3921ce43a88729e230ddc13b831505f13c3e22d84989e1b1b7c2a9875c9e171b840db82ca9e130e54385830e9e0f11340284f0586f605441d94f038dbe19c4780c1bb0bb13bfe1678275064e0a1a77ec1d303960b2a77dc6d90db62d8a58ac37706f22c521d6c2cf06260eb277cc5890b8d) (ReplayFast.packedGroup 6 0x1ca27edcd9704023f6c73e84eb107e0f4c7379109888e007c0284fdb89e2112c2b08fdb112e441e21581de8a8322e40198541220b0404880c7951e2e4266009803a8a83161445c85411f8f3f1c3d145bf892210ec7aa85bf07ea13cc27a90678b561a9a2a0ce7f11721e442a08e7d20ce3a0401c823501f2316462e80590066004c0c5818f0f3200f401d809b05da3f4410081110052365c0df90150e8a0c2c004806f0596424e2e981bca0cf000c019454181f222e43c8858109e2150282ec8931f8f42840194541807208d402c8033031e1e5478b8fc70ac20e3c83b40038f2a3c5c3ce88990c1a081c820803d007e150400187fe9f8f11242218e811e5a39ba000c1111f8e000401d50418c1a081c3304fed8b0213c422485609f5710742044f4b8ba21022787c01f10413be6223801f0095232e00987951e2e00f2463c3d30ffd22ee22188ba917f0f6c00748bd832a200a45dc4f11f4522e673f81e70f2122c613f90668ff7051c3fd42878d620a1a454c1ed2201229e2249040914b1b6c7d548a38db23be2450c4431e95172636c85c88b971b642e545c78db2171a1f2c3d107c90fa61e883e887cf0f441f342fd84ee0bf224cc6db0931227636d8f0e8dd71b5437546e78daa1b9a374c6d50dd1126e36d849a8e9f1b5c3a7440387a6100a1fdc3d307f510061e9840087ff0f4c1ff428d84ea0a32142c27505090a2e13a828a87fb0f4c1fe43ad86ee0eb2448c0eb212521d6226905c909f112c84c4821888a3fb23efc8210fbd1ee641087b88f5b22c43d648179162213a3c1c8170f051eae40b87aa900322ec40040079176001a033c87500cd217e43a885e90a721d442947c390ea1f0a0cac89d032921ee44e887a90f322fc450486f917e22f2435c8bf10f1202e45f880a8fc322fc3f047c1917e1f023f1c8c70fc51f1646387c4907b21bc465481590de20523bfc8a90efd20ce45488328fff22e43ff477b91721dea41cc8b9112120de45c886a8d2b229c34a4805914a1a52401c8a30d29108e41e8422900320e421147ff906e108a158c80505611f4e40182b08f5b2004158477d8ffe0ac20cac7d30329019e3d68066800f1df400347838f06001a3bfc77f000d1dee3bd80069eb71b7c7ad4f4d8dbe3d32206c3db081910161ed84048eb31b7c3ac47618dbe1d823adc6df0eb511961ee846487df0f641f7475f8dbe1d7a780c6e11e01176637085d89dff1aec77f440b87b6102a203c3db080d164e1ef859287db0f641f643f587b20fd21f9c3d907e512ae37184aa8b7f0f642df50b9889a42e2881c1f51eb13bee36a8efaa203014c10b811b009e10c40ec479f88ce14b23c8c79f1cde38843c890ff80a643de00f84471e4d43260f681d88f231e7c7378d3f21ee03541ed8c5d18b21e440358745023a0464007802321630b2c054829300f120ee7dd878e904f07b40d047bd839e06822dfc43b091e16fc1fa47a18b0a3d4a3c8cd3f1c421e7c73790f71cfe1e446cb479789ea42c23c8c5850156121c7dc8e6307a2004c06a807b00c21e4420784d3094639f408884eb00761e8c45d87970f7a20e401980c10846078417a860b03b91e46009879100661e5445c841d0f42134c01d84a321911e461e8801303c24304740860d107622a43c88827005a0f9c87ec1bf21f716540d04fb987b610647dc483b8f4a20ec01d80b7084543de07c801300621e5445c87a10076040487b901b1b2d43e618686a69ea710ec7a950f7802600c43ca88b90f4200ec08081111cfa13c42c0889588863e8a3cfce210f3e34fc73f8c5d18b2434c44a80d521eb014c2c287470156121c1e1818b1fc2007410d804d21d71094217852c912b3a0c00a8e63082603e41e98c5d18b22254454882710660f941ff84670b82073c02985850e8e02ac1e1818b00f63f84004821b037922560298799112a00dc87590ec913321bc44c50ed83c243b2879c5a30b661a9a878c43b07b2120c1fa50ef83da43b610b81d703b210c4313830f009d43ae08d87450012012c024844d089608047408e7d21d31834873c74b0cc13f8e22584f10b023f8a872c44d21c7088c33b50d387b2107c7dc5005889a4012412c2010cbd1e7e8698e6300721e7c06a83d31c42315c62d841321ba22ec2c28824a1bb00641e9878f0f4620c486e48259cfe1e5c412883900660f9c1f281e10b2a18b42338423039e13740d3852d0a5e10ac365874121c31c140ee50df813604040c550d380721e7c21d83d901aa161424185350a5a13d43a086c707e91e7e3cf90d51a7d1e7e86a879f21a520d630686608f3f315c62d840f00320f4c018879f0f2a1e5c40b88b9117620d43d0878f21bb0ff41ff8f1d007606cc1c2808b21b700b401582dd1e3d1f9e158880111621f9c1074f5f9ebe0712869d0c30b0a435473180310f2e22ec3c7879f102e20d400c83d308263ed41fe802b08ce434a86cc41121af433c22a4793902e1e4a86ad0cf2195434e24a809b09a543460778744a19f210c866d0a10061432e20a8454a193044473e50c784020762862c6c70e81430e1ec8fb8a183188c10c81d8a17f1c9428b50bd802a00b2790c2b10d2a3c843ff50bb83a20b2a85cc01d045e013285bc2e300f142d61768078a16704ac16550b189e61a9a857c0e101b635da403c2b11042201a856c8bb0f7942ae31281dea153)) (q (ReplayFast.packedGroup 6 0x7848b6c0d5000600c430e879503ba1eec17a80f91cf645ac73783db003e03ac6cb800f09ca018405f516b81aa00c43cc8fd1002a104c01691698b62459e0df81a0a2cb112c2b05147842e440a244c43d228d11e623c84890d4d458e27280bea2c3137c28a515fa06200c28aec82f1045456e06a8003220608048a651598b6206828abc82f07fd455634291538b62193a8a8c2012205453e1c89082a29b232c018514b887a16e432986c907e94526001843d03c2451e2de83f500ee06928a2d0cd1061450e3648742a28310f434285af0c9d44fe0e882f2a27b1c3c187513b8596024e0478093001d44e678b803aa26f06fc11f513580261e8c863803ca2671c7431c51319ee619f2897c5d10809419e1f883ef08f21b348334f2988923ca2896c7a90fde08fa895c48b07dd44a6100803ca24f1c7431a512589461012891c41307c9444e0098f2aa117086433c507190f2220a7d1c5831f4523260758f4e8807160c2ae437d842a0b2a001ce7f000634fc464837d1cf6100c0808127023639f46cb84df01ba41c43ca80349193079c4648e20a0e30df473d80dd1cfe1eec06280bd0c1a40a617a906b1d01100e0018d3f06fa39ec73f908b1c42079c0198e7f06fa39ec0018d3f211638840f38c5918ba1e743ca879b0ac620bc79d91231d02113488984210c1608b48358f070012007c00d801d1cde41c4741840301aa03746cb830b2161100e1be8e7b0a32145c233856700220df473d8c5918ba15ac73e84030eae225c16584fd0de202bc81484db083e1102201c67d0abe170424a8402a2471e742b18d3f211638840f3860d2225447e22584471cfa39bc463c4df118d422e3c880531d022324845803701aa03746cb8f4f085e43b610b804ea117183481882170092013c00f844b1cde39f41e9892389be20fa464c053115243b2001ce7f0006248c464908b0065445610090c8a11704041be8e7b0f2a3c5c3dd803f0076080400880191cde40541ed82f51f2e365c06e901389ca02f27cbc06b001d232673f800312462324019492383ce422c71048c986fa39ec3cd8f3b11923e5c06a80dd2026365c73e806b09be032c1858923222a159c28987f388ce1fca88ac0392229446e2e98676a22b016483b4f979cfe232471081e70f363cec3ce856306fa39ec7cb8567124618d421085169f2f248c7cb507381d63fea7cbce7f0f3a158c4648e2103ce18e42ca87951e2e1fbc00180ab1c4200e402c8013032200f41ce8201048640540df83891f2e068a491ce7f06fa41ca464c00306fa39ec73f908b1192182c10c90c891931e742b1911280070df473d8e7f1d02000c88288c922163882284c88b1002142431a48c9a20a040430688c901ba365c08f811d023201ac73e84df0066035462c8c5d03c242c410981d9086a003c0088023007639bc3d183d3100123268828030818b1eec27291150175000e73f8e8106fa39ec62b8c5b018a38840f380030065198626f88008007081c0f3860d0f3a1e5400185630fde226478b8635047e0904820865f007a00fc38e8717035e0dec16b874f002e1eb446440c59cfe3a04306837d1cf603144918661006203748098d971cfa137c0198f4f086e10cc03580cb18b231740f0830b03b2004c0078201042600f405487a300f2200414983d30596008473746618c1a1e742b191130f3a2264306911b0402447c330512189be1ffa88fc5831cfa44763a58e82a23707843ca81d903ae10dc17a8f4f1b2e037488cc7bb09ca02fc88ac0050ffd248e06a80311cfe3a04306837d1cf61e742b1911303c21e5478b817d02fe004c01e8201039e099a062ce8106fa39ec73f91151cde031449183db18b2317401880dd1b2e01ac065800f0616008401182cb01520f0c0c649239d0218343ce87950ac6248c88949338b821d2432e49239e2e0784009803d0402076421b892301ba445a491c1e100263c5c01e820103ae0764386843708624264740860d1f4639f426f81110ffe365c491830b0a7e1d8449940c581aa00c474091151cde39fc306837d1cf61e742b191130f2a3c5c1ed8e7f1d0218341be8e7b18b231740f09099002600f410081d903ae446473e84df02221ffc6cb83d1018a0c2c731800f0042008c16581cd0b6e068288cc4a31fbd445673f860d06fa39ec88a911900660f4c0f0803101ba404c6cb8e7d00d6137c40080cd0f4610dc8638f1ca23344541e9860d0f2a1ffc26e84e5222f3d3c6cb511581aa00c41e9860d0f2a1ffc27280eb1b2d444e8388634a223188c887c445221b174433b510b83ce00ca845c1e1218102a605180a9059541562228406a00f169445cc5cd0b251e460298223089a013a2a0c01300790df645c803306fa150469f88b90236365c0938e7d09d603e42c28790903f111c00f8fe88f2339fc3c8860d1d0208b480a830f0e1e1c1480347918f3a158c3ca87ff0c6a0f443898e63087641521bec585117200cc2a08d3f0f2222e407c8e7f0f2a40c41be8e81103e422c3a2481f905e08b46cb844d1e0e004400f8e6f07a6207c73e84eb107e182c80a889710ea19f42f185c107fe3f6e20990c31cc5207e278855d092a0ff42098f531cc50df63ce8563206214140a2860d0c6a18cc38986b306fa08047ed874509ee0024298842500a10df644c87ef048208fc330837d05ae1d9c37a83af103e) (q (ReplayFast.packedGroup 6 0x445c73e844322fe15fc251855d236b040401d5117821e00ea710d117236a398c7108413003247740018de123e2365c27b843f18b231741f383e50b2a119c299852d0e6e1cc48f987a510660ff41ff84950b8201ac23291e6a3e7000c6f0803b021e15fc73e51dda3ba208a710c0031bc247c46cb843f0032316462e80d500621e543cc8f171e923c7401d810f1cfa47cc8fb8e81040e388430e81f123f31a1432751f7887e185c33f84491e5247d61ef9194a3e715fc27b843f0b2a16b42d083e908ce14ac39886a700e2476624f8464a36b47648da9117a3b239fc8618e63222e1e8c8508fbb006607840f38e21039e06842ca91d788260f9a88bd1d70032445a8f8c01923df041406b91ed80763c6401851eb8c1a3a028ecc41d23b147a623f8464a3cb10fc39b84930a6547668ec8e7f087e103c0018de118b23174737801923ca107c73191170f461e948508fbb106600c41f283e707fa0ffc06b84670b2a12542e08d9709ee01ac29984650e6e1cc48f3d1870b261a9a8f2ce6f23af00640018de101aa00c43ca8f1723ae00ea8ecd1d923c7107473751e1802600aa8efcfb300614766207801923b2445c3d190a11f76107c73183e7006616540f081e70f7a38828eecf17222f000c6f0917f007604040829116a3b7188c79451d981aa000c6f080310f2a3c5c84c91d7820a03cc6cb51d583b207740da91d3872208ca8e8c56b0a25102e2ea840aa39f1cc435391872379472e24a846709ad3f1e7e38f1ca38f084c0ec51c1822200fa8dbc0790da201ea8d9c38b078d467e2268fe8a327121c040518b892a17042064fb39f660f9a8c3c61b2307186435341cb89ee3cda001c003230e460c0e58e6f088e007c2038409094e1874785cc590b6207d488181dd03420e440e88f0a8397072c73d800322e2398c209919f23263a02797c61b0c3211e20e5c1cb0006316462e843f23160f6c223801f0812101c2e7858509423cbc3cb8737090a14d2797c43f087214c430d8f2ea35f1e5c353861b0871462e00181cb18b231747378015236646dc73185b12382462c21984f7235d470600a81cb0006316462e842f231716148c551b1889a19fc30b85b1236146fe2ca83e690db2004436518587b210f421c5183a30e072c0018c5918ba34fc8c18e7b230a39bc1ed91c11c4246fc3d190a1006600c40f080dd1b2e16c430e910303ba0c2c03581a1036a003c01090b0a38346147378e7b0396000c62c8c5d0d0a45b473191c70f4642847dd80330062078406e8d9700d618748e491c108523d3c08c811d1dfa472c3268609239b1afc3a151cb8b2a16b42d083e90d4e119c2508464a383000c32791c10ca14726280830d01a1471e8d48002a38b06fc01651b99e2e46e28e1c1f10c9d47062d68742a30b000c8b88e63082646128b8c43d22e146fe88985411d020804886c617088a19fc886517f89e213dc73e917f1b2d460e8c18c5d18b2000c0e58585090e16c421f852d0a6a10dc27a84f30e6e1a9c8dec5cf0b2546ee0368464a373454401e51839a7e461c0018e6f236639bc00191510b7a460c73151b3887e104c8d98e62a36f000c8dac43f236716bc24183eca30f10748c351b1a00e46528d7c61d03ea440c79b81dd045213d484151ad83ea06828d5c4f509ee420a8d4c5410402469e30e81f103b146960f08032a347040484c51a1823601428c6c4ff0d4d461e8c38d3f083e398c8c6919f800646761169102a33700543ca8799105e3f447a483ff217a0f9c1f291998b1206bc2e386b9232f220c435859ca32b10fc325909f8e6e1cc43cb909f0d4d4636737840f1d02463473d9193815600540e580030b6206c403d846707ca20b43c99031217a00cc45ec1bf03c206820d8c3d318ae316c030806b1b2e03742728fb5006211ac2348795105e1ffc3bd83ff0c2618540d888bca323046c464518f83f61ef28c6ce6f002a317462c8003039616148c4843f1cde103c8c5843709e213cc24380ab0a6a01ec39b80690f2e164c25585e709a9462e21f85310a5a1cdc398846708ee0f9435388230c3220bc2c985c107fd462621f85ad0b421e5c298852d0e623e828c0d1810061461e737840f083e398c8c2c00322a2460e00a80030c5205142a087a30f4a3eec7e8883307ce0f9401590bd07fa0ffc2c486b9010e0b742ce80a10f7221fa8c0c7991fa200aa8bfc111007545f60fa864e8b7b16f48784f4b888a3d2a8b6c61d03e245028b5c7a3214200d20e5c00303ea072a8a4c7130c9544d626a85e709a512262de83f48397122473181cb22d639bc22291351a7e08b400f9178a26b000c8a480d5006e187485091348397452406a84891cc600dc3ca8f171d02072c710911322da34fa8bdcfad0ca545e6026816300a145ae8b5800283973a04001861d2292035401b87951e2e072c73790ff1a7e431c2a04761872a1c2c3b041cb800618748a480d5006e1e647a48795105e3c5c62c8c5d002a104c1f383ff0b2a1a143278425039634fc78e82010cb603ac0ed889716213eb62d68faca2ef0f6c1e8841d1142248c73e48038b3a21ec4015175884a10c43275173910a1f4a244c489000545c62d783f08397014c342917103a6072c7f0804b009e006c10f82caa2e3014c138826b077605941e1821b22df012c00d82caa2b7185c33f864ea2934524731915b1a7e) (ReplayFast.packedGroup 6 0x488620f912aa053122c814521f840e00fa90ec71d0af2146a373c2d50dcd486e298852d0d921c043535219883a3d2a90bc40f1e95485627884a30afe1034337855aa427007c908c3db083a22828bbc70b072a1d6a8b0c1371eb520164398804a1f3034c87c85648b730e4c06845a78b4e16e4353508d8f5621a281fc627087140a620c83ee9fb716dc0d14fb38afe14aa785c43f0c9d3a06278843f0afe14b4298848508ee39fe3989187207d39ee2788f369cdf3ecc01b4e6387c627026f0c6870c11365e23f91869a7f13c42bf852c98bb08948464c5b826a04dc1654c598ada4582530c0f3117f01ac06844ef888e3cda276d0cd0f1d06c62b6806789be151a001c0031bc213b407180310f323d247e88795105e298469f8c5918ae316c62e81b101623f6c73183d109de004400f801b003a39bc20990bd1b2e0f941f3802b037e11ac2348595013a027c0d1806705261dec16581ab0b1a0dd42ce887b0fa513be7ed8e630006378427680e3006240c42778a611a7e22fc2098e6f088e101c2048f4b094e3a048bb860b0c1a3c2c73f48bf836201ac73d88bf1cdd39f616586f10c1139ee7ed8e6309da000c6f081b100d6038c01887991e920f9c2ca8fd109de42f40df8d971cfe003c0d088e103f6017a033c06710fa16742c483fe9b2f18a481441b189da13bc5308d3f242245c473181b109de48448b88e6309da365c27280031bc2038c0188795106e298469f8e7b082639bc1ed84471142101c73e84950ada041c2a34e7b89de48448b88e631cf613b2908c4ed09de298469f8fdb1cc648440d8c01f1cde104c0d852118006378407180311cfe40c473d84131cde3d2c740860d22ed39ee282800301fe365c6f080e300621e6c3e787991e921e543dd83e5036224742338e6f114239ec73e4fdb89de47fa73dc0031bc215b408391e302b6018482244ed89de298469f80031bc2316462e8e7b09da39bc223801f080e102425384a11fb6035406b8d9709ee121c0358f4f025e173c2ea82cb015a020414b91c90d4d483e30686329fb739ec2438e7b14c234fc27784ed1cde007c2238407092a0f6c4508e7d00621e5441b8f4b1d023f6c6cb84f7081217542538c5918ba03cc0358f4f00fe04bc8265209856a04f28f1c107223b13ac05d4fdb8006378408384eb223a1532276ce7b1fb639ec8618e631cf6298469f8c5918ba13b46cb84f723c60354243806b1e9e01ec068807f025e04ac056829f0596007400783dd07be109c35387050a65478e00a83d31f6a00c423387991fa200ac425c09b23cd13b600a83d30006378462b8c5b01ae3ed401887950f3240c44178f4907ce1ae49048e7f07fa165c22d84ed08e2212c41f86110f1513be27791e2a23f0b2c81ac0ad206913be20784ef083e398c0018de101c600c43cc8fd1205242f40df8f4907ce16548d650298006378407180310f323f4400a802b01360f447da84671e920f9c3cd8f3b0f2a20bc8188a611a7e316462e8e7f07fa12540d8806b00fa0a4c88f8e7d089604c427e856501a640a41ca9201803647ae00e82caa23f15b426f85170c5620fa814ce7f0006378407180310f323f44015809b0f2a298469f809901a640a402f804b089a47ac88f502994c234fc62c8c5d2402086c007842d00a106c61e880031bc2038c01887991fa20054015809b1f6a119c3ca87bb0a0a298469f8d9701fe139403d8061036240a405f520d8852140427f9205a1e60fd2859c12f216513be90291e289db13b427784712417214c40252059cf6000c6f09205087e482c06a80d71b2e13dc03584870a5a132c03d520ba40a00541e9840f083e398c7da80310f2a1e644178f4907ce482635c862907fa0ffc22d858908e21674903c87b10a1481673d80031bc2298469f8c5918ba481406a80d71b2e13dc0358f4f090e04bc095807b015a132c165852d003a109c00752059cfe00541e9840f0006378462b8c5b00621e543cc9031105e3f447a4802b013a107c7318fb507ce1ae42cb83fd08b63884238884b0f161844274883e9ebf06bc7af88a29c43116c24c8471109a2162530c0031bc2004c7108e7b01c600c43ca8f17222e39f43cd8f3b0f323f444179205240e298473783db0886128c45084050012468c251844309fa034c2b283950e1617443ad52078006378400980e318ae316c207802b005a027404f91e3222e3c741fe803b035a04340a7880710c2126444e84e10a2948160018de11c4239ec07180310f2a3c5c6cb9203820a4262900c30b05953ca682c8f28a3ff122c8a6c5b707e543e6185830d0eb529860018de11c4239ec8f88d970032038c01887951e2e445c73e84fd0076043408481011e3a1e647e8882f229a0f4c01c8c5718b6015c03580d321f2398c2098a6108ce3ed287cc06b1cfa13f462c8c5d09160fcc2d185b323b243e28fec6790bb619f28fdc0ad014a0b2a530c3fd07fe00ac8fd8a60a29b000c6f08e211cf6038c207801907a6000c6f08c5718b6107c7318fb500621e543cc8f17105e3f448a6803b222e0ff41ff802b021204348fdc89d0366027c8fbc80710c147ce3e787a6a2ff16bc1f64e219c4239bc009917ea3cf03cc7fd517f87b6000c6f08c5918ba45fc243803101aa035c6cb84f700d63d3c068807f00f6003c1c98293014a477601182caa2ff000c6f087951e2e)))) (q (q (ReplayFast.packedGroup 6 0x1f4442188630d063af464f8ca326ee4e4408081311b560364272815d0ece145a9c8c04b009e006c00e8253043e0b2c52c86f10ed629aa9bbca6f25fa43b2517cebd0d063aec02985851d5e4e4473480f7145e03746d59377109e046c03580cb0e963dcc53753918a0a0c4439083cf14d94e3e06a80e101c6035c7348eaf1b560a6403583730a3a01fa9c6c05308b237d49c5c843214241be018925d01aa038406b8eaf1cd236ac243829920dd4e260928efca70f004c22a924300594e1620a90cb248642f29c1c721067d4e062ba8ebca6ff01bc08c80cca6fb0a640cf537b83e607629bcc01f1e954dde6d58eb501e241929bac0dd01754dce79e8034a6e307fc9b7c61d25594db60ff865326d70d440d34663888e211c4208899106e15242a28101092a014420682010b82198a9b4c17d02ce3be29b3c05102e201329b2c12709460144206855f040217043a48662a6c715a422b5269885249a29b0c2d505154d7e392860d1fed4d7613b8381100d4d6e0d793598b1217229abc35f079d04360869098a6ab10a42809066a6a70c140ed50478a020c2482351b580e213fc8da80cca6a307d40ee534f8c1a1854401534d81ca15b426f90bea697038401b5349882e0f92838c5890c2241c47d752c7905e3c5c00c92b9007612549635347887e10dc31d8532a68b00541ff479f81aa1e7a9a1c5b10c994d06071915f8a2e457c434468b80e2119228ac3db0832228223ac515006911be23a868b08dd4cfe16980a0a67b022c44e440b8046102a8eec02123b94cee1cd80d2a67300043ca53378262034a99ac8b70dd14cce27884430ab540de12f9036a663105c00987950f323c5c7e8803d007600b41158085070a4cbe0d6932d85ba3dba995c0db00014ca6009925ba4b600aa993d24508ad4c9600a841300553e360e28f8d0dd14c8e1f18458a64309941e5531f88b611c298ed0a123494c6e0e087fca6331624790531781ae00c298ac01f088e101a989c08b1c4144be222912ea6230bb41e4530f8dd221ac4565047a08e0342986c41907d94c2e20b8452a613105c22a530784b20f2a982c43b07e94c0e0889098a60303f404052ff8a3a1b2439f52fd8aa64bee1cd875ea5f31b5417080850f5904fe13e8281027d4bde07d836ea5eb14f471052f3912e19f2978c0f9092201fa115c4170055089e113822b059522e62d188b8a5df210422a40018f763c5c00052eda1424bae4218454a5074a0c94a8190a4471bec1c0922311554ba62d08796a5cf1b8c36e84d48123024400752e5872e0e4c80a52e3890a1e5a970cea50222353296fcfd908a91b9e35886e6a5bb1e2446152db9f7e0f9296cc437085e4b5e37086df0ce54b5606d8034a5a7004c94052d180d201e23c0c3d10f012ac655c8ab1063e2aca967cf171e3948ce040807b04fa48ca966c60d0ffd4b2e89c87948a97040424a854aa593079c31a52c782021572962c01f1141145679e8514a58712c420347e3838a083c3f187d4a58300641ff4535a56600ca297c52f085214d295fc0d703ce00d295ec4370192077a95dc74b0a91226e818889aa57300641fe52b78c3a0772414c3e51052145295acfd508ad4ace0098541007600b40158385010a08dc0d690da911b104444652b1852201e2957c42b255b0c140ee52ab802a0ff2954cfd907c94a9e06e8030a54b01ac951c30501a119562f581a08c9b193421586548933021c16980a10f5e1ec47ae8f7509321a2c14447018e021c0c21c52a1883245c294fc41108a54a761ec843b08714a6e31190c8a5331bfc39f52978d621ba294ac38921054a4e0bf835907914a4600f844700994a3e35a82d906570cac144528d873219ac7ad528b8e0a420c1c89102a513199c3af528786f60eba942c08501414a0e061830e88a311447d88544a5031154922803ca4ff185c32850398dfe1d727afc4df207120fe08884eb107e00ea3f0c79921423d247af83e683d707140f587e10fad49f62788449087149ee2db87bca4f31a042268676a4ef15a422850ef915243ba419c833219549d60f6843709ee13d40ec81dd042a420a939c57508a1460e2329182a4e33f7c2ad839b0eb53d7e00a878f106200ac01683ff05ba3d7a8fac61723ea10e2270c01509be1382937c7db0fed16e62dc8f4ea4cb0714932859ca4db00541e8878f1062210c01583fd08a602742b8815500623ed43cc8e211e921ae41f3526b80a6049c0c850f581f243d2934c4370c9d499e07784f70a59499643587d6a4c710dc296526188ee12148c3525fa4ba3f54446525d81c600c292dd24308a5496627b80d0a4af44e43c6525581ba139428a525388463cec2894f5181d63d42928c0530236062a8c7c5b1231d493e36e8600a30719543278701230549363bf8798a497112c093804aa493049c0c75247a2722102922c7ab1091490e3c98848906720cc42252418c663c4c019523f9faa00ca91ec1270f2148ee4228450a2cb049c8b2523989fa050291bc01f001d48d630b8678907f1eac41f523380d20b2a918c0ad00f548be3829082a45b026c03e522b86fe08428aed15d07cd48a6004807ca44f3eec1f3503f89f640fa912c4fb0871411600c803a9e47129c20344e387ca411401544e189c6138420983fd0056021c791504588ce4112911c80905f13c8e1f283e707fa0ffc23585891e45) (ReplayFast.packedGroup 6 0x48ee26f8516a42b13dc8b0c439207b0f7481e512587b6111c278857f094610e47ef855b0a5648548b04e959e9248ea284c45500050e569f48e790a124cbc7498003072a38ac02c81e72216111c00f879d2142158c42191251d224d8c22a8e8b081e10242e890f11d2a16549075125872a4fa473c850927de01621cac39527da00ca33dc627061d0e5600193e91cf214243ce87952142226478b884325da103c1ca8e9508ae19ec6a48053003e37ac28a85711d2119ee9978e930006115c2b3860d27d239e42848039002600ec02b810112663a4433d93631b423a2c21d848324cd24ce22184a3224a24cc2af439598fe31ec2229379225e20842e886831a92128c0048011007a00ec33d82010202368433a867726aa034c1ca87070eb94fbe00f8514a7d34fa4715800327ce4fb60f0927aa7d34cbc749910b2142210c8658e828a13107c001850927d239e29f5c6230d063d029f4d32f1d264fa4019910b03c249ec71553e98b6e0fc421d8e8b08561e548508f1710864d8c74885150946004400f912f1a923a54889803d222a38aa284c50900054f9e0198a6da142299642190ca8a1310541e9932f1d2616dc53283f108763a2c1e78a6d0c5618bc22a90d50a12210a9f2c6770cea0e6c3108f0ca65f16bc245913ca2ff13f47a8513d887a0fd23d0c4f701de1e8263ec43d083245fa244c43d09110326064913c98f307840ec4113802600ec089803d070a31e463e88451fa200b4997802aa7c715c422953e188264ae29efc06b01a54f0625184d28cf700e49e0803a8ceb19ec2188674a7bb4f1c7c286e6a7b701ac06553d987b6008c00753d7894a15729eac75f1ee60e3c1b7529b84324a6a394c6fb0e51429635d8288a10f421c85253d38a7a4cf29e8c50d263d4f3e1998288a79b021c05053cb90123d829e4c6b705114f1e3588288a78b1bec7e453c387321d7a9e0cd4902223a429dfd10100614dd627293751f6e00d29dec5952777119c1f444ed802613b401653b988aa3f5401a53b7871a0f229dac0370682204e409879aa7671cf432853b191ce003a7e9c2ef1fa53d0e1218f4300694ebe0dd82328f571eac43853ad86ba0f2a9d5c3a30e421de29d2c0e300694e8e11f82d70481485e0f18e68945f078c0738034902f205c40645358a6a3a9c5178e9d2196105442193a52142354c9d38686945f3a9c9d18a2f1aa6007c90b93a9a5da4e9e84d8032945f4e8c75385351c6a3af49d2840f225e128c75a856f145e115a9d2cea70a6a38d422a8a2f908621048508f17145d4e8e29a8686a54713dc95153a18e761a9a801c4f701ea400a9cfc027029e2cf29cec299034d4e6e1658c5d05fe075a05dc3050195018e031808501754a9607892a4a61f4c3c2cd5399915a1ba29cbc299272b06942f7819ea7270a3c0e8819e945f444c2a090991d760804080862303b207840f98037145e39a2896d113040e44b2898d13120294e069c08456a72315dc22b538f886a19f29c6c66b0d0d4e0e1d19382a4a3111c00f8ef9080e040424a85469f47188c33e45358a6a3a9c7d184151d393e8e75383db0a6a103c7d1801f11423ad422384090b8249443418ebb1d7a1d2c22b8663803e211c3318899084219727d1c5351d4e354c34192511f454e2e2219124a65b128c9994fa3882a3a747d18456a4a314d47538ebd082a3a741ed840f193e328c2b385750af615bc7578df51d6a13c445084430946008c202855d0bc204a405484d89f47004c20788431082428478b803b007a08049288df5234a04040ec8431086e23246d581111f463ad2928c10107b6445c0828eb51b56228422190f9894613f400490f8a0df0c2c0eb4a858312132c0c745359d4e328464e85351aa611544218841108a428478b8fd120de4e1c527c541035a004c01d802b010a0e149964a2f81aa036c0738dab20363aba3c8c435001d14d6753853500a61e4229acea70a6a1e466fa938b08a914d651785670a6a3a9c0e78459108621048508837006200cc06a81e10f2204040b9811b024e099c6d58eb5044613ac75d85490e963af23c8c4cb0f22062475d83c10776160c2c28ebd0ebe39a475a8eaf079e1d2c3908a84945f3a9c64f8ca3145e1164421884521423f440188a4f013600ac00a8e9d2522087c10d80a8949f03540c99251078236ac06d8e68945f293c75345358a6a09745178ea7039e4e32962c3db25894e366fa84551086428401880e126fa39a292bc3930595437e00b8109007514d65178df50a6a3a9c531857b1d7928f692b802a945f14d47538a2f14c628f46a98a4fa1be4e345278eb4a71b049c935844b04a6013a86fca2f1d4e026c86f8eb5249600440159377a486115286fcea7149f15bc75e4a3d88aa210c420884521423c5c7e88013006200ec01580d521bd28be753826500a6354c00984551086210442290a11e2e3f44018803b00560354080809b031914d67538a2f1aa6159c22c88451fa2210478b88432142328464e8534945f159c7538459108642845178df5271e4e347578683149e296451e8030949f159c7538459108642845178df5271e210441786831d76094c52792911d3a00541ff865b14de4ddc1c7844b0ebd28f675e8ebb029228f497e8a6f0e9615fc75a538f84ba09949c78030a71b159c753938d145e14142c3844b1d4e37d42b384591092)) (q (ReplayFast.packedGroup 6 0x4a5e06e9374a5270b4c942528b85aa4f7293dc6b3279d49e635686e8a3b307a496a50ef80a643ba8e0c2e3252546d61119278a2ab07ec8aa419584f20652143c275050d38ae0fb8e2aa34b0b549e350c78d624d82815c1f3255922e631288b8a01707b493d500786a24a2a78ac2d5252d3a4e27c91d8994b112c80544238c3a4d42154c6250b250a8630f900683d710c432840bb884607dc30e80bb087e1cf42d88652817707ac21181f70c3a02ec1e8827b04f230b40098e930ef6138c3c6867f194a00b42d89351037e4dac32641eb884607dc30e82350d0a2ffc21183110c5202ec1e882a104f60aa413c80130ef61e543c68033194a07ac0164ca5882e332a060cf15018130f63bf845497ff10fc9d9442383ea1874211843f231e00e42d8910326a2456c3dfc391046607240d04423a31e108c05d83d104f609e461681e3006630f43ca477f9fb20f9a211c423182a004c1e8827b04f21dec3bf879523491e9e04681408eff02ec62f843f07a2329427185b122b5108e30e80bb18be108c5dc843f16fa0f4413d827304f207c4342864f0ca21b1c2d087310d4e004c3bf8bd10f4a03548da442387a209ec13b93f101b62ffc632811109d603043df879b0f4e108c3058033238207848634bff81764fc406d8c5f087e03548158bfea7e30f440098bd097ff09ec13b913917fe04147dbc0311f6e02e25ffcbff17e544e606b80db17c12ffe89c80bb04f609dc01887950f76000405c810517f62ffc5f792f588860f6c73d52b189ee03bc298524d875209028fcc38b0465458e39e8e82a27309e41e8827b0032001c418877f0f4a1dec420882301760aac3468411208a0f9422992f507f93e762ca91f89eab18743284d0b8c1a197a652c27b04f2342a62bd0a110864e4205dcc0d07a209ec13c8013194a1dfc5e88bc30f4a0354073806b007602ec62b4f51a54a0c140f7843703b93a4e13d82790026342e3bf87a51e55340605692b099f7078c74948a187b6228265fc84107ca14342294ca587a209ec13c80130ef62f4441188412692143498540bb820202ea606c0dd254e3edc6064c7584324d4a606c27b04ee458a5e8c27b04f249340184b7f9f3a19ca271c4e319c116fe03580ba89c7138c67d8c750f2a210465f8bd10b7e4c5c60645bf96fe09cc2c293090b7e329265fc4f7197e30347a88d010b0a3d5465293f1261532fe65f857b1a1532fe229840f21864c2c6524c7589c633ec78b8c75194a430c89c8bd101e613dc7a78101208a106465f513989c633ec63a8ca5092210ec78b8013240644e4606811101f234049f9c4f11e6316042964c7584f609e41e88c3d80261dea271cc3d194a0f4413d82790026001c3bd878f0f2a208c01892a701aa2f44035841709c530f663a8c3d1e6249ea9f4c57508ad4db614c93d9015201e2681c40f23fd31d69f992b527d2340c01c8033046a078c63a93710c3a440c9a88bd1072208cc0da92a719f610fc2d8936ca7e74fa4681856727e64fc468093f719f615d468553f7887e13c422a884321423eec3cf85bd19491e7e1f2879f00614fd61e88fb4a7e7103c9f48d030f0645c465253e9a7d21e0c65253f18ade342a9f4d10b2142210c22a840f225610ac7f38455081e109411a901b0f463cc401c81d90402077401e8f1d0722004465f93af0811406e850910a9fcf079c91f478387a209ec13c8013082e11543c188489f6703cc80d4f319e6207b461e4f3183c2004c798879d00653cc60f0881503e607d463a8d031f663cc467d83d107a632947dc8cbe9f6709dc13a80e70e4a0d02749c27704ea03847494f3184f609e4926910a9d270e8419c422b802a08aa748c41526893a2e2788fb29d0713dc07a85329cf303b47984e6d83de0bfc10a81d69c57187417f81da9bd74e447ea93a49b4322bc4064d49888610e21cac68714e900be1ca8e6d005e105c741402f805e3a0a45fc823105a3c5c3c992b28e073c64981402f872a39b422a884321423eec01983e7005e38ac7494113887e14b2017d3e91cf20e54736845510863eec1f38595214200cc0f0803101aa4d244208f17005e37ac1e88703117e16142c18e8b1d224a9c08986611b4235243058fe70852194a45fc46701aa14bc745850d0a2210745a84703872a39b422a88431f764d2423390a1006203540178deb0156020436587030b0a4fc2381ce8b0e864a9c3818705117e36829f8c3951cda11544218fbb2692119c850803101aa10fc296843709ee4a2c9a84e2b8b2a078471553e9872a39b47fdc4551e17210c7dd83e70b2a428401981e1108a3f448b390bc917b1874785402f872a39b40018417005e0f9c8ef88231e92035407180d71e2e21147458da127c613dc7a78e91020204c484c8d48805f0e547368003082e11541ca8e6d0006105c0178595108621148508fd1006622f40164c7f894610748974c7b803e4862017c3951cda000c20b8011002600546a48e7918f64fa4017809b18fe00c492e80d501ae3a2c6d084871ff54fa63c78fd12142211401880d501ae368483293e31d2131ee00a8e7900220e547368003082e31ec63fd0a11086114c2b893e898f706fc0098d49002a39e42ca8c7f18f600c4019925d01aa035c0f08e8b1b4213dc03580d11e9e04ac0d38393209b4f6482653ed8026445a9f4d2111d2138ae0f387bd1c55) (q (ReplayFast.packedGroup 6 0x511e35c94458382465aa21c3a90e961de2905c45b24164c7aa20c1e50e4a50fe3068634a26f44dca0d51978b12465c2e3543d8b2a5052a1dc40d011e01ac251813ca87321e444188a2a86f220445586e8a45b3eec9a4415b82b601849164fa3889a1b7c370822d1f4550d63a4867ca867121c8f3543186c6068aa17c27d034550b6140827d00f950ae2bb8e50a8531a1c534542789261a9aa12c0f101a10cee1d1871f0675508e3068ba4a8430234165507f83ca41faa0fcf49108a02eaa0ec00f00d23172024c04d085a10c4225800f03be0124063c08f018d506e0f9937ca83307cc810541798ba4422a0ac1f3175d504e14c9300a09b03cc7d9806b00fe04ac097904ca823105c2098cb49f6f111c7db508f83ca423a84bc44b0262425c069540f87b6007c7f9540d8b2a2ebaa05c4131d8950262098e3aa80f0ea42b9815ca80b010400750bb839242eaa01c06f01a54ffe27b8532a7bf0c140f981d6a79f121c9c4477d90161df29dac06b01e201e29d9c4fd27bd20e62da86a6818f0e4c063813c8fd720e43f55389a5c614b439d8796a5c714c4971852ea6eb03840ae53238c2e4eca530c4f714c14c262bc924f874a05728e2c27d0349470e00891c5034146be07080e71c0946369ef80fea29f139406e8516a0db04c48368f06a2731b7c37181270ac90dce14c80f707820dca7e7c429086e19427dbc6e10dc6007c2064cfb99f6036c0738dc299f7367c06e8e88982b07ec34285b1039e493c0d3827d1829316621f864d268e194a628cde901ce384a619c3c1005d30560299175182a086c10f916f0786074c1384c1580a60134027826b00364e22606c1fd0e7a19325fdd23f08a92fbe30e91c297c3154c2ab84d48133006c09a84a500d2029404c4bd78ad215d470b4bd18dc210325e4c1fd17fd2f0e21f91ae9773038c62c41eb884a07aa3bfc77f27c52e9627587fe97431a149a14b9589ca137c6db4b8f89d6041c05e4b898c3a085c0ed4b85a646146a5c0c61d042e4d4a5bec27d04fe0dc25bbc28104fe0342515c5710af63baa05dc41108a902e60fa8b77017602e45c48b85171e078c515827b04ee2e6430e80330f3a1e5440a87bb17722e8421f8bc317022df406d8653017e1654275936b174a4bd45ca4bc397722e845c481e3173200cc85088430f323d2407784f700b2235c9a4930b0872119c2b390ea97732e240f180e7181a2e040758059145111d62338474970b02ec05c8b99017202ec5c28ba10e7a10fc20b8c3d0b2a500a5c2c0bb017230349b88b8094572ddc05d80b917122e149e78b8f14562e845dc8b98945702ec05c8b7717122e1402d8a2a977310fc05d80b90e7a2ecc5c080d71f6e00c4083879921422e947a4884309e21874329859508ae0fa42b38fce945709d460680e324ba2e043ce881519f62e3c07882991455204e01b881306712ece27b92a48e4f01ac078829900fd1a36280918c817316c405c868d0e4d2df60f1827704ea1c4c1a0833b01b60e8c5eb4727887e1c9a5bcc1dd229e0762393c61d0846069480386528d1b02e444880b9175e2ddc3468c250d23000c9e78bf28d1b2ddc34686910e4e22c60f187f380661f1e850884326111c9e1e88be1177244e47db803117a2041c850801118ca210c22a90d9081e2284628469189ee2ddc346843f00d603cc7d980d102561a440f180330f3a428440a884319f62de422b84550ace1044458844717dd1a461398b7d220606941498c5c8d1b0f4460a8bd901c200c45e890a10022210c1538c3308aa436420788a1183d0aae0988fb2854f15c422b40b9975e2ddc5fd80b9184a000c66593b5181a1c4c5e19401232102e65fd8baf16ee2ecc05c8c0d054e2ee49da872117ad0a9e8c880eb22fe01ac21484370ca61c4c9da8c650ad2105c3f994048173051405d82ab04f61a44153868d04ee09d43148c5f03c600cc3ce8795102a1eec9ba8bc901b602e405f8341067213ac1d181170e4e21bc3e3537587a209e413d8c5f03c600cc3ca877b002246440358433001d2ece60a8c2d1766039c8bf93ff0061304685093fc97f72ebc5bb8bfb182230940018bf324ba204c67d4c1196ee2ebc5fd9375175e501c850884308ae15d42bb8c10a80f00cc018925d066e2f82a02ce9507c92ece5d98c0d185916fe07b811b0b7d500e30e8652a80310a421b8652a7ff428461993fd90864d8a9fdc57b08ad4ed613b827527694dd613b827517f64dd45ec8be1276b078c07393b497f7317c6168bfb279f078c67d939f902600ca5d7c29903492dde342939f01762e6405d939f27f62e3c5bb827b04e609e41e88417175e16541f391df1046035407080e701b61dec5c28ba11702005427b806b1f664dfc5ca8fb5823a4f648584baf81764e7c5d788bd17412ebe05d939f27f62e3c3268baf170a105c1e88c0d01ce2e047da806b01d61fca5d7c713017609dc13a80e100621e745d78815279d4fee342939f017618745ff8ba1181a4dbc5c053f9a56a00c29fbc44b024e013a7dbc27b04ee035c7db53f1889601429eec4250862194a8b7cfe122dd4f5623b8532a7a31b8c04a82caa49f1b8492753cf874a0cf29e3c2e3276d4ece2e891b4a73f187410b81d8a6eb105c92f536b882230f27ecc3e71fb249da9b0c14d273d4d7e0f4935ea0cf107c83353519f364f5296ac6bd27a1) (ReplayFast.packedGroup 6 0x7c019879d0f2a1fbc41b80ab0e32107420384a70a9a3174378823f048206fc1ce82f28a9b111c00f841d080e12549098edd2212040408d8db909d61a442a6471980661e5441b8447003e0f4410091092932040408d8edd1b722e9427586590a9a1254a2446918e963b92238c3390456017c948820108e2442c3ce88990d22183400f94a91f551a46115833900be11c4885879d0fde079c94882010d22382c9268ee68d230ce402f881e88e34a4477c8397088e007c1ed8e0908e2078c00194152836003c2ef943a88e34a4410080330f3a1fbc11f8241037e0e84a2b44618b0a121c297433988c21e1c11583d122161e743ca8563067211c4763860d25921c4c3ff84dd232236c45d284e51d861a4476045c783e603ec0ec842b0a6111c619c81450f0e442c3cc8fd10f2a079c1e88413002a33643c092db0056070c0e085990b2e20bc9a292ab08b6021c05087af0f6222047ae884d0b8e2274a3984708d23160c243949e86731e1c885879d0ac608ac23081e706723b1c306920f25921654a0a904b00050ce688587991fa21e54417879d102a1fbc0f383d10826005466c878125b600ac0e181c10b2a16642cb941528ba000c3488283268a4aac36c845b010e21f407083a120fe0d0c19c871906fe3c8243ec79d0ac61e5470580a10c1a4b3496487af0df21e2a230c87d0156113432b878703ce08ac1f0910b0f3a1e5440a882f1fde0024005801129263fa42208fa3045a188c80a902103e6409c13f82f500061c3c66e946905421c9407386a7068211848404cdd882633727f7c87d1f4608b480a827f01561134026805102de04940908fee9fd302ac243948699bb4b6c1ff84670b8241cc9794cd9882642f243ec22b00be113443e8cd9082632d46598cdc99b321f4115878722161e647a4805f2172104c65a8cb3233e002400d8a6b0b2a0fa42339035059608c4115887d082632d402f90b919661e1c885919f003600243cc8f4914d616541f48467206a0b2c2268cd894d71134535487d8f0e442c3cc8fd100be079c3c0859510fa06fc7f4802c99bb467c00d90bb04623366972902290fb017c85c844d233e006c0d18fa3045a405413e887c94d7068c116901510fb0a4c92b90228f0f08ac66d8cdf28163b148cd8ee310fa1e1c0f081e314a7000c05580f70532506c9c98079039251323c3ccdd19b21e1a43eccdd19b2017c3c381e300060a64a0d94150bea294c2f9828714d51e1e01992db0f2a1e644178fd11e924d1495583e70b12116c35c859d269e21f4a338786a3373b1432b919b274d50a68599108a7530ea40b0461585c21ba2274c61509d21ffa89fc6ed0d4d3d1627b80d29ca7035c8f1422b882e08aa29cc60d00661e743ca90a111324b344218538851f4e6c14783bf015e1bc489f4a478062428442182a68a7314e422b47dd9e8a442a29cc5390cb908ae52387dd1ca64ea45fd822b07a21154421884710823eec44c83e507ce119c31685951f6e111c00f81e903c250a47d5841d0b8217542038d0b094e0804884929126ce04940b484db0de217a4165827d034d50a671492130b7e396c5d28d8e845707a40f083d108aa210c420884521423eec4178fd100620f941f385950b3218b4400850708ba08ac5d78e1e9ca711545fd884303c242847dd803107ce1654a148e5301ce2ebc713542991222ebc6c680db1c4d1f76523805f2752529ca1487dca953170432f47dd87a211545fd8843108221140f490a11f7620bc7e8803107ca0f9c2ca85990c5a200422e85070456505470f422ba70a3a4411582dd035e071423888530fb9529e6eb925f1ca6115442190a10062038406b8e2717663632338c6712665291ea508a46a93f03e4297541781f614ba523ca47293e2fec22a81e303c23edc223801f10863eec1f38595281a31bc7d5841d0baa101c25381a103a23f84a0b540da81a0f9a52cc62703b1291e02f949f1df24a441cb8fb7088e007c5fd81e11f5610742ea840714d2129c2f285db148e069c11e827d14b2529617182caa93f11544218fbb07ce1654850803303c63feca4f54a383c2459c9c254a1a5da442aa4fd4151ce94c769b584550b2a210c98e81a0a93b1bc426c549b8b0213c445354998896049c0284de1a1761bc46f05497a0560c140768437019d3fbe85d8fef292b1bc41795493891a0a7c03e549182023be2033c4950202019aa47c04b001201e41718188a91b0a4c04042f385260bcaa45c6e30dbe157aa44c1e50e4a18e2a43c0f900f55216055948381ee0a6404054818e4a037c28b547f8f720282a3ec01508aa210c42088451f7620bc7e8934907ce0ffc35c947d0b12217642e887b0b393eae2238faaa8fb4aac11580871139184e309934e9fd7112c7f5547b8c4644c2a3cc11b21a13fbe8498feea8ef1b7426c547580d2003aa39c60d224151c66dc946f82023ecaa36c3db246d51a6a348ec0a8d716540d2546998f63b62a33c3d1105e13843ff5465837e506aa31c4872099518652e8a8328bf0e3c3af5429883a50a2a2ec02d28b706fc0d1544f88f6513aa2cc4872825515ea0d80029fd311340088fe8a8ab21148655453893e1a9a2a4c10709d61522a28c2a90d4d466600a8843108221147dd882f1fa24d241f39345233200b2a27c06d1d255136034939aa8974d744305449883a101a0afc10102bd))))) (q (q (q (ReplayFast.packedGroup 6 0xec22a94709a33349468c92d31acd53c603580eb00f1460e9349182a9df13f49524cbf8f463c5c7dd8cbe9d2b3a541f354ed839e4df2a75c14b147b055451e54e781aa435aa72d43b039e5394a7394e98b62209aa73c1cf269e31c463692a919d153969a7918f1a89538e2ba802ea9c310fc5f75227a44e33a2a6fc73d087e194aa6ec5f30c99536e342861d1791536607b8a32a9af1a148ba54d59e2e150295dc4eb02224aeaa69c73d18b153460f6821504d553261c98140a5533eec95450fba1f60f9a10ec21d2991533e0788f4ea99b1b8436e8606a99709f40cf4f418c463d02a64c2210595531e7ea925ca54703d495154c5868a0f22a61c1ef297951d6736941b038e0f6ca0d81cd05964774a3a504fa85e006c8274e7d9dfa39f2a60c02d037e209aa52c27d29494f7e10b93dea09700cc85088430f2a3c5c8259099029e114a816c219205947ae1a48078a10707b486481d72836067c21a86270726420c063800f052604ac8f5534fa69e073ca5fd2970f014d3e0e7934ea97b4a9421b9352a977085c884430f861e43028dfc44b009d424e00e90929f6b3ed47dd91bea9731154a5bc843108221148508f171fa200c484c814723c152d620b84131d910c3e111901510ea07bc385830ea96709fc0ef54b181ce036c6da50b181d642c2935c71f287d492e2098cb28787014c9fb821f0b06049ca45924b003a112c1e1437383da073c13383729f1b0b7c7c643c3815245bc1e1926aa95f014ca56c21727ed099e02990ef0782085c1334bd5823e22525e9cbd317aa0b2aa55c71d287d0dce94d8372a22b07e4134471983de43021b9d4ab0e3252b47738d63002600cc3ce87950ac63c5c1b987bd0c6e182c88a803ca95b52ac3c387bd8b2a07b43de54ab83d250ec0018719882e1c62a54c4db00121774204545d82521572929c71d0c1a0f442b584df2242494c44483e328b9529e350873ea92b169415444658e6a1cec3cb86a708ee12848758465290f0024203546986a20772154c5cf0551518e0e3821304cd51763068630a8af03e4230544d8c1a1c743184a3d802628f2a24c6df0ce94bce10085c11a151c6638c92f30e3207a4a04543b839e506aa05c0a909b21bc48ee5409839e515aa03c841108a4ffe78b8fd1256533a63c787a325651c6638c87810b2a073c7da8ce8a76b1614a0b4ce9846a33a29d3c71d15014e6e13e827f06d542c603590b099db07e49be4ce9a53633b45fd8ce899db2fec001871f19d94d7e0f681dc8e33073c38c934f83d2515c979c1e1039e068492bc59518791c6605581cf17f6495c38c52d380d63fa2954c3e7252f165441352578c1a4a6c6b1504b8066428c8f0482b89ee4dfc4154ced80661e743ca85631e2e412c31a4ce999d233b47738fef00653ed60fc939c905703e427b88c900d63ed238ccd650e3220ac2b1863506e71c4c38f83728e330f9438c8467053241cc0018d1724831c7c06d8ff6a477119c8394271878209c2821c11f01da0c148214fef80261e543cc8f171fa200ec01e8fef0055436e86d81928b8f08042e3519ba3ba228286dc08d031d0dce00181f906e5351ea0d8d46a17318b41f350ab8d1a034a84dd2a908a909c60fc8270a10b039c9af50818b6a1b2c0d3507da5a6080413481bf270d412e30591150a813fbe04283850412436a7d0c4450ba24faa3cfd0a11f761e7a790c0ad091a136a6f0c4851f41337600f840698bb038c5294a6b81ae041ca034a538e3a42120adce53020e056a43ec6d70db21972428c4f701ea14c2412c29927691b4e376829f091a1b4a40fc0f327fd1f860ef90ab20f91e1e30692408e330f9c2ca81a28d23225c835454d8ada48ea238c42b2055117627e906c867303f4297428f81b6035c6f3422b888e007c7d5841d0baa101c253828e82430ce400f822b0242392c22e81e103d2153222ec22b02420ce47258c2b184e0f44019879518f6484c7268e490c1a2e948908d8728c6391a19cc339045604846158c271c9611740f081e914a5117601987991e923f4411581211c9638ec3ca833928121e0496d801519b216642cb802b05ba1f844178c2518520f4430692cd268a4aaca33845d0b8a125472381c51fc61f5472484e90f150ce611581211856309c725833903c207a40018baf28364e4c2fa81c92812017c9cd88e100d2006c00743398456048419c8e4d1c96374401987991e923f441e88e3b0f2a4b344178c25185250243c0934525564b6c85e801509c216642e2931f0056214404f87db03890ce684d8471045a0ce2238c0330f323f4411581211856309c008801b003a50243c0802d0b2a06fc5354339889a0bce02f804c82430ce400f82f322161e7444c81210c1a3eac2e088250672111c00f841d080e129c7d585d524260bcc885879d0ac6048430692c90e26079c90785950f2a11c47db83db04560f4488491790202049408d84610d223fcc5d290b11daa018494b412185e6442c3ce87ef03ce11c419c8fb7088e007c1158c7b1f5610742ea84070156129c090820104820e7411f81bf19c6525462e412199c6079c223801f221245e408d8dbb0242049408080ab1f6e0fdc7f090b1052601840409297090e51a2348c657178a378416542f38672007c11582f303c2078c2a6c003175e4df42ef8faa85e708ac19c847118f63b8c66d8fb7088e) (ReplayFast.packedGroup 6 0x310a318c1fd039e16c45d08367034d16ae2d68bc286070a7c18190830c6216aa3dec41708aa1ef44214631aa56315c9d08e990556368c06b915d006116ae8418303053e315ca0485ab1d960a9c52388431b66428401880e127be39c22d5c60d21861244878843b081e165422a8bfb108607a4850888b006218c406b8713103e36545e08bbf0b5550269d08e9b054e291c4218da3214200c401980e103c2541c7305301856e0b0c1e451e381ae478a841d52b0606007c908801f1f564c042e088471132342c1009082a743105c9a75083a212007c7db83db039e3fcc841530188aa4fec1539241882e3ae2181c29f0606502407080310f3a158c9358ec8a3c71eec5d2800523c50c260358309284947fe12391089e4344843ca4cdd83d218da41dd4671df10c0e90983030e1b10648ff43038c1a18a418184410e1a4e8401887950f3651d479d8db71daa139452995308e1b1c34018803301c20784a8380028e1b0c0c3cd8f3b0c1a1e54980879d0ac6161c00f8fab0baa3edc223841d19ba129c41d86f10942173c03583db1e421a9c28084390e1a5094001926b248151d63dd948728ea44846da54758f76521c5d2530199aa322c66683d12241490676d934d1dc10c0e18180e128110c0e920803128ea1e742b18795090e007c2238fb70c1a3eac20e85d50b9e337425384a1299612e4a98926b000603f4980827d05220a7439a82cb0d4e1e5c299821f060610ac884839b0e21532e00f8fab0b9e10743ce85631f6e1834a99800324d6532aa99c48701fa2b5c518852f08ca099412e939aa4d707a493554759f6e121ca995241803e3edc1ed924101c2000c7f99474a90f0f4400291e31b49490624380312a6a111c20e8cdd0942007c7d585cf0ace121c7db860d290e33546db94cb2482000c07e87350a5d49060f49240a90f1e542b99486aa6b3edca99ca6104fe4132a98d4871dc1532e7708795290f3aac6de83d11749315e62b925ca8cf095488452738d9e1a9a8f4cee10ada3b6a8aed0a110864fec7504cf3894247a214ac2950b6a069a41dd0b30596087c028429fa01650ec14f95332a62105493a91471075302e939802e907737d4a438cf2853f54cca98841524ea0a7c9f381e1231e0a64a608df51076519a14fd5332a62105493a93e703c2085c8a381cf2996209c6058df522ba0a7aa99d43b2a62105493a9533269e07a46ee515d892a16548ae92aaaa674f9ca98d2751bde104c9a791471c114ba62d692e8aa5f10445fd552d88224d3aa95c5b72a15548e2259522a4eb402c93a552980d603faa85c48b28d7107c1f95275aa1651ac8a39275082a11545fd884503c23f44a605275882a497c93a8eaf1cca07a45fd5275a4ea39a407090d4a4eb105400a845517f6211486a81e91fa2035c0158d931097121c425429f83da073c8649275033e189c312829f0d4e11fc8dd550ba28e402ca358ea7281203840f480310f3a158ca855527885e14caa60d0bd271306fc9be45ab853203f4861849121e210ec04085ab09964e22a35d43b255251aa3decfbb0f7a0f9a954c41308aa4e1442181bf255151ae8a38413002a4d3ca35803123be1e642ca8fd129813ed60e78fb51085549620980150056026ca2c552389e215fc8068e7eaa43073ca654e7f89e210fc243944f1d161cdc73f551f882600cc850926ca3d301c48f4551d8ac212b42b2551b82620142938c4310afe127c9384e9380e23a4a3c5c78b10ee167aa8cc5b7083e18228a0c4891e5e4502a8bc0d721a95456028824d0095544e30e918497130bd45c44e7b889639eaa88c2f501a5543e09893b2970307f45c0550d80d6509206cc4e501b2294aa85d26b1d5553f638f94fca6a7085c0f7935284cf07b41334871a06221c2a84c3d91fe5541e10b94bc971307c45c44a4781ae291aa82cf3b26993ff610b8ffcaa0716145b748518e7a10fc4284c59a1423eec01883e707ca035462c53a181ae038c6da4d3f887e34fa428ce83097a2142446d4c71119214639e88508e6b1cd49d04a2b8aee28aaa80c5791da953fe0f781d89ed71a747b554f3a56a00ca691d4f31a4603846a0504988fe01b403d4d9d887e4122230c0f70e7a1182147c28f1b3a03846be54fd874a0cfa415c0f9105553ee91c80d0a0df08548375487a90e03840738e10a90f379c0718e86a8d7000c0708e08a8cf51ac1f34c598b2a119c62c52f780e203428c1c64f230e107425094872305417e9858613908621044228fbb1fa246641f383e528ce1ae423486128e7713dc07d830525ee034439a873b00e2417c0ee54f9a1c22de268cc2dd0026150401d81ad1a3153de20e93c0a9eb07c43284f3189e203e479854f381c6039c68e54e581ce4dcca3854bfa5b614347eb54718e423d7a9e0c58327814a5e0838d16a52b10dc299458d8b9e2f0a0d5c1ab0b1a499245fc1cf117e52fa87dc03320964cc268cc085070a3dba45fd18f117d33de390851a917f539467980e1117d33ce0e7929723bd22fea72934f01aa0cdc06d80e71a3251c418881e1269e4a5467b8cf3039e22fc87d5295802607840e788270b2a0f9c4118f170076150408082011f6609a40ec81d70c4e4a52a38c3110d064d3ca3883cf1c2237047768eef039e01ac8bf882723923ba43ac85ed0e962d72a38d34f0026073c413859507ce208c7a48f17108a)) (q (ReplayFast.packedGroup 6 0x411265bc08526ba4cd2630c14d250d30e6169828a98271b642c494388b2718642c94c0f89864b0a603c3d9087649f222ccf2b248a1162600c04d072e012a5fec0db03c600da51ed3bf296e28f42294bf18af24ea25dfc03f191520ce4198e9097770e3c1c48710911700fc23a8373177e2df45dd87a3214200cc01881e901aa222c6254bc188ce0fca5dfc03f08ea0dcc6d94bbb976208042a04bb184fe2eb60f681d69757007c2238408974f03e40559192974709fc140811b01d6032a5cbc27d05023e7a0adc4fd04fe0a040ad4b8783f6073c2d881a694f7107453d4b838e7a505a53dc5d10c0d294620b8455248a444a3d4c0ef178119c630b843f24f911d66308475193e19c420b94e714a119c661c81210f522eac3ca867129a9294623a8c9f082e22fc01f90ef111709fc13e83c103f20daa3d4c03303c22a2a338c201040e19c223ac03f015629ea0adc11f01a500fe0ad823518c200fc0908475193e0f647f98c6108ea00fc0ad82350242327c008801f197a10545da447582b6079c91f8455007e503c207815b046a017c0f3803f04fe1ea48658bf1054e32e444590c30b6e2efc65b83f301ae15dc27284748f53296c22a463584fe41aa01fcc6102b618d45c38bab03ce00fc42190a1006a4afc06a8b77170500fe01f8635170e0a9c5d38c7f21962e5a01fc15b18c218d45d581e7170e00fc1008bad296610ac21b87a90f3a42842b18843287e4e4422a84570e262e8c2b3852b0906105c5c847a982b608d45458c610c6a2eac0f38b870f5200d231ac03f040231840ad827f040e19c40f390152966303c305842b086e00cc3ce90a10ac6210c31a84552722115c3898cfd0ace14ac2418417194d19c613f90151a0900fe630815b046a2a2c0f08671180e00fc5d547a981c207cc5dd467182b608d454581e100b6318415f82bd0f522fec91f845727ce2fc433882330d0e2942338c7a90ce22ff42b48c7f180119c6207856704fe40543d48c130ade3004251867127151ea63d4845702b608d454581e11086211c85087ef006a41fc11f946517751ea60ad82351516078401f857b176100fe3d48033007e1e7485087ef108609040a884568f531e8c3d48f1721421fbc42080350482055c22b4fdb889a408a7bbcf030c0d318613f8422977709fc07180d718c229845dd4f4583c22f2a629c1f7179709fc95b4bc3882e43ea568ca4b0c8a2972552c3a112cd2a2e15f82bd04fe075c0ee86230465052e0a5814f028e2b420a5caa502962a2a1d6c4210a31056e1d6815b1786314c5e58bab274236ce8058b9097972f2c08280d7277d2f3620888be97972f345e54c3581e22dda5e6c41529712f2e61a8bcd177e4e845de84192186315c5e54c3596ee035467f879521423c5c4218013277e445c0808cf5272230d267fc0d5006133d613f82811e89314e61783ac94ab03f452a4b77857a0b0413f8281019648e45bb4c3584fe0a045e5903319e130be13f81f1256d2f6e100901497a709f47ed4bc3875a056c31e8be916fb09f42db81cf034518f620b88be82b70eb40ad8b7d17d2105c9a7863c96fb09f414095090022007c5f8841509162df4a16463da28e301a0adc3ad02b618f41ec8281246e2f0c207841519722f4c8618cb697a749743cd8f3b22e232f41818cc104462f4c62e8cc497a709fc26e84e520da2efa5e1c3d91fe600445dac27d0502122c03e8b7d80fe026c06a918094f7122ca164a5b882e10546414a558e7a2df231ec15b075a09fc31e8a6114aa2ef406b80312142210c52d8c832426326252dc41508a615ec6564a5584fe18f45308a550a0a4e848a38cbd179a104406b90cd24d929569d09213228e33fa31ec63d1932324c2bb925d2142210c9098c83082a114a31ec63d082e497c13f8cf119ea543c5e580d700621e544178a5b2426295252dc617236a17047489323196d18f631e93a1192518f613f93a119324974a8780e30f362ef479d84e514a632b20adc3ad0c7a056a52accfd24ea32da0adc15b057a0b0429b813d0ae2291c5e582bf057a0acc1608a5517a6088c8848bbf082a114c09f884301aa433252ac303228e2f320adc28114ae51b42b8827d177e497c0718031082e1e543cd8c830f761f3c245815a8d03088c22686170d0219da31eca550c7a497c140840f082a105ca36827d0502320c245917100fe32f406a80f10062314ca82879a94ab09fc530463d875a18f42b884531086428401880e127be318231ec415281e32da1d6ca5507b63fcc5ed8a550c7a30d41d685670022007c5c591170f463c5c85088412616306c229840f218649746174a55984210546108bdb04fe29546178a612a2e2ed252ad25f17b518f65ed863d185e29546108a57882a497a52acbdb0c7a30bc52a801f00ba497c6218c2f0d461a6c20784172716306c2e8917118721cfc34393a694ab0f6c7f9488b89fa425a31ec57f075b0af415983cd17b6017c52d8c1711162f0c617857701c628c41d68a7906d22954351869b04fe1cfc31e81dc94ab2f6c5e18c2f0aee017c0718a3114b6305c44583ad14f20da48e243ad84fa2954167827f14ae30bc35182bd1b660eb438e8767187229d453d867f0eb536ce35b8f768feb1fd41444bc394b6305c07e81f32735296e5ed805f1786222e4458a5a97872f6c1d28c42978313dc5bb488b8af6) (q (ReplayFast.packedGroup 6 0xd6c1718e8d871a0f1a425cd390032376c20a8e8c88c300542308ddb0ae2291c52b925b1b22212c72b4461882a118471c906524ee3fba832c0ab091641cc6c8884321424a9c7f7d0d31cad118600a8415024218a4230925b08a6210c42088451f7620bc7e8919907ce0f941ff90bd0b8b1ae42e285c305ba4992230c5691cae2244a2b84611fde4f9a154c2a908f12f562c184fd17a9413682c8c06a01312147454fef805e078472f87311f5718745bc4f5788520f649129066997f10ac65f4e8fa54e037499c472f835a08dc0e2472b836a43ea1dac72b0d121cba1d8c27d05ca0b2a151c3b505460ec23f0c30d0fc139ce7398f5716ea2d22746d3e3248a445a743d117248a0a9a742c01f2522526402f4e7588763fba739c74922b9318616c8c609cd3051493a41c98392424a733c1ed28c51b4e2da86d29c4f0f4c5d24bd78aee2f5a2dcc06b0b7130e635e8c38852b074414a4cf389fe33ca6f3c1292935379600f8faa98eb188c63a4d9b889644e25d0c1fb17412fd601f8bf499b711d466d4d458daa4c6a6a1c44326c931ce07b936c8b3316648384c71887e47d2637c01f224931b6446926c98d710dc90d42ab8556000a634c6cb0345319e08d80531df11a0620c80ab09164f0233dc1d90cf6075a155c2ab2a5639a22d0c0ab091641ca155c4170d0222fc6338de718d239d4446926d1d0e1684850800700620aac1474c6998ce31ac42190a1006231a41474c6b98ce379c20b8681117e4f8c909800698d3105c6338de724be3a1c34088bf18e631bc06a9065000e4f8c4218fbb2692119c8264c678d02105c45f805318ce52b40034c678d02105c45f805318e231b46338e8709be49dc30990f71ce9319e3408417117e31cc63790f498cb004c923930a8f9314f400346819c4e000c0908d45082e4c8a2d5c2012221168600184151bce15c48698e692616048414f91988b1f20dc928450987a64b320cac13306164eca064d17f1b2502de2d085aa800f1a047468003000e103c20b91711ccd001e0038d430d023a3406493a7016e3a1492e92a71bca366c8c8806b0866501488140b781924e9c01981e1000e350c3408e8d18d6319c05b843f0c3a440c2118653008a1c1439b921529f102de28488431f761a04746859507ce16bc73340b394ae547a003c6811d1a3a3c0f880390192015c0a28e8f0d023a340098c6518d24ea48048843108221148508f171fa200c42a0803b005a00ac1c281ad010a0b743d687d30f92045405992a7016e3a1400383d107a6399c7dc8e72800f06b400387ff0b1e0652804ce8f0d023a349d485089d1f00e402c80c89c4b115492191e08d03000c34081e71c4a4e848a046818192000c01990a110861e5478b879d0ac6432c73986812742399c20d8e8f1bca015c18192c89d1f03246358c6700a6350c009803d04024024747943f241e4adc2ca939aa0131a0c804910f197f188483346818066032402c86290242399c85088430006432c739801f1c4a1e7444c8563083620845d58e8f0b82183495f84570cba1d9401740c9800603243408d43197e3a348948e6708763a148c18e252216428442194e308ad460e8949141a016399a894c6811a8632fc7468003082e4e84a508e24997f004c001842918ca31a421f843d1d0a399c20b925f266200c495380d51b363d3c0808cbf00751a063409129233a3a3a894c6811d1e3a34894929b1c4944a6001910b2142210c8658c7b1ce51a0600186811d1a4434733843b1d0a315c6f2912921de3892894c1e725e544369d081208d03000c214843f087a3a14733841724be37948c88d9b274e4a9a064c0c91c4a4cd49d28c6718d607848a08e6700061a149d491831d1e456c93f859507ce208c4168f17105e1e4c8868e73002a3a4401685c1037e1a0413591291a85443630b8685221a11142e88221207219ca8c1cc6718d607848a08e670d0a4ea4a04850910863eec1f283e708ce1654a6b864d182a073c14f9081230639caa04c1e1117e4ea60018c6b18ce105c8a08e66a74b4cd40648e2500064e9420b916d1ccd4e9e85088430a114e965fd8002a66b03247468e25266a4884733539ba1e23a1299ad3a10005032600182352442399c20b80c90242350c991c013270e4a0411b8bfa819348847338003082e032473985b129462fea064d2211cce000c20b8c6518d203246a18455280e2fea064c3db1df2111c30e84390192108a979c0030066428442190cb1ce61e5478b879d1132444c6a1801f25224bcc7d552c9a6f23a3a92dc41524b54b0e1d4802ea57f183496452b78e3a00ba91fc2f5084542e62439082880f00840378407012a1d12309c41307a2210c8508fbb1002184c85c803298eb07bc63a523983e6077272fc1e903c6397a91bc39106dd47161a481dca36b50c40d051818cd60e643ad419187160e5c0c8515d9eae45745bac76b16e945763b18b4696eb1dc45ba50fb872e4f42868c24b05d646ca866ca4f0059425e025804f037202a4a47916ea10713dc079852ca0db40c492e43098a020c2226ac4ab09a940ce3a49332a047048402c4d4989fa0f6c6a44db387a213946d94fef89223cc26d9c7ff0f2a4a9a682c7951e2e444c7f7411f823e434265ec369079d317609885608def079c9d2879d0f36158c79d912708423172315c58b0c561bdc4014cb9820a) (ReplayFast.packedGroup 6 0x338c5e9942f191616542d88cdb0242483c5cd88891e2e444a936cbdb24d949d65ed8c2724db11d43148686915f207445786ea97c70e8c1d48be2a4c723d492dc76b11e1491631a8a8a97b71a0c5ed4fb18ade115c7d8854699e309fc14084dd09ca4cdc5e24bdb8c6a33c45cd803300261e5478b827f17b533c692d8461248a00cc3f98bfb2142306c2078843225e115c25185750ade3ee46784bdb97b600f292dc27f202a080401987f30f3a1e543f78f17047e06fc2a08bd3172149169f38c208c43155c1cd80950eba1a84255445f883644bc215862107de0fc422f90f29c4b105c0098455250238949c38841035a0b7478b92450e5d494620a9247802611549408e25270a21040d682dd1e2e0714922c03b0faa490e1c280851ee148ee20b8e24a44b15d42bc8deea4372cdc05a8af8a15f10ac31390669b4336843744fbf9baa42bc6e943e99f7e0fa290bc7112079485627e950ca41b16c434351f59b022ffa8f0c8ab230546661c582510799462e1c582530799460e16f86e8a2c30dfc17c515d83ce3bca8a2c56b02294506209934e8d2722cc456887b109a167c349846ca273048471a42578532095a6dfce0f01ae36fa894c427086a194a892c18507990bee1c082faa22f249c0075111885a4e3a87ec2df0e5d43ee11b8680a1ef000c20a8e60a15f15b42b48dd0a13b06141e55095884a549a12bc25701560f2a848c0e7000141e61928f0aa0db10942148560a00f42540034f83805e001c2b780028f23084c3c881de9ebf22fc6ab4f0b8ede00ba711c0e101b635ca70fcc4f01ce325a6e5c427086614b2340c1ad1f19095e12b825b04a61a040eb4d8188564a52694d0af0005306677e860884af02ac12b4c17982e42741554c178e421c7c757425784ae4c441c58681182e534212bd31107161a0412b81d6982f09640eb4c0b87161b840dd94a4958304e4a7d80ca8fcb10d40ef4049803a0122340c38901564c42289c1e90e4a2b02254c1e7242d114640587e48003114470e851308a2387434080070396372c055848b20e6360406e92a70f2a00042548d2888a31a0400384511c46000c2b484170396372c98580ab108642847dd92a707ca48ec6c04a4f89da293c01844518396372c0018f0b082e387c6058d2908a20482605c003082e1a04003802f0ade2fec9c38f831d291a063408e1d0396372c60c8c171e16301c70f46818006072c6e5917f1b0239d471192a72142210c3408c0a949f1e647e887951e2e293a0e5c1cb1c3e401c20f8f5f2186388a0e5cf5f1c46072c7dc8e1c8397072c0014f5f98ae000a714d06d10d1072e20b81ca9817387c20a8c0a90c71c747af4513a1a6388a254c003005e15bc60c8c1709be4cbc155871d08ae210c8508863254e144c6c08467241a4642228cc19182e224421f8d810952001c275802f0ade11447eb84531c5207844218fbb07ce16548ad4451803e111c2b7874b08aa11448c58662895310fc07c844707b613c47f191e5087212a48c350079e163872737c4a3114222540948e6e947b3c6488b41cb9e16387c001925f1c46072c6948a3d0202041480341cb80060f6c090844721ae035c0e550718bc2136a803cfb31b013c2e78580bb00053c2e2098f0a9f07078487e4e7f96fe40e273cc61d03ea108c32786510b7616a4a7c8705207a1a9c27f84388397072c6c04e6f8816502a72fc0a92939397678b8fd11a3200b272bc21920f1393e38290070e81391618e90a49c731c1c3ac4ddb81fa534a6c8c46701aa4fd269cc0e71cdd33a60da823294b343240f68a590856189487992050d4e1b440d24c6f8afe13c425188a1112a4ccc0108f82988f10ac9314c459ee60e6c09d81412122023c0684c438a4a0d841e74b798c3a076a387c70f16f1310604685530279301e25184430156160ca27841d242253dc9c584d9091a173c37886a723ba13eca2e4461988a3104a958e391c9e105c6218e57180e00c46238c6f08c23912637cc431cae301c727952b21b238e2623cd3924be4cc2230c46124263972621cc43087e311a621ce4f2a5638e420b8c4318de3912623ce4f2a5638e420b8c451882048469c8bc319d2078472f8fbb281a00ba621ce4f08c239742438f311bb654ac71c8c431a7247c46c88fb3210604042b39045248a4a7a621d52b1c72118472e8c43188e04842258e7e98df118472e84871cf231bc69c4e7988c239742438f311bb652e4727463b8e6218ec39b916098e7121c7984c0788c239740718ddb01ba45fc6c8484ba28a4b02277c623180d118662190711bb613bc72b884b01ba36440358c4708c23914073802f1cf231ca425d0cf109541c68388d3909de395c849c10f01c64efa838c4611c8a007c2778e5707b6212c42190a1254e3e5c6c8484b89de395c9b18e4e8b1b0d4432944ef9096118472284ef1bb6310c6239071088e0f6c20e8487174e02ac2c284d309b6379436284a10b1941c62778ddb20cb01647f7c0f91fdd212e2308e451f7238e42778ddb01f2048402c8fee880f3ecc53080f3080e5322309c0d70c2513be4258d911c9e15c42308e451f663ee471c810109ee393c1ed8c651a7213bc090484b948e393a309c0010f2a4c5a230ce4f2a5638e420884611a72212c0a28c4518824cc4018805901aa3fbc72b84df0c2649da7f7c0ab174e515c2c287470316)))) (q (q (ReplayFast.packedGroup 6 0x24a421c8555089608cc54c8add13322ab424c8b6295332b9454c8b0293332b747c349299252284c50a8999064a3e1a59cc667251217641ed8443162710e4577c6470d0d2b7618e831f15b92a8e5898aa295c33e440504ab395c22bb45598aef066a3e1a595c8a311062c7e7ba90c68ccb09941c78fc1260e46043ad816f1e0e1992589c76f066a00ba332c66503bd2ae69e587f095632ae45588f0a95d70c747c34ae99f523c52565d07915d12a665898b2b15962a640d687fa953f2bac58f8a9f167243d604290118d6202843d88f7505152bae5758f078e163dcc44b91810eb640440048f0700b119ce1718357078d06ee33981bb0cf1418e81f90629f6b15d495a4f438c2e19fc3394dc989b6134c376945299ef15e467b4dc58332076267ac3a101c23d0a637c6e328ed1a6e9628c6e851f08d434d80d51b72105c87a8d0f051e371467a8843261615ec6e44cf5917e3eec1f2846719ea311ca7f4dc59b7243d468784171f6a36e420b93e30afe371287ac417117e2f3c87a4ca7836a329a6b7c73d1add13d627a87010a6535be5ff8d6f23e94cd62d89226a66715d4a794c11982200ca991c3071f594c6e2b794f2a6232dac5b6877116814bce2b792b5a56a442a613c467184d4bc6100901f83e6407a971c61d03ee2ffa964c6e30dc210128dec1f70c3a3cdc96494de9e33442c78c8f2a8f2f10ec27984f521e60fb424787969cdf16142788e6e8f2f10dc8de8796a5bf10fc39e918925c6173c2c952cd8e7a47d2964c4f3085e02da95bc38907164052949c2e305d6068a943c435071249b61c581dea4a3452c3285245869e0772917d14b03fe44a2913c1ff175d480e0d081bf2145479602f88dea3a319144e2516d8b62192a8a5c7330e7240f289ec4df0e3a4742861c2251eb1377e0d9865b1f5d04561c08fc9022a1f2e3e588109b2f06b411d81c4915f1b544578f7111561baa457c1c1115e0eca447c1e7241e223c818910a9aff03cc27b8fb30b7205026bed355119135ee20b92de9af353e43284d778df60bea6bac35d07910306088930309d60302604c5b728d530162db941480e301c485546278cda079c0f182ab282a16540f3866d180a302411a8e090b6e37d40908d25082e489a183c627060e48e2336c5b10cd911fe03680fd053211fc03f466d83c2078c33694150c3a08d40ec8423072235d43268003034206d40df93850cfe17946ef8de5046535d60d284231ae31c147c0466d8cda1874a6f90f11bb935be21b91e51b2d19b621f861d1796194ca6f864f0e621cdc5f2903d03b253e427b8f370cda37a427b843f0006105c22a884310821e7c78b8525222634740238f4e8c571acc3154d0f9a1e07848618d6f03ce078c6be8d710b622eba6b9cc010279175e01185d70811343e6878d7527ce35da687d14b1afa430c6b7910b2142210c3ca8f171aee2fec20b8d730b6e43c46bd8d791afe44f48898d0ea29735dc5fd840f082e45c46b94d7ba19635d463f8d7b1f724d8c6bc513da7de4d8c6bd50c39aee50ec6b8913d1afa4e840f48d7300661e749768563081e10548618d751af23e84392943f1afd44f66bb916d1ae6105c8a388be905303742728828a2771c948af512da53638627bcc7330d4d120630e914b087a16bc1f8913d0c9e194c24085e30e6651427a2c149250d364616d86af029a3de49494d0d8d5e116c43c4cf5842e0482678c3972275329e1cb942086571adc1954c9f89f6156a64cc3671f01025e1ac93c68123025c0484c9386b60f1a5f4c6b91872167c43d87f6977b0d549174bb59c723e6c3284b7d80f601f414c80fe8d3728f4140836d17d209fc07180d7192629845de436d84fa2e9c139827f04fa2df41e0836d176a1a8c34d873e96fb28f41408c9319162ed464f8c4b0e4a07a40738b7d006a32643cd815b1e762ef48a785751959309e2ca83e89717104c45f428185022e2c1394c2188264d125dacc2f04e50a061398c210502000c0f78c210502000ca768272850330841398bb517ea4d3c0f48033081e104c3ca8cb31e2e309c6718ca717364264901810105022f12613d37918fe2e6c9f68cd4984309cc1b9803e976b28f4139837319152e2e6178cda96fb137c2b4915e947b2df41394281802609fc1408cf501a6333427e925d147a33525bdc0d7020a289a52dccf109be3352445c217176109ce61384750c5209cc5c581211836222c6108415002a2ed2139c88b184e30845bd827324a1222e613940f1716222c20b952b1835222e6138013007e2ed460d827d050202ac5cb8d9100f922264458a5b11120784922868694b73d14444488b91120784a9048899112296c445914719b533f613e828125e133062258581024e40925edc447003e4c542f1840c94b722245ed888b198209f45be81cf194e296c9488249034e176c2f68baa94b70dcc6458a5b17f533060298ca786062fd2445c88b17b622245cd8c2f194e336c0f7860d1fe2000c38f8cea994f09fc0eb82011197232c019488b911622221b6c1ef06d92f6e5ed8ce308ea00fc44483730066329c85088432196330422b8d0d0aea3ee467e50a3a14600ca444d2b724da309c5ed8ce3111206fc8968b9aa147428c66c52b7a4da222413f85ef2a1649d46455295882e4e1a93fc589110621ac2cf5275884604825e9c3a30481222693a8bdb24da) (q (ReplayFast.packedGroup 6 0x53e1908a6f04b22c3c18e831102ae015455382ef0dda4edc1e48af30712051c0a78b3315aa2d4c1918b5d0546149417e43218622055c1e5431d8622055c02a8aa705de0f2c9db83c9046a2bcc1c58085162e073c58382dd035a02843da81c485fb0c4407f42a381e63cd48c6415780aa2a9c17786ed0dba0514537817b02de061c0ab82a306220bf4599827f07121c141e387410e86187434281f1087e462432742fd86222bcc0428ad504ee0c741908381016a2c9c587819704b22c1c8d982dd162e02840d687af1012490c34782fc8547055c3768055154e29bc0b78af3010a061c5a9817b15aa0514151802f075e2c9c1d98b33070202d41da80a105ba2c1c0cb90d103ad0ed63d787b10f8a1f048a280e887671c147278fb31f010ebe02a8aa7028a29bc0b78af3010a0b4c05087b11eea0a12151c08506b60d2c5938b3305a602843d787b110123dd454e415780aa2a9c537816f15e602140c38b5302f62b540a282ef16ba143c1238b270546055c1a28b33073f0e04197c0b50e11055e1778a6f02f62b545ae82a300aa2a9c0a2816f15e602140c38b530a1e515c6318c5f16b217e41328b0705ba055c44f42a386220cdc1928b0f166609641c483c6848f0b4c35b83351ef5055e1e391b306ea2c5c0d68f7080ab055c02a8257164d015602a8159160e0b442668b5305de131c1e484bb16960c445a686bd05121fe442992d5263e2b54285836116b901560ac8b0705a213345a9838b071a0e2458b8af3166606b426384bb00aa2d2c5a693d30db6512a0acc5f916b1055e0c08a6e8187021c99f4055810a022c55384bb1699010e5ad8b3f065e2c9c37388b30fb6010c02a8b0f01860b6c039819715aa2c1c18b8a9481870154587832f164e2d6c59f8b530eea030c1b2802e818701545878b5b065e2c9c37388ad10de2cfc5a9877516ba1aac017834d06c62ccc56a850f0e5101560218b5b065e2c9c37388b71efe22b443788ab10122cfc5a9877505b601540618b5d005e055c56a834f16660ddc7b0415782ae143c15181e70769030e02a82e704fa01cc56a81571e8a0ebc1518af306f20ddc11e8b1716662c1c5378ca706a205a45f24055865a01cc56a404396b61b9c45b8f7f167e2d4c3ba82db0e562c1c54b8043161e08f40618f0515e5010e54b872b160e2d4c59f8aa702b22d6c1978b270dce22dc7bf877505b6010c1d9846106f22c5c1238a6e80870b6c11a839f15362c5c53781d5166609dc18b8ad5115e0214579804302c6015254bc72b160e2d4c59f8aa702b22d6c37388b71efe1dd416d83af05460de41bb823d152e2c5a395cb53167e2a9c0ac8b5b065e2c9c37388b71efe22d43db827d0eea0b6c1728197161e2a7c1d78c6106f22bcc58b872b09b12a7e16d80c3250a2bca373cb3f16a61dd416d86ea865f2d6c59f8b530eea1b9c58f88ac81870cbc5ae8315065a2ccc56a80c307262ef254ec2890d120bea54dc2df046a08dc11d8b0f14de2cfc1ab819d16aa1ab433983cb06ea0e241c6818116662bcc5538277010a351254cc5251f290f16171835707892a5e59981d5161d2a566cb8b3303aa2c5a549cb5904ca29ba544c187260d1c2654493c4811302243238709230210dc3f64a91957224a2547c6db0562217c24e4a8990222a1e3e180e893330b8493c4115816a0452332d20100a1191e33286468fdb0d1c0ef4647871e1d6c383945f04ca19cc044835d0fda1a1c3238439089601623d9c7b3014124a616993c88fdb09941c782af1531126605a84988ab309942ac808900b615543358fda8ab31564332c089068e26622acc38f04ca0abc044835d0ce61d6c54c85588c8722b478a45598e0e1c24132945f0ab22c4a2aac1f70d0d116636c81b324850abe0c08f24811309941c7867303c20e7498383c71fa63e647e08145030e06040b782cd1e0e199437986ff125202241578ab308b22c7487a8a9c88b3116456290f51511116622c8aa3152d1166042901116461aac57086e8855f1b645908aa1160a2cdc5768acf167609d40d786b70a1e0cd49e480010fe21e2492188c304821cb480d87ec811324a43328265071e19cc7cc8fc1260e06040b78f07078e0b340c38fd301120abc4cc945e855f1c2437f86f3028a14dc3a886d9019e1a1c31486430c8e14c41578abf156e2b6c5668a8f035e162435d87fb10fe1672157c459055e2be490d8aab0933021408a4459864a0c7459742af805e000c5438575016a2bf45738aff0d76391496e872c811324a4132838f1f3219cc1e382b70cca1a7c384870716721bfc3798fc1260e06040b78f07059a061c7e9899928be2bbc29b8f07019e05142988a9f0aaa112c34382330c86181420782af09322a44017800101122a4c3b78a948113000c05a81151b3e344c543808908b12a46192831d15352a1e01780030aea366224cca91150e0c7c14342af84ee1b64157849915620e040428aad1ee222ac3748f150d5a2b22556c1af03662af23fdc08526b9126636c8ac3156a2b1c0d9924311563c52157c2af0ff62ab45718af5063a1262556caeb15950abe15781af036640445804a9f88722a660068078925309941c78fc1260e05bc7838929133319ac80a492984ca0e3c3398fd31f323f049838145030205bc1e382cd1e0e0adc332869f0e121c1c59c8a9f0dfe517c29b86870c8e) (ReplayFast.packedGroup 6 0x1b7c96b8ca9143a28643a587690ed6326c4fe89c5201e05cc1e44aa784b223ba552c433084e131c266852a954710d421982ef17760f2254eca1b14321dc44e24a5794ae27f22c6c685086a109c2c694f4953723cc0be8a00952b0f641ed8ea3082a3a6252bca1b0ede28622c6c3d9046a207c2c64995943a1dac50c486f932a1db44d0481f86da2efa2c6c58d0e9f10d40f881dc8b1b1a1421383dd0e0a3eb45f74493943a1d9c50d428f804e243a138c0dd1b2502ce21a842707b20f740598a9d051e32b46588ebd04e21a143a7427187b20a3c1388df90b1a2a6c24990d51d550a3e54e80b304e20f6c4378e1b152a0a3c54d8311175e4df414c85f50be6264494589d8851f0f6c54e886f152a22fc551858d04e2386c21a8433084e002c2168ee5053e295c77b8c6d1dde088c850879f090e014433c8031262e3c6c40f828e95470f6c54e886f152a16341388aa3117e1a0c14f8ef695472a7443782711c3602cc9cb8a9a90df1634059827107b62a8c3428461296a017c46b88e110de17ec98e4aa3886a02cc2139152953b2a742c683d9154a2a8c01990a11086432c7554aa5953a0f6ca5a934e953f043c8f64a9d88c202cc13881e7153916361ed83d91d4202cc21a84270b1a118454f80330f323d24552934f07ce3e747694aa587b60f64a5a8ea0953f163423083db153e3b4c551c1e9287600ba54fc58d08c210d421391548b1b0f6c66482711c06331411a8a9b153e079c2c68ed2953f09c411a80b3153b017c46b4a9b8e5211840598271153600ba437cceb03ce21bc7724a9b87962a92457c2eb05091f76005800d27610d4e219835289270f6465882711bf232b421380e301ae22bc7598daf207a1f742498e82816707cc05948af87b209c46fc8435084e10b406a80d7208e36ba0dbc1b70bb102ce0598a9b03c222bc54f81ed08c122be4578bfa816709c454d81e107b20f6c0598e032a5e37e2059c271153600bc0708a9d03c200d43ca882f086a0f6421683db154202cc7508e691d223afc2e090e2816700d43cc8f4907b652d41f3934f01652a86005842d0492097402640b38b2a00d485088430f363cec21a842707b602cc2bb888d170a452476940b384e200fc059843507be10b41ed8cc91da646547674a9b87b23aac1388e0d15362a7c23088bf07b23aac1ed94b4953f00bc138823507420f2c02d88de9537078401782711c1a038401b87991e923f4454d8a9d88c20f2c1d091e495370f647558ceb19de0f6c7648271086a10cc213800b085a003414f94b51dce00541f283e7269e00ac802822308ce1654772809b04ba01f43258c71246a1b2c7b3435586aa077254bd245033d2a562098ed29527398c4dd432386460c5418c89768647259c19189c892cb10d40ee48c5918a259419989b4918b0c6c18f8976915f09c41ec83db1c0610446fc474f8c9e19448708fac855b06fc8d64271855a0f6c13880390e9e52d445f474f8e9e09c22c6c5b1245d09c6156827107b616347648ceb1aca014c811846103ea21bc2d892028b1b0ab413883d907b6163402994b51ebd163615683db0b1a00cc8508843296a11522c6c461055a079c2c681211ad916360f08729086a07742d88435084e16340d242ad87b20f6c7558ea1055a118420a8bfb270a07840f381bf034216c475e474f84e200e402c46eb9fa25152156c3d9086a109c15691551d790ab61ec8eab07b63a84138841500a6355c11a8caf195610d486e90a1006607840f490c91866095483e427187b2002c21682ad08c21d3c1388f271aad09c61ec874f086a3aac3758427055a11848aa8ebd039e23841ed8ea1195e32ac86e90a1006607a4413802f0bda09c2439c435084e07f4928474f855a1184005842d07b652d479388be8dd70f641ed86ea855b0f641ed8873055a1baea5a84151d410ab6470814501560ab42fd88ee855b238446981c3119a0f7400683db292622bc47886eb115622b445a88c51eea1edc86393cd0142236c4728083055a021413e86e3095e12ac468903d0a6e2f84379874f11e921ce11a814507b2002c00683db1d563b24a5a88e10156233454988d3115e21cc0e188f127621bac25a88b511ca1edc9e64a93837e17d485181e1175e1ca2439c8cd07ba0f6c46981c3115e23c437588b50f6e21cc9e680a10afa23940418537095522be2fb88ee90df33bc11a83dd0e524c8c91747dd87be0f641ee8cad19621cd23ebc1e3259600ca3e0c91b13460c944e447b585723f12247c43b09064c3223ec4f107b2123c23e906286a70034066835301a51ec61f38fbd0a811cae27d8fac89a31b742684729805e078c230470983ce081c3ee46e7883644ba347c6ff214d0ed6293914287670bac1308f7c875f0d6c171825323650c864c5877113110c7627e844b18b90a8e046839b0aa604f47b98a610b0d056635786e882af02141bd8f70829f0b7493c405585de055c0a78055162e0e2c12283cc80ab053c0ab8055154e0bbc0ac8b0705ba2d642f585e104b62d545ab83cb079a4eb41a38357071a2b545998b2715e609dc72284590fe1053e0ac814e850b0e2c12583cc829f0bbc0ab814f05462c3c02a8aa7160e0b745ac85eb231617845aa8b1716ae1cbc14285890fae2d7443586b30c5e167217ec6b705fa0a22142c2dd06b62c9c14282fda4de1cba151ca930795))) (q (ReplayFast.packedGroup 6 0xa9405983d9079e305c50d4aa7954e03e417988ef16422a9c17982a5016610d421983d9001a05bc0c088c900f601e41718b23125a26c44a180b51b56364c38f8a1b090e0f3a593c76914312c8e1c48ae1078d2c8655382f3164210d48e28b23160a2a9a591c435135d2c861ab835d06be2afe059800d00f201fc0c284c714ad2a9e21a8aa703b20bcc55f825111dd2a9e55f82f3154d2c7e3638c68963b10d456d4b1786b63cfa581c25915dd2b1e07880f307924edc1c4918c957f00341e58abf275a0d5c1a38ac7216a0f32563c43524d92afe21a8abf079a0e2c0ec4abf87960b8c1768435001a47ac0ee42f3958e003457a82f323160bb41718abf275a01e255fcac715ea2c741e542f3958e2bd4005842d05e62b1c55f8af5079602cc58993ad06ae0d7c02d8b0295e7096c5794abf958e10d4177918b157e096c0ec4abf958e0bbc8c58435157e0f32587c25b07952b1e58b8b0f05de096c56385eb0bf20d5c0d14b17886a2bcc5878b1d05de10d48d981d8961f2c3c58b8b1d886a48e41a29394962f2c3c21a8af3161e2c5c86891b305c6067a58bcb0f162710d40ec4b0f854a096c3438b0f158607548354b0f961e096c02c4b0f84b60a943438b0f16260f3c2c280b30016003495b88f127620f1c3b4929311ea1bfc7c54b13961e096c0f082a501661a1c5898acb071e3e643358673086a0f7c1ee81a303be16d47b24b1387b214d41ed818711e61c7c00190f717f52c3e1ab835d16092c1e33581de960b00347cf4b03801a23c4479876311ea2c0603c82ed1ef92bfe2a98f7295fb003403c84c100fd2bd612d843515e7094c0ec4aefa3320762576c0b3086a07640ee91990cd60d2c1778aca95c309448644acb95962b84502876314012b863b4876f14452b2e50f8a210eca27fa4d7c34503b9126649f89251356126448342a583ea45a4152466987be0f6c3348f00935302d46c9499587f212dc4de45f1937224542f88a9c929b245454e85f113ad24562f685eb0e9d230614789da90ef21bc511876d140121be3b98767140919463b98775143d18ee5658a1f0eea28022d6c36528d116362d881a2854b163431480b307b210b48818651054a16b436e86bf129a21dc25f84b1098624548a5903d15de1bfc4378c9f118218ec4ab48c187b210b42fc85e91e86230473580070e96287243bc877129b16c44a68af3034125360cb894c90ef1b744ca86bf07b221dc2fc85fd0bd226a44d7903d0dfe28744eb8a110eda0fe44fe84b713e126be60d83a3189526a6629914a932b0f641ed8c8322962bd2460c31106262bd44d289af07f226a243bc00d0c76255c266807c8c771db44ae928d12c516b61528651220602cc1ef83db0b5a18ec9468f03073217fc81c853714320b6c3ba89fd1e36153c4a189f101163d1c25e89e48c7716b415286512206163431480b30866109c1ef83d9085a0f6c43b88890cfe191478088c112be282c4ba8a13144217ec2c4876d13b227fc4ca863b22962bd41fc89f3097212b448689e717d226747c0870515c226ca4cac3d907b61b8c64383f913e5230616d876b141e285c3568589261d21de21a84270c9e2bb450c45ad854a19440598641132a194432485ad086a0f7c1ee859b9eca0772152c651220623040598435084e0f744a78afd129a0a9436f928d0dfe193c5e58fac854b271c31489cb138a1da432085fb0bca26fc4e089b913861ab42c4859b10ee21ac44088ad0d5a1ba415282e126b224041fc84b913792bf646091d10ca12be61fc89bc92b728843b38a1e8ca3440c4ad865103aa108a57ac3d907b638b41d18e6092b7440c460862901660f7c1ed894f12c22acc55e87731e0625744ab895b0cfe17dc2f592fd278625444ac89370a6e153c359858912aa166c1fc808b10ee3d7424e4af38c8a2572577c6dd086a109c1ef842d0e0a427c8e64aed8ee21dac511864514392bae1cd8f5a95cf02cc56587710ece4bf45104ae5816627244e387630ede272c97e89be95c72b8c70e83a91bb92b8e1d183a51b992b8618a90f6956b016455a4add91e62b163b888f09183163421a88c105d62b144608add03ee194621a84270ca217bc8944add91820bac2c68435250e0f1c56dc34b15ab0d7c0ee494d886a109c2fc85f30c9d2306460895d0c8a19040d0491588ea322a460c58d016625844ae867f1182257c3b1876f12c6255c1c7875b0ebe4bf4379870b0a6e153c49b894d12aa022c48a82e312960c7c9118f14922b0e3c7be83c7028a05fc1888115122923062c6895d12c218a421a84270bc217ac177895b0ca625642c486b30b3621ec4608ac706220d741a38915129a1bec396850f0a22255c25f8952959f257417589c4959b05f4478464390d6190a565c7710ee627fa564c90d0ee22402563c435158b46cc55f83c69587002c216804d02de014255fc38903bd2af64b0876712c52ae636f86ff20790cae167832a956f10d421683b305d6462c33e43719f320ecc0bd8370956b23cc478877111bd25f64ec89db0ec62772190c32112f92ace5568960956317cc0cf487390e62852556c94f0ee2257a439ca130ee2270a3a7c9b913b21dc44ed458d81661a142c6874f18a621ca3a7c435084e07f432886dd0dbe1d3c555ca1d14321dac4e2474f86961d3a2c6c685016610d421983d9085a163415d82c70dba) (q (ReplayFast.packedGroup 6 0x1abc7c683a3050d0c8e54e8a1f004e2b2447881790537097402f419b953a17bc2f28873033621fc4358789115a0a6c4ce832b143d0a6e3b88f15133d066e0cd877113d228342c486af0b3d066e5058a1f0d6624620cbcae324ce3c22081c197016606641a782a50626190c43d863b05e62a741ec81030d9e0a6c0d0846f11e60f64059831303320d3c17982a50c8621ec54e863b032e040c14d86cf034211bc5624197854a0f64059834f05e60c4c321819910f62a7429a819b032e0c8c3b88a0b0c5e25d2081c2a507b202cc1a782f30626190c0cc887b153a14d41ef83dd15660b5c236819d0bb6040c43987710e2a06bc4ad89751eca08f44d981c50faa2024788446d953a46d423681a088df05f412e8ae288db18ec1ec858515c6097456e434f8332190c18982a501660f641ed834f08da11bc29a865503c2166c07c868f15c62cbc550871f000643dc69d904b1bb9166e237859b09920664059831308da19541a78a99165e1d9c4ee82a507b214d438f83db21ed166e236846f0caa0d3c0cc8643062602cc1ec85eb034601cc2fb80f915c609742cd876d11e9166e4ab8907004e2742237c34f0332190c18982a5016611bc292868f0ca111be236864305e602cc23781a3154a2652237c0b30332124c1a78643062610d41ef83d907ba1b147b280f926be2b8a236c199016610d41ef83dd0bf21c6c249846d032e1b142cd446d816617e40cc871b0be6190c282831312ce2cbc3b9846c869f0d3c059831308de190c17991b5154a23dc4cac94d12161aee013895c869f0c4c47b85f3033202cc189846f069e259c59787730c861414236c99b13fa282435d846c92cf2ac40d2434f862610d41a7487b816614941b386cb1f1e1f6242ac9fd0fef1dd450c47d98fb228143b589fe8fb31dd43b68a208e370a94237868f0626190c29281990166194650e876d13f911be36e864306260f7c1ec83dd01f62efc39a446d896e147c4f889e508b611b442a8789251e1334485436393f21dd450543558ed2272a0ccc7d9062606641aa831105e6270415283d90a6a0d8c4c786bb0ca223dc4e3436386ce0d8c4e4862f12cd0d5617981991382190c2828313054a02cc1ec835513921acc3ec85350e3e18bc4b3846f138e1dbc4df851f137619440cb894f0d26460a328c9c1131e068c8d285e50fee270c43d891888df0d543218433084e414c1ec83db01660bcc1aa89c9054a1f6429a871f1cc217842fb89c3132a26e21aac1990c86141418982f30a4a149c4df89bb138a0bcc4e086b9054a02cc1aa89c70ed2272c34986ff1e2a1d04365898e86ab270435c85e1138616242cf920708dd0666321831305e60a94059819906aa14943638741137e1bfc4e58769138a17ac4e3435585e6271417989c9054a02cc1ef83d907ba0f6c29a871f0e36398462685b50be217bc2f585db129e271c4e187630ede0b7c0d783f9139626fc4de8f650c4212e454d89a283330c4c179831106aa0da41b181991392263c4a786b705a20a247ba88ad0fb223dc8c189c686ab0c4c179843506aa19441a7c34f247119464e480b3086a067c2f989c7153a1d8c4e58b3b1b890d5621a83548c870c4c321843505e62a5432889c8952b02cc152881d07b2305c38982f307be0f741ed8a97138e2a7436a87630d561dbc29a89cb137e1c7454a91b5155a17c42da85db05be3d944e189a3035e0fe44de862109722a6e49c8cb712012a562fd8a9513712a5e1ec80b3054a305c3ec88f78bd617e48da47d985e62712321c31307b202cc1528643182e07cc3ec481d87b20f6c74e871d1d311f661ec80b3054a305c21a8a9707b202cc1528c17086a1f642f9924503491f6605987710e260bcc21a8a9d167e256a321c4350c860c4c328c2a5079e0d561b483548c8723dc18982f3054a02cc1ec8a9d0a6a0c8c3218a9b166607841ec8ae3236a16547fa86388c87287c54e8197033217944cf8a0d10e61ac42c486430b3d0c8e0598a1f0ed6288c1798a9d086a2cfa081c9770166287c3b58a230dbe0b6c36a82f3153a22243288a0107be0f744b081a1033e08f4367903d1eca176c37989b510e609dc1bb8323035e07143ea87d910123dc440e8fc922c20eac19081030cd64bf44a34b3f83b22cee21a91810e16077259cc24927192cde005842d0096013433592fc9537194454d4b3384ba23ca47bc31311ee2ccc597cb23166e2cbc0d14b37832e01cc4b08a1b0bee2302599c8f716460684597c5f914352c8e2f58a1a923316242cf48f786260a9421a83cf0d7e1cfc382836903b90c4e17982a50166246c18988f7125e24643b9876d126224d4590c6bf2531246647b892f124a245e266800d122712fc03d48f786260bcc48d82a501660b6c3b887750ed624c44928935079e4a6478d83110d921b2c489891f122e364447b89190b0e14dc2a7901d124124664928183119d0c4e179891b016610cc1ef83d907ba002c216800d16422c8c49787750ed6249449a892d0a3a1b7c9468f1b0dfe222448f8051019a244c39a903d112e1b2c48c89170626364c69d8d91020a23dc46781831bb92c8e179891b16420a9405983df07ba1b7459189250eda24b449a88890e6a1a3a591c2f312362c84006851d099a01ea590c0b30866109c29889310a661dc425f892e954f286450e876314350bce5538b2105e6) (ReplayFast.packedGroup 6 0x12fc081820d11c60f8c2f588e8841b040c02e825d0bd612fc4b883e312d505e64a083e31275059e1918109099205e40be88e1119a17e401388d2822f27542f28950821302cc3b8839d001610b44978a9d0c76065c0b3810913661c2c8c08051022e25d456688f10397097402d4117886a31e2084c16701660e743b886fb06320a8c5648109059e01cc4ce41098166083c31d827705ea0e740cb832f128a0dec54e81092786153c4f9808b041a25d412482f9101a1eb408b83a90aaa072a106c43503c20772084c20f0c7605e413b894506f60e7454e83df07b60c84478829b12ea08e48b0880d101e202c3f4881b075604240d481b30bb221ca084c7ad02120832107c63b02f225141bd8197073a2a7432b86670cd621cc19081b311e20a6c4ba823922c2114410742a386321bec13b839d01661dc431d8197065e059c4a2837b153a0b640a6808505461eb4127c1170cce19ac43981b30641045e0d480b3153a0f7c1ed85d910e606cc0d7832115660e649e1824f0a6e08cc01c81170f960be2197c0b3153a0f7c1ed86d90db621cc4f986670bb2153c161875e854702cc3b88167128a0c641bd880d1ec1059e05981970c760e7454e839b15ce154c944866b10e60c841cd855301661dc457f89b315ce19ac58a83db0c424a2477d89f302ce0a8c059877103660c6413b890d05b2021c2cf432381661dcc3b8839d001a03541988643153a18ec0cb8317065e01e4486807b06460b640a989b304ee0ddc298894507362b9c2568553251219ac4f988731df60c8404381b31edd14c60428d770f662032197c0d501661dcc321863b032e0c5c1ce8a9d06621dc4236894502920cbc1bd80750966267429889f304ea0b3c9e489b30db6022c3f88f750e163dcc7b887c51036460429b81170756080c190432f82920cc406a800d00fe279c191851113660ddc19746438c86131c26684cf06c62742321c0d501660f7c1ee800d236e01ec25f84c3096221dc1b789071f9a27b47b285e105b2054c4ab86db010e26ac4fd81af014209dc1bb8f6c8b3f1eb44068f628a630cc406a800d133a01e416793c90fe220246bb894508db0e6c0b68c4087b30e6c7864363820602cc1b789e10bd60d361f189f88627040c2f985f905e728241f189e4854b21dc4e589c90eca26fa0c1c6511389040e2cf82a5086a0bcc1a7810306260f3a081c183020603542198427001a121c03d84cd0a590bce1a680b306c60bcc0c184930bf22af42fb8a230eda280426688c0869b02cc1b182f3069a21ba179c36305e602cc4e589c90eca0d344df43638306040c06a82f3054a02cc219842707be0f641ee800d07b611b41b189c90b3e1b147b280d113460d344df85310a1e20746d389c5016a17dc2f089391372270c3108af88b3f060c08180d50b37003428fc07f098e01e2236c1830206035415286bf0dfe2ae409f873e86c7060c08180d5054a02cc2198427001a0d34298836f0bf217842fb846d00f612c41b1846f921e276c013896088db040c06a8433084e14c40c182a501660f641ed84c709760d8c4fa89e913b6280450a83f90a1a3a621b7ca1b0ee627f21b1c773103a27b44e883f913f50d360c1810301aa245a0ccc7d910c9060e08180d505e602cc21a8183153a06644e389c90ec61dbc4e589bf062e0d8c3858897230207641a68afc86c7040c06a82f3033202cc0c189c9138e1dbc4df876313960c5c15283d9153a14d438e87150e3e10d41b18939160e2b921b1c9a301aa10cc21383d9016a0bec6d388110a661f0c07481470657130448041998206035405981830c762bf408180d50166060c31d8197062e0bcc54e82a5064606641b78b39032e0c8c3f241998206035405981830c76065c18b82f3153a0f64005842d03324bf4341866b15c64d9c55a419987b20cac3b889b303322512195c3d9136a06644a3432387be0f7444b829d1ec90c5e219800d01a22bfc066419792b61dc43b58a228307065c19582a5069e040c17980b30306066e0cd83ce830709f43658ab9001a035421980d1086a0c5c4e589a30ed226fc28e807b062626fc1ec83231c46060c46f432387b2364c05a80d7127205b46ee431784fa1b2c55c800d01aa10cc06883d90ed61f644db851d062e01ec0cd8d9303320c8c4a4432b82060354006807f090e0caa1aac6df0dfe222481e432b82060354006807f0d920bcc15280b30e7e2bf437f87d906aa26fa0ccc3171351065e08180d505e602cc00689c70332065c28e807f0166040c17989c703321474152834f01aa0034195807a869f1b2c38283510e810cae0cc80d508660f6400680d113660c5c0cd8d93016a2514191c16d01ae37720cdc4350625065e059810305e6271c0cc80d5054a10d41e7819725fe1c141898afc832f0a941e78103086a065c382819b06270d940ee419b81aa003403f4197854a040c06a800d032e1cfa0ccc0d5001a1f644ff86df0dfe1fdc444903d0d92065e365807e82070bcc0598435084e0f7c1ec83dd0626190c0cc834f0206066c29285270fb21b7c37f832313fe1fdc444928d0e6a40f458f81cf032d0c8e05982f30626190c0cc834f0206066c29287d90dfe1b7c293850507be0f7416d877513fa278444486af0e6a3e2c1b186930dd1066e54e863b0a3e066c55981a3033e24542ed8873035e0c8c3b889e9133e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d8c4e38749154e2b2c21a82e3038a462c14781de854b0994478428f85c60e24a6241c585c602cc3b18435028a05cc0c2817f128a24344978085038a26cc1c4834515e60f1a0e2c6f5064a0bec05a81151022150c3e189f301d2144425689e6809b02cc0cb87491596042400689c9051e0b4c265804d02fe01ea026c0b3032e1d245538acb021227240e2804d06b20a947e1404d85ae02cc0cb8749154e04244e481c505c6462c56582d3051e10cc213800b085a00342998587096a15941c693b7079a0d14132804d15810b5e05981970e922a9c08489c9054a1ed2169c28f13d204244e481c50166065c3a48aa711122b2c081897d07c62834367829b2382095c167c00d00f50a3e0cb8109139202cc3a48aa7051e0a9613288f2851f1d240598197154e222408489c9038a1b4414d8acb05c60a3c1e6429b886a10cc1638389242d0a3e0c388f2838b065c50f8109139202cc3a48aa7133e0b5435881c50bca28542f78a0d24f222ac45688811eea377c4c590d106220a220e2c961038a27a40cb899f021227240598749154e2b2c14784bd12c2283450f86b105aa2b2c30292790cd222cc456898b0fb63dd487e828912ee23cc1888a88851f07144f48197143e267c35882d504ea02cc3a48aa71596176c2f68a1512fa06bc36b84c1095a1ba448789f51156021c1fc88811ee21d342e541c5832e287c4cf86b105aa04244e480b30e922a9c5658103038a285437488ab11020a3c4b081af053617b44be8413118223cc2e582ed030a466432d898a8537287c16a86b10dd222b47ba8605099630e4487428f8166065c3a48aa7020617bc2fd8a0d07c625f20e2c19701661d2455381030bb6071211cc1870799071650683e30bc6276a0cbc0b3032e071425f8103099213344eb890b05e617cc35d41c594361d944fe41978bee17ac0cb8a0d0206276c1f189e90bf2131c23741978bd622240cb874901661d940e289f9097e08e426684bf041f003403e41c58bee02cc3b281c50396083c4f084c7120e17e411dc02712ad083e44481970e9212fc11c84bf0bd6516c2fc89528397274425f89cc838b02cc3b28889032e0bbc3a4810308ce0f8c4e885e10bf227544a882391322071425b89ce838b0b440d780b30eca040c1f189d10d661bd422d820f0f121f7c0e58289038a240c1888235213908e636e84350866003426686c5207a1c441c491c100f5083e2c486d7110e1a546ef827504ee25fc4c889a504a60d148d941cb85a6040c1f187890f7249ec49480c312d20c440a28b0e832f1d24084810301660a9425f89c5137617ac26489c107c626e2084c10301660e7408487490ece0a940cb8493099212fc2f5816793b627a41f18a0c8213042451180b302ce0e7450f82db03962834356820f286e0832107c109144602cc0b3863b073a287c16d81cb141a08e43a784b513ea1ab436a92fd22ee251c4da837b04ee022c3fe80b3153a083c2fd8ab28473287c08180b307c627a493c88ab116e22047ae820d25fa251c8bb89b5047212b44fa42398daa022c9ae81a981660f7c1ed81a90bb221cc0d983f90642127429b93c2841b2a7432b866b0cce0c8443981b31f5d072e11c80b3073a059c0848a23153a176c439863b143e0b6c0e5820d1566083c3a783990cd646043af92fd0e1614dc2a78947136a27d41bd827707f2022c547423981660e740b3810914462a7450f81cb041a2acc3a78103064208ec11c897707b6105c20988f304ba38ea11cc2db1b2e0b6c3ea87df101222dc37483df07ba1a243548f111eca26d2107ca9d035e06b443986690641083605985ef1539072e0b380b3073a17b454e416782122c8c0848103016628340b3836f0992276c1f184bf13d1059e0848a0d020617e42fb896113b60f8c4f484c7051d042605987730646042410681670646042408184bf041e072c2648669049212dc1cc866b23024bf43af86f30e1614dc26685f9047205e41bd82cf12a6278c48289df0536269a167c3e312b2281c48489ef135a0a6e16b81af010e0fe413b8a8e847325444e689d31206273c4d289d505ae06bc35a80870db6116c13b83772631072e107810305e6072a107c0b3073a0f7c1ee85f30d82177426685eb092627944ae890b142212dc7b282d70db206bc4f889b108b6021c13b83770562217c24d83f91299059e19181090166040c0b3820f097e0a6c11c8493099217ac1244239820610d421684b715fe4bf41ec86f3099a132411c85dd0bd619da11cc6570472275c4a889cd13a6273c4d286670d6a116c13b82a39826275211cc2a307c608e44ac42a392a6009c482429b899217e418989d68493277450783e313d5083e05987730419059e191810901661dcc0b3820d86de17e44ab80b306de17dc4e88363098e009c48341678646042410685f90646042425f820d02ce17ac26481030bc2083c4e98959099a08e60138908841f1acc317820f07c608e2107c95112fe083c4ea42399302254c4f1820f84720b5c0d6858924c9083608480b307be0f742498987128612fc25b837913ca27c436d820d141217cc360895d099a3d9416b81ad0476242c4d8814d04ee0c640ab8818841b040c1f181cb8992275a0b3c3230212040c005800d0992059c48e85eb222e0f8c25f891e82cf0c8c08484c9001610b40288167041a25a40e588e0841b) (ReplayFast.packedGroup 6 0x2cc084804d139601cc4c786b7153a271c16a876f137e020c7b989a3063e1bec0d4811f15ca11b433580b106420dfc6d08fc8823f06a408489c70166034402689cb00e6263c35b8a9d05aa1dbc4df80831ee6268c18f811f0e9e040c49c84c113760f8c4e085db10e60fe445288570dd106a6059810901a201344e58073131e1adc4e382d50ede26fc0418f7313460c7c08f91cb1376121c2c3413d8222343a08fc4b50b0e26f428284bd13760a24074d31f10a61fe2041c1090166271c3b789bf00e6263c16a86b704ea01344e585370a9e154c4de8939011603a44d1831f0106240408f874f0352227409e41a98212271c16a878510b104f625e89ba823f04244e3827505aa03a44d1811f10be22d478a411f8212271c04586d501662a7402689cb093a0fe44e18cb70cce06a2074c08b0212271c36a80b3153a01344e583df07ba1c2c7b291772302195c333832110e60e140d987d30562221442f8faf113a270436689ba8107042402689cb0166271c3b789bf0a9e26f42a98939011614dc039898f05aa13047a389ba80e7013408489cb0dbe02cc1ef83dd04fa047c4e386ab0ede26fc039891b041a40f47b286f313461f0410c89bd010614dc2a9893901d20bec0458147101a240442d84c1113a26ea041c10907ba0f7c02689cb041a3d944d1827701a2047c4e386ab01661dbc4df80730f821b7c13e903d0de60c5c36a8a9d0206093c49c8ae5073611b409d86570cd6199c09e890100720c84439808305c20dfc0d988070b0e08444618505046a1cb43148120849f0f741ef804d0212272c1068f6501a2047c4e386ab01661dbc4df8073123610cc213810101d2051c48084c10a66161a10cc3dd07be013408489cb041a3d9408f89c70d5602cc3b789bf00e6246c1ed8621097224e407481471201083608480d1023e271c35580b30ede26fc039891b009a272c0818433084e1a5c36886cf07b226ec29989c1127214441f1874f096a161c4de8537262501ce08480b3009a272c03b89bb00e61d3c25a89bd04321a5c36783d9138224e40458109138e02cc54e804d139617ec55982df0dd23d1c4558537110208343ac4219938e1d3c25a89bd0daa2a7413e86df07be0f7481e8f650de6268c13b85f10bf6178c4e08ab310e6162416f8d0d273101ce08480771376042408183e3138208640398900843302cc54e85ef004e2aca08fc109138a17dc4dc8109048e17e4091890081a30424068811f138a0864123c5eb1382040c26389bb07c6133c4dc4219938a17ac4e08103120208644dd83e30bee26e210cc4c30bf226e4091c027129d047e068811f02fe003425f818500f5047e068804d08660f7421683db023e0b1415e838f071a0e2414d83b9140a26dc4a485610d8a12ac4d089f7063e1f2208fc11f01a20bbc1e3800d02460d74339851e8247034408f843503ba05ac4b3411f823e013457a8a1d07760344177800b001a08643ad875f02461e447b54123886610b409193d6843310d4860824503be047e059804d15ea28741e080d1020610b400683db112e3dcc8bb8219023e3d048d382470bce275a123c2470e421c7c2098ecc848f105c00140d181660b4c12782d701a21dbc02682470fb90b5e132818714ad093e16980b302122a74127868315c9093e08480d101661dbc4df824f009a042418989ca85a702cc068876f009a042416989cb137e0b5c189c5831ee50b5e05980d10ede042416989bf05ae05c446f42d782120b4c05980d10ede26fc127c14501d205f446f40e9821224e44d186fb01661dbc4df891b0f820bec05a880d10221f0c074851113760cac1c08277009a04244e580b3153a021412792f885a702cc068876f028a0134219800b001a071406a82471596295c9d8838f011205bc157896f127e0334483833702ee26ac13b86fb070235dc24c880d0a6e4be4a2f92890cd627ec0d98982848f02cc3b781c501aa0514219800d02e6061c0c280cd11de234447a88cd048e05dc46e4247810a0e3c47782770df60c941c082fb022a203429b92f928be4a2433588eb036623620e2c1c502fe061c46741c580160034492817b276105de0e2889682d70e241718345078d03460268109086a271c510838f01a20b8c0b58673135e0f1a0b5c109138e02cc15282d314ad034608489c701a205dc1528109157e271a068c99d0212271c0688335048d034608489c7133a0b4c068816b12522432123c92f02ef05ec478416b8166295c4ff8109138e0134510838f028a0bb40b58177078e2514497850f038a0e7c4d941c5886a0712068c0b30212271c0268a2105a6295c1c784350fe22024068890d05da05ac0bb83c7128a24bc6bb89b3038b1c2c1a38197a3020762068c04d14420f6c0688085010e251431089f281a304244e3899d028a23c40bd8247125d013608480b30e92065c5658aa7009a1d8c4e381c501a20b4e0c388f081a302cc3b182a501a20e2400683cb079a0d2485a40d181661d8c4ce86f50dae10d4219800d13660e0c15283cb12ca0d7449780d105a6257c175918b03bd0b4e3da831f0d6e0b4416b8989035a0b4c1e6838d128a0bec3fa880c85a709d415a82ed121a4f243f8924305a63dc216bc2d1063e09d41c586692316284c17681af121a4f243f888091ee20bec169c087128a27cc2a8813c838b065c08480b3009a)) (q (ReplayFast.packedGroup 6 0x1cc06884350796051c576917703b9051e05980550106047e005800d11e21dbc9d8408d80e602cc02a808315960e3c52b80d1001a096c9d686731601020e04184cb011a01cc068804d001a06f40bb83cb023e0a3c8f5411f809a0344039811f037a2444046817712ca0f2c08093ad068e0d4c49a8147136d06f608f8101011a015403980d1037a0f2c10893ad0ab20d1c1a988cd11ba051c467421181a201cc0468055037a086458941bd876608d4132825311e2234c46c86ab0d01047e046805500e6034408f81bd071e0ecc18b91c10422096c13288f111a6235c46d83331f11084618b83cb04320d243f241bd811a015403980d1009a28844a48177071a0f2c1e6831105c60a1c4d0411f811a01cc068804d0206003408f8949071a05dc3da83cd0272048485b807301a20f3415d83cb011a222421a8433084e0f749d683490e2245ea0bbc26511e9047e046807301a2047c0bb82190fc9047e13288d10d064bf2046c08300e60344026800b143a0e3c25a82110daa27c408f8235011a266c14791c1136224b418b82770996242c1708087028e250c97e85530cae311401c90050446097c4c3895d035a48aa0a3c147016a343a046c083011a132c485408d8422013450e807301a20e3c0de83c9062202320dec211023e01cc06882ed05c60ef4485899b1e2a22b47ba8929066625cc98388ee835310d40de4083810606a4108c055143106f612c81d8835301cc0268055010628741c780d102120f7c1ed86ab13ae047c0d483c9062206f44ae82df0dd222ac40482111eee261a108c8ef04b225cc17e8f6313360a3c4d841bd80e603440268a1d071e04244eb811f03520f2421a828529fd06a61768acf004e242a08fc073009a28741c780d107960f3418882ed05c6242c4cd808d848a3c52041c05500e6034402681031112020c17582610766179414283cd1442285c4c6838d07120a6c36a86ab036625244db85ef04921b444d082d5196e06a2041c05500e6034408f8211011a257c04186ab1efa0f2c16682ed05c60c4447c824f1295023604689d905be238413280891efa0f2c10c896905c60c444bf82fd132102362ed838f0dbe2224081800b04ea0bb425c918b1efa06f413282cb011a23c435584c105123d748f042898826239446888a511c509d613a890d05ba0a9421a8f7d0796086417183111312267417e87ed12e909d635582df04ea0a247be83cb05c60ac437488ad1eea017c188892911b50ac618882e311fe0bf447d855911990a261328027119909d613a8253004e23f213ac2df0d563df41e582e3062208644bd824f11f908667be82b7086a4604335870b23f207742ac8b368423015403980d1009a02cc510897d12c61aac16f8219134208444c6825323160f2c17683111222093e3748245915a3dd44944211809a02cc02a897d12c608644d08a2105be1aac03980d1035a08441768245079a0f2412d831105fa25e2122c2df0daa0e341c48949136e12e44fb918301164d7445b4219809a01cc12b820e823f015402681030166047c124897d12c6009c0d4c4c11221047e0d4807301a2015402f83cb0622047c17188f1050e236a0d4caf500e5047e8c58f7d04b6099447888d311ae236435590fa80ab01cc068804d02060bbc08f84bf00aa17ac26482491efa09940914055823e12fc03982ef0dba0344026810300aa2a8c1e482bd071e40f436084c90491015608f84c9023e12fc039804d020606a402a82490be61334108c963041f009c48841a981a201cc08f831105de3df4081820f097e06a410882450246047c039838f1562470448b421183f209aa0d4c0d100e60bbc7be811f097e040c2198427001610b48cc805704b2014497e855327ca161c2ee8533012e084410c83e312d225fc4a881a9132108664c2895912e206a44cb421192a626044b581a91325083e25f81030be6097c091c8e911c20f8c471411f823e0344039804d143a0bbc1c783c90246131c361820f07ba0f7c7b28435001a01e46ba81dc841f0f741ef86c31eca10d41ab81dc8247047c09189d701a201cc177804d143a3df41c783c9041e07e42f9937c841f0bcc081420d869a2782091c4cf00e60bbc26180d1009a047c50e838f07920034091899b06b201ea091c283041d047e03980d1009a0034091820d0506084402a84cf023d08461778f7d04ca17dc470420d80e60bbc10685f70421048e03982ef081e048c10682118bd6222436e807301a201340818435086609244d086c3051e485a106c07301a2462c21a838f1efa53fc1e44123881e01cc17780d1231617ac02681030246119c1f18249130a0e3c7be83b30792096c4ac8311035225c2091c40f00e60bbc068918b0bd601340818123098e09244c0838f1efa0ecc1e4825b12a60c444b581a985a20bf2091c07305de03448c588890dba01340d485f9207a048c551891111fa23e41888f7d05a20bf412d88fa8353103c2f588890dba040c1ef86970d8609246e48f4c824701cc17780d1009a17e401389631efa020e13288d280e7042404189c5048e240403985f9024501ce0848083138a091c039800d1372047e261807c81070424039898f0d6e09d402689cb01660f741ed8a9d138e1dbc16a89bf01063dcc4d1831f023e26f431084ab097224e416289010ebe4a24144866b10e61fc422c8320823f) (q (ReplayFast.packedGroup 6 0x9360e2805500e609941c782af049a243c50f8a0d133222b47ba8255218e267a12ac0730112099421a816b03b9093603981c5011210d494681d8838b222408b81c502122ae40bf82610d9601d4549824d04aa0a1c4c94255822e093416d86a907c62ba4176424d8d9609541f18993064e0ca4126896a84ab0bb4193832912e20936166891f07c6249a0e2c889038a098408441c5838a045c44489c107c609344dd41c59112045c0e28255016618ec130c6c71571095644489f907c62784126c17f0211071644480b30c761dd455c86c90d8e01d2091c88904a9045e4eb88890246045c12681c504ab0a6c08441c5822e048c4dc89d1038a2762126c9b913a227743b680b28247045c0398123035209341c782af13ae222455c86c90d7e136a126c1a90246045c4e8800d13ba275c059876913b217e42f581a306b606841e58fe91f2906a60398251035201ca08bc11713ad072e12690c8824701544ed4117822e25440e589d905be01cc059805513b6048c4e986ad0dd222cc3ed825504c2191434386050cce27743b589b906be2a22130c9d912a225a487e897f0cd2181212ac07304aa09744bf872f12d1072e4a880731112159c1ef83dd0dba13342f584b70396015448189d3139e1ae44ed82dd010e1b6c22d86bf15721a9c4ee86f30e0a269413b8383018626e4130825504ba25fc4b481ad0efa3c42130c05513b61b7444483df07ba1afc3538705134a0984322914b12d208f418a800084c301544ed86dd11120f7c1ee86bf0d4e1c144d282770de617ac4e986870cae178415140c3818601ca08bc1170bf2276208bc5e500e6098c444805513b6048c4e981171372061c17583cb156e0f3434382c72295045e356805513b602cc0df811700e6098c44482db0ed61ba44ee88ab115a4a3455c88811eea25fc36581b313223ebc77f865712d21914343412380e6222436380b3157227743b589b9018709940c3805e80eb048c4f3407391de01d413080c311c623bc44480730d922ae416b92630165098625f8334824727641f18a0a8187119c08180c300ea0cbc266826102450cbe0618075065e12dc198826108ce0b5c08180b311d209241f1876b13b10cc603a807307ba0f6c37f8fa484c30b5c059925b11de01cc3638260865f030c23388ef00ea0cd426b40c385ae01d426484b50996030c16c82db1219030e03980c3065e1b1c474432f85ae23bc059832f0ed617b4505432f91de22240398ab90bda283a176c6c70d96265a061c8ef111201cc06188f1065e0bb455c432f81660b5c3b588f486070d947ca40c391e21ae416b88ef016601d403986e9115a22d47ba884d0f6e3bfc8528311074a0ca40618921059a25b2061c8ef00e60c0c06185051f2a23ea192cfa715f90c6e13e86cb0d4d0a1637f91cc838b1dd40594075816601d414288df038a239a17ec85513890a1603986bf050a239a176c6cb11b50b5e03a88de850b01d446f80730eda23bc130c35511e907163ba88f0830b26f429d89ca82cb0cbc4b14075838a0a1416b82e3078e071403982d705c60bf447a8285030a238c03a826102ca233c21983dd085a0f6c162838d0b7254740c588d10956147419288e485af09840b28b04850b2c74039426180e6071421a825b95b60f2a0e2c23500e6040c14081c50d922ae447a828511de098412d80b30ed219544784285850a239a152cb2713f90a6e35f8ab8850b0614471816500e610d4213851d15fa0d6c8aa83ce82cb01cc0b2828518861a144774285850a239a0b2c16500e60d841e54285850a05940398361038a149c07f8361086602cc1e58ac70ed20bbc1528a18850b01cc1b0818511ea1bfc1da88e2838b0614471416582ca23ba0bfc6c9157105960b2817f00e60d8406a8185086610b447181c511a20ed403b85270e0a1bfc46d8f9511ba23d42b088d70a7e0c6c0034185866201cc0c2828511de195c03986ff0dbe0f7c1ee88890cce1a9c47586c70d7e1b2c47488f11656236a0c2c8f511de119c19988e702060cc419a88f105ae17b42ed88e111d60a6c0d788ab1102104c01385cb119a196c17681852316236216bc4670666239c08188e902460b5c46c83451bbe178c475434585ae2364233833511e20cc4039888711021f7c45590fd02b2235c466825b06be427216bc467066a23c4357807304a60e2c1d782d711b6233461c8f850c290cd608185eb0992048a199c10301661da447888ef0bd617dc091433188ce234c47785ef020617ec091432f865e14fc49b432f8a6e14ec191895486570f7c1ee827d24e50c962a19006836f0f7c1ed81b686470f741ed809509550c861c88422862f06d48fc42f98df60ddc18c82f88213042402a89c8809b01540268a22862714f44fb421189e60842181c6af263d0bf61c78c9285af0bb48924049844a0122169c2e127990b461a88e4e859b0da454c415985c2056204bc165012d0ac61778f7c85371abc8c1422f8afe22ea0e4c22f03910a3e140881e851311142eb4285871e3d6a02ac71300a909d6208905e84573edc115424f803e350a122c4f327a90866306859884231a8493841bd8f521cea00ec01d209d05de2158c6a828f53342c8411f8c524432068c145060502363d4882a81070394984407391e6015603980b300aa020c52b808d04ca047a046c08d016601540418a571596) (ReplayFast.packedGroup 6 0x1bfc03a80c30d7e1a3c39f8369098613246e540c3816a030c05986df0dfe071403a8073001a08d412c828105fa05fc265807c816b109c05a82350d0a0a041308bee816b01d409185fb0bfa04d405a84cb022d04d603a81230bf610d421385f50c9e0784207846725b5048e36f86ff038a163208bc07301660bf41c782ae816b003436f86ff038a01f2044c847107a1de203ac123001601d4266800d016a244c0054075801a002c35f86dd026a40f41ed8117016a52d403a80730112091c0a38183030205bc0db84b100f5051e08b83db048e52d405a8075001601cc2fc85eb028e05bc0db84b102f2092429f820c828f051c0c684bb036d051e03981690646051c11d8906828f05940c2876d041d0226005811700e610cc2168c9f0ac212c40b781830bd6022209ac11707b60a6a091c00b01161afc08b83db024502d6005808b0d7e01d408b807307b605ec0be80b3016a17ac0c1812385362ae205ac0b300ea01cc0be816302f6002c04586bf022e10cc21683db05362ae42b08247036e12c4044c20d01122a4a045c109086601d4039817b02de061c0c0800b022e10b41ed80551402251c16784b113ea157429e824680eb002c039805500ea013408482b104ca286a03ac08b001601cc21a813500ea0bbc5774075811604d400586bf086a109c03a80b50dfe048c327819b0a4e1cfa05ac00b016601d40a385f90169051e0a3800a816b01d40458135034101d60458135001617ac03a80b50d7e2ae45e5868e80eb1b741b380751796452a05ac0b30306149405a83ce826b02cc005807306d24c1c0cb81350c9217ac1e7868f0a4a060a0cbc369016612fc1da85270dfe3e540c1413580e60da4983800b0d7e02cc08b8a9304aa2ae409a82cd032d09565f18280848f105c2098ec28337002c36e81170212048c0e28ab105e504d602680b3022e01cc124820d0eda0bcc54983612641022e045813480eb2ac40fc8074828f060c25f8196826b166c005408b801601cc21a82e9011601340848b030561022e005800d016a022c80c86dd04fa0f7c1ee86c50d4e1c140cd408b801610cc21384c7099a14b404540b580e610d4213915500bd022e00586dd04fa0f7c1ee86c50d4e1bfc0598117079e0d6c0c185eb048e0834044c76d049101d6090805d00e5002e0448073001610b4059808b15560a8c0c3807504be22bc1758239071a014402e40758112022c03a80b3054601cc5558187009a10d421683db016a0f2c12891fd2602051a05ac35f0169022e03a8089009a01cc32085ef01160f3c061825d26f9030e81180728117022c2c280c300be01ca061c089009a022c292800d00ea030c7c5870524b202cc08b807304ca04d42c284171a5104d649a892f0ed6246a061c04d1112045c1ef83dd07b6504439a408b80ea022402685ef111202cc0398435085a0664132920d011647f415d83af236607cc0cf40b586b6067a045c08901660664026807307be0f7414387350796060426c40758112022c12d8075016a1b2428e808b011201cc21a843301662aac061817d02e22bf4464830305a20772061c089011602cc555888900ea02d436483dd0a3a045c25683df0b0e030c30286e10cd21a9c38287e4818710cc2168565155622241ed807304c6017420b8413026e04d465a90ba811702240398435085a09540c380c30c12022c457867884ab02240398255030201cc05982a3054b099402f4255822e095403a80b50d9202241ef83dd18de02cc15188890d4e1c14159890d054a009c4af42a580e6099444482eb0bca0a94888868722960f2c5618058856702cc15182b30ed2241c4cc88ab110208ec17585e5054a27ec6ef8982856702cc1518911136e0b844cc827711560acc013896285672444039826511120bac2f28a17054a44444c6868708b2452c4a4838d206d0a96039800d23160ebc0bd8078850f02cc14382a3854a2872143c07308660f7c1ee842d07b622241328735079605bc2b084ab05720b141e3425b833202ca12ac089141602cc507876b0ed227044fc80c3141106de0db8a05062625220dbc1b7127e14ec49e41b78a7e150c4f640b58112013203ac089009a045c0cb8089049201d40398435016a2a4c13280b30ed208340c3825a816b1dac059408b8c1206dc2ff4089850e02d4044808b0c1201cc0848255071e097c11c429b882e492a143c0890116045212ac10905d61822126c413082e3b12045c0b501121b7c21a84270dfe0714045824d0d92147497f83250e85093605a8089032f0bcc08b408b81160e7404482fd0165022e36f86ff038a02240cb808b133507161ef83dd0635022e05a8089022e022c0bf82f281170b543588281046a0af4159827f0112045c21a80b301162b541e340b581121b7c05a86ff04c20cac15982bd050208d40cb899b05aa07144e283c706223e1a0e2c0b501120e741308281057a1bfc059875d05fa0ea42c18bf481170af437f82fd0eba3c6c2a78537127226f404586e911563d74209849c832f022450c411594ae02ca05ac0551436022636f8073111207141c78265055e02cc02a824d04c2243c50f8089133e0b8c0b5832b1efa0f1c4da86f3028a061c0b7817b062228044a38931010a02d417d8115102215ac543408980e622241308089086a0954385819684ab0a0c039808900aa23141b88f8912c1)))) (q (q (ReplayFast.packedGroup 6 0x41ea237c1e7277111b6227823888b307842ca88bc88a3038c0708e88885b328c06b842d1b5510e685088432701032607380dd0192001a21acd83104a0002108c21122a910ce21f9162885b11fc3938309284d0dee2dc837a884f1d4c33e43fb80d640d21f6c5b107b90f7e7b9901487bb07d48ad43db8916520a1ecc4e529010f3611a8168878f073c13343bb8b620ed60fa83b3a2061efc21143238c360c8a1d7c5a707d90eae06d8006873f014c924438f887e31ca1c5c41f09b50e061c090f0870700641e98795214220bc09193450db243721c0c5a301f64f3a1bfd0431b550dee049814086ef02d46ab42fb85f622f21b8cebb053e354a1b7cf171a3102ee20880ba86d31a4443a42a590820a921b3c0e3016a1182053c0af014e42a21b2c0e327f10d8e39283ad1ff10d7ea6f800086bb37846e4435ba9e615bc759435781ce51c21aac59517810d4e20a938521962fec4208237259d0d3623c8dc885170a2c2304345a142437219ac56f1c650c0e1818d6686671d5c33c4331879e28d2197d1391a690cae2bb814886534a6c7584325a91a48ca191c4fb041d0c6e60b8eb2862b112ca8d42eb88960baa189c1ff27390c3e23594448607048475742e58846440c0fa81a50722068417290bb003609ba0b3c415270a06bc0b342fd889a099217dd2e904710bce27b823885df1874176c1f729bd0bae2bf84f1201a10fc171c20f042310fc16c821085c30acc23083a500010b1e16482c70272522a16dd2610a550b6639b9008842308448c342af8c46112412482ae85af088c0b242d58db21b6c1fd42d1879e1c8453c42cf88924b6480642cd83ee120215dc0e519ed0ace1d092c285630d2406642af88924b5c799820e854b4fa423042a3a7f6118214dc44904910a2e2ba93f8850f096c281400b801646f213dc00b09e9024e005809284f3002c67840918016024213ac00b1cf509be005941c816f002c05b42658016409a130c00b23b5097e0058ff284b7002c3804255801649f2124c00b207d08ee0058f288473002c79b420f801610e2007c00b001d083606e8d0e839721049b141c585fe08a40ed41b78746292a05dc73d017506a65eb8e14829742840a540bb81760784a9740bb98b2210c05d419b83fe4d0a0ccc00b0ce1052e421814b08ad065e38781dc830b088c226804f200a4b9431181df00361a0c77e902d061e09bc38581311e99060e30e8d78830339fc7a141658dc251220a7c5c127d5052e2ba8df882930524805814e829305945f38beb029e052c20a845517f621044228f171fa24acc94d8d1f029237da0b2c14f029610540b2829f117d05960b2814f029654b4896416f98b619920b4c415187a426c05d8833270a162435c8845035e3f4493282dd2649053e0b7814f029605a48698dcc82ff13a49054169882a3fea0b3cc3d21361ae48cb414f8296053c0b48dd7082a432c5fd884503c207a47e8816682f33f9c8654167a98200020a7d32f0296053c0b78dcd17ba2f64314816704e905be0b4814a829f10540a78dd282d310540a741678aea11820b2c14b0c52021e20a80bb270a30f484d88331082211435c8589105e3f442ce92ab264a21fc04382dd28fd058e20a947c82af039c85f4155882e30f20a5c155029637b420b934f1bfe07ec0e78ba1170e16c434288bf29ae05247008223246a09a41c78b1682ab052c6f684171b9e053e3138bfa8297402c6e7932f1bfe434c6fe8fb51c05052614f8149228e37fa0a4c11f201637b20a3c00b1f2d04d607593da824709e413d877a822f044406e91ec822b52d42b582468227052c0a8814d02922a32084c6cd20e9040e0908d328187104c20b8e3a816b433c9fd40b389ee044a04bc3e3269d022e16c8157113d01de0e5882680eb035c8b58cb880e701cc06b8fca80e73f746874055860a077a026c0e3153d003637184d08017040c03a810900aa003403a800b143e130c03a808a801701d40268a01001a1b9400580730bf613144b0890f0bda28340a788ad116a3dd43db809700ee24c4257815505a627d204bc07512c2283435682df0516267a039c6e5016a013600684bf097a002a006c39d00ea01cc026838f012e00340d480b3030e08e41e5805505c62b3c1888a1f1f12267a05ac075022902ce0068075012e0452006c04d00e610d4570838f00e63f4c157800c812f013403a80730866191c1328055012e17ac2fb8166812f015403a8435084e002c50f85fb0bda194c343866b12c227a44c589770d5e43ea026c07500990036006900080eb01d405a8097022e030c0594117822e0d84039817b03520f2a08bc117012e02d403a800d01660a8c26184cf00f5045e03a85f7022e025c05a807301660a940cc4117812e02d403a80730166045c0c084cf0331045e0598097016a01d400681170546130c03d411780ea025c05a8117031a01cc006826500b22b0c1d78078822f02cc039816f0187060c2fb8198812f01d42648097097a132c05a8073001a02cc03d817d059a030c5554097801a025c03a84cb097a01ea04bc0b5016601d4292807302fa132408b8433085a12d42c38565012e2aac1b383cf0bf6456208bc0750996003425e807c81870d7c98340b5816a1b7c37f81c500ea030c2fa81a4818702d436f86ff038a067a05ac075016a17ec2f686df0dfe07140d140b5816a) (q (ReplayFast.packedGroup 6 0x149e6d180db1cc1147e2c381a914c5024604884aa8a3b13b463f867f088a185c2e8818089db19fc270c1f5268506a60d484e109da5404703451181424a5c690450f8a0635446f981051b51140e0508d1f020e345227ac61725ae193439c8f7889e713e4395434b8696108a0d4c1a923d23832276c5730ad63812270c57b17ae15bc70744d189a215ac2ba8e4889a339442b78e46899b3efc2b8942a898b2dbc5b687671681130e8ee8f230595130652e8a7f0ed62a0a25fca8114fe1dc452e41bb83763daa25ecb31164a0c7c5a34431851210c20c9c18b1d1a064a25bc48d0101127603593d92161126e3718bd0819b01ac0664335866a11820d2c1f503491266a588002819b1a34066446d96de2dac3b58b40886b15c42b48de288634f448ee9054835328ac0d4414d803e2eac25a840c81170534045442d8e42020c1d281012a220cfa20ac013009a15a420b930b06df4ca4420836f270d10462ab840c87ff12542a243eda43200848ee8efd0de229ea1f2d3e91d410f6e6b9804a879b0bd440943c783c653921cfc4611c8e5394724438381ce4fe21b8ce57112e40b2147c0dd27f1028e14c80f701464b4213dc0e701ba344a00ed29b003906ae2b9924e827b28f414740a1821e04f2031c43f0e7a10cc613864a803b00ac1b8801d265e0284717401d86e200ac0318dd1265e38bc209805f002a0f4c314827b01c649749fa91df0f2a1e64850846708d616547e890bd264a06fc16e81ab01361dec030802b18523094615827321ba40d46978b7d089a07248598fdb009608c400e406380560dc49978e2f00c6028621f802b06e2104c61582730b6246c48ad8d2f03c20e0c019406380560dc432b932f1c5e09ec2098145002a00ac6148c2501564cd400180e700624fd48ef87950f32119c3dd882f1fa23d2483990bd264a13846c382dd00c602843d7888111460ffa067c0cf061641da1b8c37104f610fc1f6430fa7ea13b48ef830f10950dc6997919d073e00ac314865706e24cd400143718826039c0f18d3927ea428ca238370873f00ac2d88d4d002a489c00180e7006246e43ca43718826005401991570f290a5e246829700f90d4e08d81348653039c9c143038252229a13dc02b1c8e46746ae85b122065054100800303c63f1a133c3a90af2057211ed2a724ba343a0fcc06b01e201fa0e6cf73084505e600182e120d237420b4c07d2a520c9205dc0f9015610ec24890490b0a4b9c875827b240900aea95802a81130c1c23c408781560f6a016c1e903ce0002015c41514da05a420a9377011200cc0f480bb002a105401681bf02f200ac0e690ef1a7500ae05d8089006200cc20a80150056026c0f481e1010e0fdc0a480d7298250cc6c9417982f21262044c415011229b40b4c4550066005420a83d31082211478b882f02463f4416a92b281131054976808882c716c445e408981760fdc018808902d207e46a98163055507e605d808707ee07e40a48c151a76036c68a84f722fe4a6c23641f981c2451c69d4169811200cc0f080310176105404381f902d21e3441793450b820a645d385351aa611d41fb814906e210b430f90e483f3536c0434089806211d405d808707ee07e40448d2b0002038406d81491122360a044c03303c202ec20a80870952078c21f8d3b189e16c48d8861d04ea39ac3948653000e4e1422a87130ade1d2c11e808883f310549bb81cd806607840b4c415298102ee05d841525d654b40bc841521423eec01983e703d21654a0a8000817702ec1a9816881770f3405d416381c243bc0a440bb817629948508033039a021c28280b902c5073615581e3065d02ee1e68087017614140908ba902c505fe1e082171cda099c73394ff039a10c48b740a981520d7208fc1e317a5021e0438415023e05fc6488c9503f23abc0bc924683f3463c043811f02fe0d4c718417f86a600e45e68c31185a3894a97411f882a05fc08f81f90dd6530208fc08721aa047c1fb841524be05241a9843482ff021c86a80e7023e0fdc20a925f029200640648c4d189215a493b932910823974422411f882a00641e990d9297e047c417812305aa389208fc411104621041f2850d253d021e043811f02fe353c1e3811f02fe353c043829f065105fe20a811f07ee497c0a490d501ce03740bf8d3b02ce34520bfc08721aa0fdc20a925f0292047c0bf805301ba035422992770ace03241e0839f031e046c6d4417f810e0fdc20a925f029200544228fd1005a06fc133411fa552021e0bf8087023e38c4732841503c62fea08fc08702fe43541fb80e301ce052400090f7019205e42b482ab1fae16c4a51408782fe104486c80872942047c00080e71a61021e86c817f010e0c0c07382aa810f02e40b1888d010d05fe1fb849b02fe12dc24e80e3029205e421ac0ab0869127624d817f093a12de0bc8e30893b05e4145417f893618a42088121294234c40bf90d88937435424d849d266a3aba24ec3f701c603740a4849d1aa616fc6d5449d882a07fca608fd1108a114c2ba81671b5d126e86a841102fe0c0c0ff941f281905fe20894bf03c2503441687932981059e055882482c7005420883d308aa426c9b5883310821ae436c81670b1220bc0b1817f07f910d607380dd086912660f081e926fa0002249c5b520c10d762c282a11fda1d441ae44818e3e) (ReplayFast.packedGroup 6 0x1d7c3b087591f364f0c16282c306ea0e6c59a86a10d3e2db458c8af704ee0c6406f9109029212ac2ec83a70216041c5af8b67278a1b6c0d9877c81bf15bc3a58b6f07362bdc36f803f01be056431e850282b31a7c34b806b215503262b78041003a03240e281591caa0d946ec41598ade05649fc845101c6035c0bd41598ade05640ce41c59bee0d94758419d88a215bc7098de909be066e390915e82f72e046e1415983fa384c20b930b1fb2210c2ca90a124d24a9411e40c98082161c2b7801d019218f406fc05b14e903266fb8eb1298e4d8a020c04102c62244020843f03064b8c020c15902c601040648ed526e2001c07391471c92078c01b879d102a0ca417a83528193058c0ac80410192037c0038383228e22c472840dfa6e20102064cead26e2001c06480df1c6628bc7ea819c81bf319c86a8e9a808305640b1817b1b6e3b54020800701be451c72481e3006e1e7440a923f0651010676a80dd29b2335c66a804082f705640b1817b000e401c0cd81e3006a428442187f3033b4fa4756419b800e0e0c8a38e5082f7058c0ac817b005618a423a81ff033608ac1a5419b88ae210c7dd859c82f73ab46d493e901ba433a0acc17b02b222440b1417b82b210fc0bd8182830f3e6c231819d0c9505ee97181598336061c0ac874b02c600740e2817b065a1d841a9432d8006078c0fa8b1082f7071400183a30e9600740bd83278ec2108a0bdc49915be2d240bd8a82838b4dc43a5801d064e18740fb81c50ebe3334668832c864f1d2c00e856b0c3a314c0fb81c50ebe2dbc1938adf01ba2f1c196c04115050c9e0be8a82830f061c0b18891030e4b8c169c43f0305061e0ac85591c8e13440cd874b003a061c001839f0e42039c1ab8867107a108c3bc877722ee0c9c5ba8adf165a1c1464c418782b21564723819b0e96058c00e861d03ee4dc40e28d870ebe0b4a0b8c447003e15bc3a588471082198c44c88370b82439c206842107fd056600e81590ec238e49e181de82b305c40cd856f0e96105c0ac909a82e30cb40b1801d02e210fc0c3875f0ec238e4a2f8f9b27862ed4092864b221200ac0ff819d08c639820c3c171066e066a0b8c32d0ade066c3a58163003a05c43af93c3024a44240158e9927d2211c41e93ab1c5639820b8c32d0336058c2b7874b16de00ac541818702e205f45a48adf08ae0e8c0a68e9901ba368ca4b8e6085a7037407b8ade82b305145b78b590996132425a8aaf16e62d940ac8f9105a5127e0158e2c829b198c2e0814c866f15bc2ae432d803a058c0cd874b0ade4cd422b93f91086211c850883d0066078424f8001066e0cb43bc449f80a62a0ca2f93c304d9066e2a9859f0336000c00e816303c6127c21f88910305066e2cf801d25c614f42cf801d02c63b6426f801d03363b62020d103060e5054020800f00da3eb20cdc1ff003a16c40cd92690e26457c06e91911b75167e2a98163003a4cd42b7862908ea00ac22b93f91086428401981e318ee39dc2238e79085210fc8c88cfa8b3b105ca06455382c600742a991471c99166e20b8fd68aa7058c99a85530ab2007421f836d187e00ac72184471cf1154e00e91471caa000439085528b331d7c9e18e2a8b274c9c889459196de517c5a0458d81f6161496f455d8e96540a2a8d10100650bee0f882fa8a871c842a843838aea0e0a24fc49f1db1138698187ab257511b623684e10eea1db45b944e188da2d243b48b4482c7156400e84e1084607d4881839119d2058c21187050a86506c7c9419381f216145d380ab0526064a24dc41d0936130a076c0ed25ed150ea0a85428ab315640fd81628ab3073c27081fb21022e1c21183518e0a0d443a1453d9db215ac76f44ed8aea15bc756449fa9ca3b7a199c61d22d908c622682310665100e24f8402803b467400e434b8a7a3b042b58ec2803b4a6c00e85b109da0d2c21181f52206069e0b590d1034d155e7db94288653078c194448183ca12022aac4170efd060e0fa81828677079419d41859f46061227aca5509e90f7635083dc88a3114462844038896100a084c6e30211065e21b8196829b111c0a642d9887e0b6218bc24b062d14ee2d485928673121c19c451d887e427a289c6db241508ae0f9822a849f160c127447d887611f227ac0fd1add130620e8e6e897f078c67a43dd8d3a1f8210cc6d904310c7e18f8a9085db314c00542cd88361e5a142cc53059907365d88a588303039c289401da65e07340cc867f03024a6c02c801d0a3a16c417682850a8612fa176cec91ab63a846638cc30e522f0a0e6c5b1039a10fc1ee41cd803a147494d82ed00b219fc0e642ed83020a160fa82848287024c0a142858b6219fc9a1915b22ea10fc1428f430bd206820c0c67f03fe0a842d88629003a147429d917509ea513c33f85b1003a147430b82ed253601640c081cd8aaa073426045559d92331c6618ecf1ab63a8420a8ed0830319fc0cd85b103fe45d40c085e90aa9060633f86170301155633f85b103fe066c0d38351084510d600384350005154e26f85690aa3039c8af454f88f646ea2a1c4231ae20692021cb4f167a1dac021453f9ee60e4433a453d8aea15bc765453b88ea32ca299cd9501ba39c2298c89d0ff62182201c127080514b60a48dfa8a5738ec2b78e3e897b039c74c4463874612f2048c4630121))) (q (ReplayFast.packedGroup 6 0x3b3a033d31500ce44220e2c0f71ffd05860738160833b039c0ce41b384f206220ced37302ad02265458088830f183479040c7818e003a066c1010199060e78b817b222635720bdc60d11da44820b0d48906aa0d8a089c11308c105360f387f282273bcc770814d0226058402c841d248229a20b0c11302423ae2089c14d022605ec20d81831dea05846b541838836174437385b7181212c42ff417b9e1e106c5d585d51dea17047db801f088e079c604940f181e54640df81d11fc24424100823f0fd6342a0b4cd0b040245e449541618e1206fc10381e7111e165430185c120ba342a0a6c14d1dc1054e2c38a74829b00ac768411388c23b848ae8e171bd63bac08987f31d71044e0158fb91da1005e0f3860d040e223c3848f2b20823cb490f93a30cbe06bc9ad8017070e45ca085c1e701bd042620c931481bf07cc52640cb8dc21b742ff40c9a65e0102031c6cb06a1010606580630082032406f92e31c0e39241d481c481bf018c06480411c0e032c72483a9003a3b7c0d485871daa037c2c88b4101c649743a68ad70f360d841ac83490f9e2db45948b35063e0582064c06301920424089810b02a5044e084843f0306042e97181098082032c2c380c90af60532064c041007e032c031801d1baa300c0a48627033a159c0d4843f25c6001c1e583a314ba2c34064805b0e921d942238de508da2d1c2e785dd0c7e4652065c0cb087e018c02081091c0e044c00383a5021605ec2b390b88217044c16980ca8213032c031810b02d204240a9c153000d05ee070803105861e6a0a9c3a50af64fec42487d10659042611a813d0e7a07f45e48c0d0866054c0f5861b0c3204243708851080a00ac65d41698196018c0208df329c216540aa4153846a04f40fe83188217032c11a813d00c601040858113000e038405a4113a5c6032a085cdf31806343c08585670226001c06d87c70061044e21f873d03fa2f247e782da8217042c1d593f8819701040d480630196044c0a98cd71daa038c92e879d0f3620543e78f3b02f6001c1d2872101060aec0b0915f0202119c04d84dd1e9e463417a833d22060a0c185821302d105ee0fe936e82a7044c02085870352018c0a98007074a2d0453a82512205054e03180410352161c0658113003a07f40d98749016a00ac53a80e31d96054c12894bc82a72d042368153155212ec267931500ad044e06580410b0e06a40318e071c1e29d41c180071702015a065c0410b0e06a403180cb200e03fc56b40cb8082018c06585870352044c76a80e30c622b5a089c0b501c636fa065c1a91c0e383c1478d0e81932d243b08e39030d018e064804102f6032c089827700c64b8c170874b003a099a161c7cf0659018e00e8e4d058636ec1d48ce719c615cc19381e100661e6c3e7806300060cb6a37937480c710cc9308062864f0ea418c80030796078c5864319887e1cf421980f517fe193412286cd230d0b0e53587cd262d09de089817b0192010400e8e2f07523aa43a5826780be5182089d1470225066e8ff8ef8822703240bd80cb008207c40cd8267003a4b8c21f8bb5003a000c089874b01c203cc02b8a3684cf0074971800302261d2c6948511027607c421f8bb5157614947aa419b83e20074971800302261d2c21f8573176a066c2b980e101e62b620cdc51102762bea089c3a50ae60384018879b0f9e4dd408081071f6636ea065c17b0ae601042c380cb01be05ec06480cb00060e9402085870ae600740cd874b04ce0384089829f1d82111c00f80310f361f3c9ba816102023be48849515083a4f0c12893611615044e07081131ab9099e072947110d240c40728030833715cc00e8ed909be03940cd4113821e4fb48f981aa819703240bd80410b0e09dc00e80cb0e9615cc2cc8b6e819715cc00e8ed91c9a137c071934124ba1c4c3cd87cf14d6099c5f88dbb0202026c078806b299e044c06583471f9d09de020858702f615cc064801d03fa06cc3a58ed909be1d2c2b980e315ae49748af879b0ece1f3c078815d020e36ea0d9c59116de0e747cd93c326225374134417b8192010400e8e0b0e9605ec0d992e3079605e41938b4883670104064817b25c607c421f8bf917ea007445e8e79066616ec8a381830b52113c3988cf30d4d05ee2c381a9003a382c3a5859116de1d7c3b08f9b27862cd45b683191c56000a064c0c9008205ec0d9823507524b8c0e2c3cb00be29720d9c56f033b189ca79417b819208d42b780410b0e053602f8a7481bf0f2c1708b408193032406f856f029905c622b8159888e007c3a5856f0365053620b859b08b230f206fc0df019215bc00e814d1c6e1d2c01584571c5a210400f8447033905362b78041003a05643a5829f038a115c4218841214220dc0a68277003e111c0b8817b0cc509de73081ff81c200c20a6c29f087e00740fe8bb516de053464384f4838b1d2c2b78149003e111c22b81b3908206760b88663106e05ee10085c12212152c20641599bee32a49fc80e11cd607f427a40df819210fc2b78041003a037c3a584571086428401981e102b1042e0fe845727f2210c06a8fbb021505665da80571505037e2b7801d01be18f461f8dd927f253cc07081e109ea0002085cc0d277a4b3206fcdf71952115c86780e129e639ac0f084f4819315bc020801d0b0e03243a58b6f0b22) (q (ReplayFast.packedGroup 6 0x15a426f83531b9a017c92e81eb24bd0d4e2b48353051e360a1a9c4df0ad20d4c18280010a861182152ce871c6506260e580cd1a5601640c483671b9906260c48e3317aa0a2c6c141898026045c6c1816b0202426478b82a482d703ac0558135031205aca7841cb819a072c787813d06f64a849f7841b262a2eac2ea85cf0b82111c00f8fb700be4a4477c8c01068e08049e8837501aa0d8a1bdc50525420dea1bad0cf26c6396c1ba8e5886f7106c98a84a727de2eac223801f2442122c055950b0856118434385dd09b64da49b380812786302c73985ad079d0dd6018889b1a150cf6230871d01ba3632184c43d0c363cbc1d741cb819a0c2419e838718ae004c222813d17be1b9c2e8845f092a072c63f8dd4839715a426f837b03950cf6184833d06ea08f4850884325420e741d593911a350eae11e90a110861e7444c850500e6004c8f6810118ae375c6ec860d08ae10642b38932867b0c24950833d070f315c68d433d870e0e741d580e3067a4efa1d5c4fd1bae376484292a500010e7e08091ec873b315c6ea43878ad2424c6eb94f303c20d94016430986120dd409e834b1b160a2e06e828a86eb15a49fc8c0521210c261ba838718fe188c00e8e5906120784956802c870f137c2b48445027a208420d86e700124b2424a8387106e151c0808d7c870f04f43ca80310066035407381e123920004957906686f73c5c41b803d0a8a0804a1a4375a54204f41a583751cb2396c842800108e240a21bac56908ae4fe442180e72142000401981e106cb4abc81440df8ace037a1b1c06b239211e491843618d1a23221acc5691de50d5603581c48697106c22185150946160c9648023069604a472f84c286a343cca8540cda01603321a5c4430b06128c44a8fdf1ead02be057949c869303748af433798fe0cda1a3c447003e129c25183da867b0404199c44306650cde2228221083a4b22110c6830ba2111490c83ed0012088429f8b7f0cea10dc99d4333a1f24842196c2232212007c22686830ba2104433a41b1888610749648c0682af160c44a414b80823afa067c49503610336a1d813d18ae055c06781cf029653a406680e7210a10e401840cd839e00ac69d8c4f1cc2004ca4a88270b6a0ca4421884121423c5c95380310076364c06a80cc865300ac7308c4f26c6301c00340cf839e53a494d802b19523a7c6fb8e6b1d7607a40678c071d6d055e19480e302ae034405a91471d79055e194914724ba4284421879b1e7600ac1f2857718f6007c75d814702ad0ca601583290296305487f8e9d210a39820a5cddd01ce052a194c02b25363a7c87f8df6864f44643ca414b829600c218fc44304910c66392879d0f36158c79d83ad211d0c26999846085c3078c0f382aa85b715bc6ab42d3861a0772059c43f0b0a03bc0598cf32562462424291ce8583079c01980178f3a005c3ca42bb8c3a07dc8ea422785ea0ca20dec5750ade3ba20b9c227203d03b60f980fb09ee525c18280ed205606f4312817302ed0a769788fc684f30f3c184873e84ef440c19093ae84e30efc1dc82ca844b0a7425b41d583aa399406d8da683ab039c13841839c9615c419781831c6906762b881831a6105a601f84608227210478b8a4727da2ecc68840df883203dc81480ab09163ffc21294a907e5033e26f8569033900fea9580cf1d7a044ca9580df019e09dc0b4803e8217103c2e08baa807f017c08588ed005600fc254827903fa07541b482bb0f2a42841698843088e007c948845507b63004112840f0572130a0eac8ed03aa11bc01a840f2142210c1538149003e2eac8cf85c10a7237da0eaca4d00560afc94881d514c10afe0a480e11cc105a613b80cf01be54ac15f8169196232b401581e71d422fec95a840f0ace4c545d584a10b9e1cd419c4169857e09dc08980cf2a5612a41608daf005e00ac88580db1d422fec3ce8447003e103c44c8bab1e96170475f81690a710b4e6d194231d3d0b0615f889101bd0afe06780df2a56044c15f82c11b5e355c161c70322150b066ab910b0f2a3c5c8d19002857f033ca95827701be044c15f8daf1aae053401742bf805632c40468ea0802f1fbc44c8f17002d07f67db8c8681eb03d427b81fc857700d415d80d71c46364a13cc1d104f10aee7118ddc84f304ec2878a4484ef54ac0678eaa83a307447d9414da6561e548ec40cf824205346b680cf029a00ac8118ed314a23bdc2e88d7b082e0f9c9a486b914a24a54a228a7c829b0534067426780263a1a067c0cf1dc907f60fe8fb2819f04846b280cf022638349f6901b0f4507f62dc87a71049074627b80f306f5033e08980df0b0a04846b2902303ce154408081111b7a03bc27b9003019d05ee305883e804b0b0415f802504bd037ea9580df1d7a037c0bd8eee8307043c632417b82f6037c09081131ada341c684841482f7037c77241579b5a0f6473541158c4608b488740df81be044c0bd802b03a24ad206fcedb0306044c26f81e700661e6c79d817b204604540ab80df000504560f38115081e4b6c286850b14662a0465e8a4c822b04545344183aa563aaa0bdc17b029a044c0bd952b1d6615a495a417baa56044c755812120463aac88587950306137c0bd8f1707a235942a087ff0402182c8878ee683073c5c6ae81830a8216ac76c41eb8f2a103c2c741d18ad2) (ReplayFast.packedGroup 6 0x182c07392ad000101ce046804300760f840e3824f003a04842208d3104c201ca127c02b1c7a374c20b824f1a62004ca5b807308a60ccca75839e849f00ac13541c7882e071c92f8bd8838f105c12781c724be4c2c5ee836f1a35071e20b925f038d093e20b857706562f749098d1b266200c4286909a80870234230824f09a200ec0218c2d1862166c13d81fd88c21344728930b108a3f444208f170b3600ac71e8c31185a105c00e8e5502b24acc6984043811a118412784d10076010c98581fd082e0f841e8859b2616210c420884521423eec78b8fd100620f9c28388010c5a0cbc61d8c372565010e01d841700560234230824f09a205141f083d1003a010405c859b21360e0c9858e9527f20784233846b08d20004421884101aa037428393511e2e2004021805904e210746968c23051509c62c5862914de1b5c37e88028087010c9b88d848087134409e841d088e3edc00f8bdb1bca129c25085d50b9e178413880ab0086089404093670d4e0a4439992371ed509ee0908e251a61093e046803b005609ec71e824f18fe3952127c02b1c7a30c46168145082e1154423884111323c5c1278d31051748ec68c929484f7160c046846100760f842ba827b0882408c1ca829b0b060a2c8bf80ab01ee0894518873f067a29e2145c46105a2000213dc5750076105c046930b108642847dd803107ce039c2ca9227000109b688181a5052609ba135d2131c79082e08880db23d907b610b81ed283619eca5d41c78292007c0e3420995d63a2a0fed22d10850766306841708aa211c44c887d10823c5c009929524761e0c9409099010a0b7410582091e3d071e9088148832f071c0d040778c3a01da066c0ab082e115461e909b1086165423390a1244e41cc13d8030811b1ef401dc03b019a54ac718849f011a065c63d8d2a832f004c00e8e35183a04f463f8e33054a3734230931b03b200b2046c03b2a56127c0468e37242638cc230833502e105de0fa842304720bb40cb830b235502d6183941508fe20e2046d52b0076127c0668e311a560164009808d1c6a307409e846102ee373474380b51c6603542218e8082ef04f460e858d0325023671b860d1a56004c60e8177054a02346e64177883a307409e84c1045e05dc6e68101277e038400041cb8de20e2a0c8c3672539063e07d93f282ff1114410841b0dce117c2e885b70542453401084ad096212cc23c86052176064421340739b1201cc6e98105277d0496029817f21dd00ee94d80cd027a402c092803a829702d49fc85711d7104de21f8447045e04b419181370eb504960a5802b024a072c74f814901a23a7434282eb031d072e0a58125039637dc9098eb7148e15c46d693f901c24f7c73541cb8296072c01581fd088e084634282fa8397052c0929213042237d475a81cb1d790846a5d81010c1a03446f9841d262a12541088ddd27be343c2758fb11bf108460f48ff10e3e37e20c7c0411d410496015858500a607f487783c101f604920a5ceb1029637c40688eaf0d0a0dd401592131d31052e01590ff1d3104960c790db024a3bf47fe403ba016033409e814b007607fe0158eb11aaa3a7c6fb81ff277e038406b8e6b176636b20ffc101021e08bc75b419f8056352c20e8d1f02ee35445238bb31a2900eea1d803a82ef48441b1869a825b15fc996403b825a015c01d801302ee067c7328ddd21ee313c21f8e87000e13c422182e2833f1a140cf81ff01c200c43ca8f170a8208040f8826b16f209b40e9828a83ff2fb421f86851bf20844020419f9be2038405a8eb282ef1a14a5c8a69083a052201dc03b025b347c69d80e106ed00ee009817703fe103c01d8ddd21ee313c0e78e87000e07b42bf822f24224e2c34d84a3025a008c0d0906f033e0b2c2ee82e709b100ee009802b007607a474e8df501c23a1c9df8eb5020208ba01dc0330f3a1e542b18f17002600ec08082d3045e0c6c6fa93ed1d690c6e9358df927da3ae2169c02b1d3a49ac75041ff86f632746508df5055634140ff41779cca3abc0f4860d06363fc20a5c13d019a402c1ad802b05a632a474f84c102ee1a140a54177995200ac74f8d551d7605dc0ec8e6a82ef32a40158e9f09823adc0a681771b590b4e169868502c50b4e1ad802b05a62e4c6a58d530c1a02320ecc41d060e52540ec408da8ae02ac04694590e260e1c7f842dba142210c16d845685a70d3c1ad417789ee03bc9bf817683b303ec2c284651bc24ed20bbc1ed20de03bc2c2949519e605dc0ec82d304261a9c14a82ca869f1614015848701564b9c1a78e9d09824b4c75a8dab1d7a15bc270434f890e1614a2b871301f2311c5d3860d1fe20d3c53085ad070f07842c280f9090e311ca7c945686f72fec22a81e9108221146268c4927fd0d6e0158e9906b61a1464b8c0706eb0104759435b9d5e00ac74c8c97180e3ab41ad81e9287639921b3c48f094216cc830410b8f3a428444c88431a16042c22a436380124a8a1a9c44308364b2420d843b088611f41f7408fa0064a8c10a808e85170e241e440df9ace3ba46e093031e2e210406f8456811f023c0a042679ace3ba41338e1083d710ec24890828313481487984af07e103360c480cd093e03340c4802b03d6315c2d0814883d70a2c6c241cb82b24fea0c4c1cb019a06240f592131c6507ae0e580cd0312))))) (q (q (q (ReplayFast.packedGroup 6 0x3e0a021c0431cd63adc75881e31821010e0098f2b0b261e8c78b90a1108200cc0f18e65065210d201fc443003a00e411a81f50846440c011839104024ebc2a084091e2e103c977402f8002010c017801d180a03b2017c043180a11d4021802f000200ec11a8ebb0a6a354c0a38eb502ee05c401f410398ae4a9c1bf8df4805f4a840818001005e35445c981150b1a067a08acd4f26e215a41478d148207000401d82352426040c9084043800200ec021801d055603b47878fb91ace28bc8508c7f27fa35a2076c535022a354a021c0010076010c0aa80ed0286103c0c18fb91aa5060e98a84471f6e000401d847505c200cc850884308ae05dc166819082ef08d429a8eb50ade00fa0a1cfb9028503b60aa804301da000401d85bd1a7635440f182db00650556021847506a64bd40a3404380860554000803b046a0b8401990a11086115c0de8687007d05661708bfa82ab010c23a92a1000200ec0ac80330062078c70f85b102aa34ea0acd0a11086115c00084ed1d6600042b48eb882ab007c136404388ea010c000803b028e0b8401990a1108611d422b834b27de34942bb8d66828f00049098d52828712a45fd40438886010c20792c90286544c2d78c7d09f60aa20a1c0012426353c0d88c571a3d010e000803b046a051c02f92a108aa210c85081430086353c92f8d1e828f2f54000932f08aa210c850814383aa00c209bc201202d0046222862324321744008803d040244c2005c58501f21d1c24380ab0316479c1c681428003002c000841708aa210c7dd87f3026e0784a06413785c21fca089c11b026a4644075830b085e425a081c1f70047187401181dd23a63d62046c61d019a07d421793dd29f203bc9bf808c81db111c066c423220608e41c891aa805f16c400f8fb704d9002e000800b005e00ac11a801d0fe6078c0768d3d008f0aeca0d402f801600040158417003a00bc3f981e3008e39dc92b82ee808f078c0f0802b046a105c00e845502aa210c42385952142316441e80310e261cf406a8c550e5209d42119103000e3e6c7c181a702ee1d2ca218047008a19b45428a6e805f0004005802e811b07d42119103235a06948618391076100be015841708aa2fec0aa8843108a078c2ca90a11fa200c491381e10a66470c0a3400b8002002c11a8417003a2fec0aa81e10b2a0eca005c02f000218a423a801d1f6e111c04687f303c604dc0058103019a189a081c1e1087e105c2c284552136210c2338c590f3e2e0c933843729f103362aa8a470b2a0bbc11c84f71b3d002e0058006811b00bc0008235082e11545fd884303c2078c62c873d0e52056497a8006805f000411a801d005e02343f981e103c60334076c41708aa4a54420823729a903366a3861d23a9023620b845514a22fec0aa884303c616548508031282a35040668d22805f484c0008235082e00bc02f841d0a3d00be017862908ea08aa017c01f1f6e000411a862908ea00bc02f92912426105c5fd909b03c6189c233800724be291c6cc83fb04dd00be909801f088e3edc0008de5083a175498a84a7005e02348d0862908ea08a4858408d882e007467d90d6805f105c22a8bfb03c6001c0ac802e80e72284011800908864b2490a80f106023404261404382623be2000c03b07c202340398001082e03b40c184550242010c3f981d9005a52e4089810281db00ec04680730002010c20b9023033a195c0fe845510823c5c0768013252a48ec84c9281035a0b741c287e281db105c22a884102aa04841e8813d171a040c3f9802d0c5a2e940768d1083fb0f842308417065e30ec61b8e590ade114ca03859a833b118420b868708aa2fec4218841108a07848508f171fa200c406a819d005a4d4454186d703fa1e0c95941fd8242040c3a58d36833b0f840f081550b2a0cbc8b39294800300ec0468073033a010c2788121082e1fcc22a8843214200c400081d92972035c9528d1083b304845ec8bdd1c4a346a0cec03b00e602340ce812118fe00ac20b8d2d1846307c7128bfa833b010c2c084f1011a00ec0398417033a426c22a84671086428401880d50a5e2254575812c8307375c0c18e588003000401680e11bad0676090802b1c8234b40ec8e4282db16142974073811a01cc021803b082e06740b68455213605545fd884308ce16540f090a11bb600c400080e101b60744687416d882e11544228fd110823c5c42190a102aa165484d8467087e02e45fd803103c2376c00080db03fa499c7d9816d20e507f66888bb72565067604680730056010c01d8417033a38fc0fe814927c615c4421859b214207840188c5901c21cf400041fd8056105c07c88911b0a118429581fc833b023403980430076067402f8ef9003e111c1f0846100822f6c04a82f307b506760468073003a067472d80430076105c07c88911b1e11842b781fd8b364fe484d815503c2036c233859529a600020cec08d00e6010c01d841707c203e444884610082115484d815502b2210c23385951b1642840188033268e036c0f0835e80e701cc021808d0076067497a802b082e052469694b70545071e21f812d045e121c1044073808601cc01d419d84ea010a039c43f082e3cc4233909a8087023402180730076071c6e98e51033a07f409041c7882e13341e8925f0b364c2c6ea81e110864284330823d0062) (ReplayFast.packedGroup 6 0x44f2202c71f0e4a09b2201c699294d0ffe02a800287f707a41e443f1814607cc9c9817287df036c0c843ed82ee184c0e44287850e083a1e2c4f701e601ac2dc8a2920760f1403c42558c46098412a80ff210e28b203ac19100ea08a21f2cfb302020b4400c87d707b50f7623f873487b72ecc00143c998ea000a1dfd1f1028d0dee082837a8773067c10386271195023e04794c2876703840f4871f1fed0ec60f894d704210e2e16891f102fd092601c9103076a08042ca87b084433414110403f8c3a092401f83ae84430e2c05ac0b50b4a50520c4c6e30311022e63f8220810b0214045437d985e0df2089cba3022508466178210875f07d47d5412591160492199cc7f0665032629b80c8830b18d40c243ad8d460f721d5c4f908050e7e27f868a81cb0394216434d883e0d321cec68307d905be225816e872b0334a7c9094871700b4019438981ce000a19ac5951ff25054001432781ba0c9c953432f840207a446542c1865e0cd415182c104e10e1e06e819086fb18740f88f59238e0df21c2c79f106102860808fb301410e0e050824e86ff07a401b437b821e057a000c001093105e6000817886ef00045ca43758002296a1b7c0011a510d9e00091ae86cb00049704363800233921afc0011dc50d6e0008bc686b3000466f435380023342001c00100050d3e0008cd4867b000466943358002333a197c00119950cae0008cb286530004705431b800233aa185c00119c50c1e0008b9c8603000467042fb80022fca179c00117ed0b9e0008ce685c7000466b42dd80022fe216dc001173d0b4e000857c85a3000476242cd80023b7215fc0011dc90aae0008e088553000472542a7800238ba152c0011c990a8e0008e46851f0004614428b8002309213dc001185509c60008ed684df0004666426d80023b6a135c0011da9099e0008ee0849f000470342398002322211bc001191908ae0008ea68453000474b420b80023a8a104c0011d4907fe0008eaa83fb00046f741f7800235320eec001191507660008c8e83ab000475441c980023b7a0dec0011db106de0008ee6834f0004724419f800237420cec0011c19064e0008e04832300046d241838002345a0bfc0011b7105de0008dba82e300045e2415f800236da0acc0011b6905560008dbc829700046d841498002361a0a3c0011d8d050e0008ec2822b0004760410b800238ea081c001196903b60008ec881bf00046b140b380023482054c0011abd02360008d5c811300045cd408780022e62021c0011ab100ee0008d60805f00046b2402b800234ba013c10523d9005e83685610abe13e427d818880230804a3d4001aa56000401d802b005e08d40088c851902442c3ce8795102a3c5c021802700b2352c00b85411d3e080480f90151cc20bd4750838309023a640c982be808700ac0764027805e000401d802b0022442c3cd87cf0f3a1fbc0f382350896010c74f94a1081e021c02f81491d4215ec1d4924d04860804013815f009d021e0e48c871906049c7508fb51d32379c0544043a2164284421879d1132158c0f3802b0c1a1e1c08592bf08ae081435981030cba1d9475040118086000401d802f22161e548508f171086021c04480df222600440594089811231fc0594089a216428442187951e2e1e7444c856303ce00ac3068787257e444c22b810b0d66347c2b382050206315c251865d2066353a043c02f000200ec88587951e2e010c08a808700220232043c001007600bc0448086822b022488587951e2e31fc6aa90990a82160c2518bd5020208047ef855f26f63c22044d10b0f2a3c5c88980890119042e0f3878722161e742b192bf0d6622643f7802b1a1608fc0e0810281132e440d84043805e000401d81e70086484c0448bfa820749fc9ac4043805e183432b8001007618a411a910b03ce2fec95a8ff10f3a042c207889904022eac74285c10cba1d9402140ed9d364bcc75040df9a3e0a9c6a840b39bee315c0ff401198fe0042046cd5125e6355a044c40f26f2021e75b92f31d7d010e3438168805f000401d802b005e010c74e85b71a0650540ac4043808616f40008043005600bc64385b1010e09d404482ef02920afc0a5408985de0232043c5b10056000401d823500b207d4211910305de398475081a703c606da021d32f000200ec015802f1d32315c0a48043010e3a6c2b493f9097a037473085bf1b45010e015801d1d3e352c0218592810f00bc00085b100563a6462b81491d4215d49fc922722fe149a021c5751d4100fe27e820e805f000401d8235005e00e402c803f00863ee40768089007211d404380b319f2099c0bf8eec816711d462b80b329e6115c9fc81e10c4e210406e8f170a820804a5e8dc7179e05fa059c1bd06b1021e044801300723cac3d190a100660784043826706ca037a043cc57010e189a044c0b303c2106c22192c9007208d4a4a85b701120fca076c2e100661e548508f171086444c2a0820101663ee407684450ba251ea076ceed26c63bc2059c0330f2a3c5c889847506a631fc23a8eed18ae0d2c70c404380861e8c78b90a1108200cc25480b302ee115a059d495194611d408180b51d5d010e29a91130a8216ac75d403f88ea4a8499a803f003a004c01c80430a0a03b47358ca91d6e07fc10580b31b5903b60098f2b0b261e8c850803303c6)) (q (ReplayFast.packedGroup 6 0x14b20c6c1010335050e12781c91cd2050a0c5c1e3269505eea48822882f308aca2081d482e7122c2c180ab25ce50b420f81cb197e134c252848b015650b42c192e7289e112420f92212a16136c21490f30bd60c0c3a881ba82d707bc72b414d846a28f420f8683117243cc89f8c18828347c40a44137aa560042091c4e501c615e438e915e8117015c198405b8afe07aa02ac07f0532000a00cc3f10006036c0f281370901004600c8c7f00220154055803904120094009805b03224a6c1538059221644140b5405b829a045c00194590415004600c8c7f00aa006401c801d0026016c811800b00220d6466d82cd04e2045c0bf807b82d6047408c849c8023015401c801d00b6408c005801900ea01ec1bb8011034e0cf40af910b03ce10742e880dd0f3a1e6c13385631e761c7489391330a32232c23483e304060864533401180b6015401c801d2046002c00c807500f6004c22281170292079c46585d1002101ee13582a30586056203ad02302d604042a881670059016e009801d07a2015400c8445007208d41b9836d06b20b3434185d1066e0e740bf817b16fd015600c8c7f00aa07f4104810f277e424c07080d70416000c5d9819080ab006402a841d003a004c02d8c7f0599016e00e82ab0072184c026817f00b609c202ac019083a006463f807500aa00e402b813b06f610d203ac05500321a6c1bd807500f606340cf407b80321a6c1bd80390276121c02b9219225e002403d80fd0796105a03dcb7b00f601fc0af8155029212e412b842c80eb3e8400c40558032107400e8039003201d4220844525920a2402a84fd094635249c588a10cde00842b2813301160c6c140826f0dee2fd2045d44f00d608ec16591fb052d015601c801900ea0154001836706fe1e742b1808b02460bcc17d8193033e293c0b9948882470d9c1bf87951e2e4fb4208408b888a4b2411a82810115015600c8445259200e461a82c90246022c0cf81e71196080402a4123803a00e400c807508821114164820f186a048c01c801900ea015c90c84110352161c010810f148605041cb92bc82471114964808a80eb107402dc0f309ee16e45bb8fb3090e11149648289080e10c48fd812d17c20ba48c94025803a08aa00cc025003a006429a80390452016c05580750882082c34182a700b2079c88588cb0f2a1e6c31182011e2e3cec0ff90450202048c8bf85830536062c07b92832029048e104836506ae0ffc0c840758d06419202dc01903fa009400e85350d060a9c0ff81e70dee01d41058fb3176600f6080820d0005006600c801d00720b4402d83730216079c88580590f3a1e540098563102a3c5c0768fef022a44cc2ca803d282a080480a82270005016e00c8103004a007416888890a5a1a0c08581e722161e743f7881501da4934100901505ea016c20a80b50005016e07094fc8033016c012801d0cae1a0c811812322fe3fbc2098179003209c40bf80dd061d05e6147828b054605241a292a682e70f8c18c412380720094341805b003a408c32b800b082605e400c8271057e0b342b584df0a8605cc001401980320f440f3910b25b61e047e387950d72165c101882f02460b5495c92c108b63ebc10c88831fe21ffc37c887882f3009400e8683204600e40058145051e0a2c23082a3149e05cc1c440e98882099202dc0250cae1a0c07484490cae009400e868301d200e402d821d088209cc0bc421d87ca13c42bf8413258e1e54411803303c2503401640e98072016c07481a90b0e104c53185fb0bee178c2f68a4914ee29cc53886ad05be50dc45140e98072016c00c848701d2114c052d1e7014a35fa106c0e1277d06360f3855082d33d440a54025803a00920a9c0e30419021605280ad23f6087488d4025a536054c01c8059010a160c1678fef088205a401c82a1079e1b4c01282ae82d303dc1508b970319021601c929b02a6016405581690016095411c822b046e0a9c114820b2216079c512871d0f2a29344658a811e2e4d5c1019045010a297212ad29b0072054c02c800b02d2095400183cf051a0b3413882a905c25392146c003080a2a0212ad29b02a605a40b9c0f70072016400580ab104a028ca428b9708ce05cc166824d04e205fc2b5882882e709540f081e7272609ec0b94255a87a0fa20a9c15325360a34220803904e6016c0bcc3cb02f20952139d44f04e60d6466d82ab08aa0e2a139c27303ce0a7420ac4150a5909cea278273033e09ec151810b08aa1142146c153253611242bf84f1201a513c150845905190f9615582a907ca0e2a22cc0fd067204fc39a4153a53600e402d828d01d206a40a940e9890e03a2146c03900b60f2c0bc8a5c81d3141401c8311053203d407e813b06f601fc51f8a3901221af452080e90519115e1b9824d117d1156227823a88a70dec1b791ec831b513c00e80ab01ee0894a2c86a708820a6a094c23506da03dc1e080a319da06340948efc88a305242308cb9211a0362049d2e5012604e2227c48d0e4e0f3c369443987a2248a164c0f116ee10dca6785b902821e9c1648095044a153c82c44358b0e06a4521442d8ae60ea457844278e3a07fa20dc86303fd0cde66d88bf066e09320a7c14f184107960f28bd2882f05e451d4415822a1bdc076441184d6069c37b826687070e84392833e86f70dec1c1440d9e7a) (q (ReplayFast.packedGroup 6 0x1e6145828f0441009e009806d00d200e408584570a5a01e49df802702023ecc0a540798a5a038406b8169000501ae2bf8487001a13c40d888950d3604cc035406d80da003c10381e7119501de01a8f13257d01b6034800f22261e8c8508cdb06b200cc05a82e080d301dc034800f00263c64151800f00f201dc0098f190c1a01a40148db300da052203cc07700d2003c009952b1e320a9a03bc35919b601a4014944f0552003c32b8039040e232c0f082e126fa505424991d480d301a4138807703260dcc805820a80ef003c03480290072402c138860d289e0d4c11a813d0416110445f8b8b081e0454251938b063e102c2e786a7091a1bb426b826d23f639b41d9800280db53bc7fc800280d300a401c8069289e336c1ac806d0556038c9df8101020a05fc9d9830d00ee0d441154077917e0ccc126406d86b2336c014803922fe05fc95387951e2e1504100806d045606c422b406da89e0732034c23500da0db41b980290b06003c30680ab289e45fc03c848b25ce01a43ca8f170a82080403b832705ea2eb203bc37300ed01a611a836d006201a40004079805245fc007819109ca4a9c3ca8509036208a203bc35b039a0642036c06d2876054c07f808a80db003c01494ef210a000a035c4a30816466c8fd949c80b7079c39282030a3211a41f1846b0c6e44cc308860f00232014169400f805200e409b836309c6003c008805b037a121c278857f00da051c0358413065201346ce90a108ae0d7c88582a480db00a409b805b037a15fc24382e70616128c096822f0736107420591fb09a501ae0a28029026e016c0de857f090e003c0088039028e47c40bb9083084a10fc5c5821c80b7003c008813709c60d8c014853700d6497407187950f323c5c4178fd100b6051c209904527c24c9466c810d21be30849fa933d013e06bc8fb405b805204dc009806b24ba01b41af921100121e6c3e7879d102a016c00181e900ee05dc27e80e5036d01de071802680b704dc035806d06be00a420e830b00e6016c0bb406d805204dc20e938b0072463c13b406b801e004409b84e306160d8c014832922fe05dc08b81b1028d003e0148137289e138c1b185370916003c19482271cea45fc2c180ab07a606f40bb84e5254e03749df87952142040478b87ff009a3c74305840f040244ac1f984db20da1bb42d18f6503bd003e09b800f02ee01ac0de8fb9077d01ae09b800f02ee47c40a392a106be016e09181b6801f04dc014805b037a49743ca8f170f3a205407184fd00d600e49df810101a6533c17a800300da0a9400782e107060952036c137091600a4a2782e729de000c24481cd065e0d7a02ad06121910136009878f0f464332007d1030642003c0dc8232805301b401480552a56013498181111d1e1e8c9df820b1f76000406b9415032616549dd9484809b0154026802900da54ac32b803902b205c41ad80792126440c21181f51a1e08041c885410f464284018800126fa028c77e82ba80ab434c0368029009a195c01c848700ee01e498187a3214242b402a82f500f6000c14c81f3283603f41b5831703ad01ee06d803080f300a4009804d032205fc78c814906e650ec2294077890e1874881842303ea08041c8827f05ea15043d190a1215a01541ad803101aa0e54a2c941b036a47ea02ac11109d6030405e806101aa036c02a406d80ee1e8c850806d04d600a40af8013009a195c01c8079034e3c645fe82cd008f011c0014079890e0b8c1a78079042608548fd8cff064901e6171834f2192440c31282cd23b200c400180d507ba360203bc06d04d6121c014804d0a82444c84c8201034e0dec86480f90b0a311a036c02902be013495387951e2e15048898201034e43245d6860b05ea0c9a014c029000603c49528305086e4f6c956810103c21542014c02900da09ac02680e700621e5478b85410402440c84282cc80db00e40364029807200a4036d2d303a100a60268657007201b4137835300d600a405585a101d6082c8e4807920e60a4c23d807704e20dcc16040779f5a440c0fa83b5235a065c03b824b036500a6036801303264fb408787a30f4a42847e8820d000600cc0f0882501364e24014406da12601b400180e700621e6c79d8357033a013407393bf020200c43ca8f1722261e6c79d835708c2150481886570b4203ac09a81ff0ec20dcc21c82bf0cb21a1456f406da12601347a88167077101a624580ab038a07bc07b822500da01a404090611cda0a44146404d826e01340de8137014a00e40e481d500f60ca405083ed277e2ecc070800280f7121c2c280f90016515c875805906e60d7c39e80cc80eb1cf419c404d814a04dc00981c903aa0134747832902ee01d403d82a50d0a01040db407b9d1e05dc009804d06520b9c1858039046a0164124807b028d01d61af837300e9092620982350491045e95387991fa21e5478b932523e2346466c40a5826e004c0528297022e072214bc13721a606f2052c03902ee0a5c24585a1014a06f214bc0130b4207240268328851b471c16542898ac63372140c4771d2509ce16c918684af004488982a684ab04dc889835e8117000c39285050072022a11dc5850701089e0a381c906160d2a008c01103a9086634b83ac8407039c89d41eb86be0a7c16841cba7be000a0ddc37f1e7a0f620cdc329053e) (ReplayFast.packedGroup 6 0x1240fe804f03224dc400181e300a600dc3cd8f3b008a03041054045809207f49b8800300a603bc02240538166039c448820a809f013c029820b00621e6c79d807b000603061ab81fe810707640ee804d016501ee024948503f9014e02481fd009e076402980f9008b0014153800303c60114059405381f61cf484a82ec809f07640ee80d501ba036c10580830005012600282a70036035c0638190800b07640598049000a07f414f80d1045208ac22380650422082a002c04f032201240598053019e08ac30680c5000607a406d807b0f2a03043dd80b3174a389c00288d50452063488e40c58092033c11580b300a6013c0c881dd07820f0c10480c50e8e082a062c4eb0c1a02cc06e92a70f2a14240bd80c4819f451c059404f809202cc02780cda28e08aa063c0e301c2082c2198002809f02cc068804f03f90306a568208809f076405980530225012694d81d4803707640ee80b30036079c026822a806b4544115401b803608ac01a879d0fde013c8a88240803718a401a879d0fde158c3ca8145046a017c059804900360754907860d0b2a505400183a102f241fc25f820b040206fc03c929103460644114829323c603048df8208809f0ea40ff401b8166051402f804903b20774226919f045a013c004801b25ca447a060c1d903ba02cc62d90b30412389c0c8400d801a0c1a05ec00d05b502ce00681f6815f003468840ad801a060a054c00d1a4d02960068d1a8147003406f40a1801a347204fc00d0165026600680a8811300340444087801a021a021c00d008500ee006803a805f0034017402b801a00aa041c43f0e7a0bbc84a8245016d011688181f5019a0114514407f855615b4166407981e60f14516406d8276035c08380fd144d0196282814500d101460bb829f0295012e282814500d249743cd87cf0f2a20dc3dd804b046a01b4028807906be01940bf9013057e0bd4041816b000501e60a2829f05a24fbc08480cf05990196282814500d2012c11a806500d90146282814500d2012c11a806d02020144a5d82d1053e01961af8065011a0b32028c1012976085c0a2806900a20b4414f835f089a430402781ef04ba0da2028c14500d2012c068806501a204040a2804b00d208d4036848b027a085c03f800303de4304173807300f2112c04c82ff2152014414880ad245101fe0a2806906221c9407f807f074a0f3c5698a3504b2060203fc145062203fc392810124ba07a43cd807f1e7605448a7815480ff4e7c10b833f06860bd4141906b00fe01cc00493f0811b3e8c10b8099289e11740ca830d029901e60f7821702d6076c17390ae80cb49743cd8f3b0f9e1e543dd856d0a9a2ee435a807906be4d3400193df02ee394c5c7810700ca0574239881705f101e692e879b1e76153438c80030e4a0d5c15f406d83fa08ac153806d0882034492e81d50f360bf479d84dd14a607fa034c04b00f24cbc0ec404b809601a4090808d013e0cac081804c813f104c071925d23be1e642ca8fd1055a3362046c2dd17ea0132045cfb700f307d45e5804c809701a4090842300be484c00f8447018e012a034c06900f2451c03680310f2a20dc10b82ab24261074166856d00cd01e60348079003a113415582d124ba1e54417814e80f301e48a382d080f30a7c8a3835e80d301b4034879b006101b607381cb02a501a679d83d100da01a49ef800300f201cc1bf934d0f2a51cc194407987c218a42208f3b00da01a49ef80030e4a0bf426e81a90a2d01b61f08629088201e417e84dd0116294c196806c81174d3c7d094b480f34d3c2078413258a066c03bc0d1028d01a679d83d100d201cc03b8329030e08f203bd34d00f101ce12780d1039101a6034934f18f6091a034c2171f4201a4036d1410a5901a63118f3b269a53fc001404d8b620b9201ec1e700ed00e6006808c805313ec383820e80430ae416280210935009e06c81b6802702bc1be400fa44e0c8c7d6400d8026003400786570052009c0e3843f0afe121c6398d3f2106035401887951e2e444c0858141033d009e009804d001a003c32b8039004e0a8a009c013009a00340078657005208d409e8069038e06c420e819323de0564039803d066501a6026800d00724cbc03481151716082a034c00d046a04f4014944f007210fc2bf848718e6420c74582c70e623eb41d8404d801a0134036808a809b013400691a9009a01a4014917f06b602ac2c185050f46428401881290001022e0348d0f009a00347a8800301ce00c43ca8f17235101a695387951e2e1504100804d234e0032026c069027a004c006802905160a3c0458149254e03743ca90a123da3c5c082819f009a103c8b882570362030a045c069001a00a48bf819f00db49743ca8f1722a21502034c00d001e195c01c8235004f081c46581e3008d0036006806d00d200a401c82a9004e434c115402799b62e2c45f82d1081e01aa006c02900d215fc243800f0c1a01b40068027054e022c3ca8f172132040404f8fb3032204140fe80ab18e6515c26d94130d1e41b204fc029001e183401382370472103c682408b806607a403cd43b0005009e2bf848709e210ec8788f531d16165406a80fd0e2600c400182890f390036007806d027a01a4006840f269e09ec03c400d801e00a4034857f090e01b409e8039001a01ac0138b8b0826)))) (q (q (ReplayFast.packedGroup 6 0x1834009910b03ce3fc43ce879520621c8c38b85631132448421c863310fa0f5c1ea80870f15004e05180110026006492e80b3013e00c407380dd00060d5405640198f3a1e6c2b188991e7600bc431926b295643a406e800303c20804a5e80ac802700ac3068439206249749a7925308c20dcc054401180764cbc05980110076004c342802b005e0f1c023401387c200ec0088537008200ba008c099007600440518001013e004c99780b2802749743cc8f491fa21e5441780e3002a104c99293f51842475c1fe809d0d7222742e1885c802302640218443083a463c011400f84b63ce2000c011000600040078013208602b406e80310f323d2400c8043011206c200cc0b32246119ca4240138002003c0088003208602b4044834b0086004c0b980a280270374018879509ca02f4284828500750046000801300224cbc01d40138002004401d801d01660eec000861d0b06022405e81f1238e2e2c45f8043081e110c251802100250046000800f01ce022404380bd001a051429b872506fe1e743cc879b0ac61fbc40a8f491e7645fc05684e50376146401e82f7004a02cc1b9846b08d200aca20805b01460f9c00c8597002100960008025201600aa01ec0e706fe1e6c79d872509ca146423380ab0f2a1eec3ce881503d20d0405f828300c201f2012c00f01ce0dfc3ce85630f363cec20f8160802f13941a4400f800200e4000838f007639d4059837320c90006012800f002e52bc01e800122ee108a01ec121045607fc0ea82a703ce00a638e860d1fe1009600b94af0b06000436f8025024e112c9f7803d0d3e13ec01487070eaa46149eb8687014e42a415b85d907d500f600b800122ee1b7c0128048801f000436f844b001e00f4278929d0e0e10ec278844b253a00941d584831d1609cc1fa818f218900f6000800f002e45dc36f8025024e52bc01e80498eb60e648839066807b0a8c0de841f0dbe1d2422584fb0e0e1d548c2868704e218340f3910b0f3a158c44c920f106a19742ca82010b82180c2ff82f10cc9003e0008017024e003c00f8ca50eb613ec0ab400f801e00f4a5782a2807b13c42c08fe3092a52bc08582a70242030c024400f802e00048bb803d001d012621f8385255500f62c084f1046a00043a4801704ea04840ff81d5045618340f3910b1fe21e74389871f1132000c2e38834801f08d493a820a8003005c2c1916509f60094093948b075652bc00086871f5a0b92000c1270b06157c8b2906d291652bc1d58025000213ec21b8189001e0a9a000c017024e160c2af916509f610dc836948b295e0eac012800103120754007c03d024100060008cc10b06459427d81270abe0eac8368025031252bc007858322ca049c8368025086e522c01ec4f322f9003e090820b03fe08ac38e803c800333042c1916509f6049c2af83ab20da00940c4831d291652bc2258001001e04841c3820a804b005c09382bd0d46056c3ad8cc104de160c1ba916520da10dc012403f88264aaa012c017089609fc185817104de097c00f832b254e1e542849239007e336a00bc22d27ee3fac31a8fa3004a002400b84fd04323f940ba817d00d1005e81081f30c6a049c8358fa3004a112c44b8583002d009603d923d0102137427e801d0242064401282a70416442c06e80490f36119c79d84270a31020600e807b089603a203dd23d024e13c40cc8fe31b36048403d81dd000a12bc259835c80f718d4093858329160eac22584f10906413482d86c7260901a645c834c80bf21b42a24053828615b40cd402384ee07d40118408805b079c01692a5015d013e7148bb8808b3edc081403581e6414200dc1fd0036497401b820a8037001423381fd0f363cec00d8229090e02cc1058bb92426082200dc1fd000a00d4027804503aa02cc14f82a703ce121c00d822a806b038c01a404f809e014c153404f8f363cec0278003000a119c11a805f03e628a407e80f10416064492a922503fd014e0fe80450166014c0ea404f83fa01140ea80b3009e0a9c029c0d10199013e0fe8045000a020c0c5879d0ac605e401a4045804a02cca0c929b045a013c0ff4037890e001201ac4870415006e034820a800b02cc00282a7008a082401a81fd00be006c06a80d7109e064201ac0450412001415380b3006a1e7488580370456000c9b8827503224a9c1054035800a0a9c0ff80350fde047c001805303ce01ec1154053800a0a9c01a81ff0fde047c89b8002806f078c01b8bfd00a60642024c1ff000a0a9c012910b0f3a1fbc01a80b303ca50640014035800a00d4100804903aa07fc80f804f854e442c3ce88150006405417a848101820fba024c005054e00d4885879d0ac6079c30686570c520804022820903fe1a1c93591270006082c9bd81f3085629340c7805e808b001415380450456442c3cd8f3b009e03140248005054e006c0fe822b018e000c2c282a70456442c3ce88150ac6079c05980f90156527c040871305064afc1a0902f03a9031e00282a7003607f42c2910b0f3a158c05994170e264afca0c81d4818b064406b80db03fa5214001404f809e030606081fd01c603841ed820a818302cc02985bf0005013e00282a7008a08ac885879b1e761e742b180b3003607f408d804f28f203bc2c280090a5e422438992bf03a9013e11580498836082a022c005054e) (q (ReplayFast.packedGroup 6 0x16e0c28006809f0a7c0764035800e00d434186850352161c02b802509be013c0ce819b06520aac20e931510761d2c306849525f6280c02f404f800e00d43418685004a015c02d858700ce013c6f2841d08ce41c2033c00700ae0164014829f00cd00d601a826b049e099c92e80e30f363cec034801d059a1c74529842107f63fc2034c00704ce08d409e814300ae379420e9315094e01042ea85af00ba004a01ac0070046016c2c38235027a00d463d8de5083a4c5425385d500ba1d7c16586f109b6119c236826d009e067202ec007046a04f415a821f0aad00d600381a900ba09b40ce80ed09be0a7c01a405d8046016c0d48587046a04f4064805d08da4c447cd840320721bfc02482c50d92135202ec0070192008c11a813d0dda01a47b9805d0eb21d74024812f0d4a01c202ecb211ee61bc401186a10a021c1c01c8f69095601b40038017033608d403580d100b901b60038707046a04f422690e50ea6174c017406b800e107c2f3801b21ca014c0cd40698dda161c06481a904f2131202dc007042e016a030c0d1057d016e0d4805b0d061a1402b8061036e06f4194835f09be1c749a0406786be010c194406180b61a0c3428007053e0182012c02504e101860038045046a04f4033800700b2066a02dc007004601a403584bb00b6133c98a819b028600a403080c9053e010c00b406b8352161c988846d1f361bfc00e873f079e1b2436581f880d306a4136819d04ce137c0348035836e007415f80e3006901a60038235027a0a7c0768067a212379409785d523f50186003819b01da032402c405d800e4c540d48587037a0ca41af830106c607240db871d16362d0c5b08b51028e0e9c1bc83f9092e1f9c5b481ad0bd22c2202dc007098e12ec1cf8023046a04f422686ed20b2012433c8753010901660038077002d015e00380730599014e003801701a245040a34049800e1a9c82c85cd21c9011e0038271002e0aac166807f083a497443880668087001c07184df0ada44ec001925d0f2a051c463860b26a500f60038ef90286066c014801700a6137c071913b1ea2000a01dc065002d00e6003812b280500d689d83c8805f001c8598664805b066c015c0650053001c0de829f02290096003819301a206f2011c007008a0a7c16b82e68033011414f82e6802f07ac0034013819639f2008c44105f9003610b80068017001c098844b21d9001e0058007007200342bf8010801b0034a77800a8023005c00580110892001c01c84f10ac2156c04a800d01fa000402b809f015a04e406b838d146e28c4516876d005d00360058011003a00ec00980b3001a00ac0f3800100ae005c04f8007007213c4224800301c20e8403c83cb145a099429180930ac1005e0058011005e1d4400e803b0002027c04480bd002602cc006802b0752442c0f3879d0fde090c0df82a1289e1a9c58f86d28027002c008800709de00e2006c00b00222e2c63f8042801700340118007007216140098089017a03e400581fb02c6462413181a08027001c01c802300b2002a006c023002e028c04c8007007200ec306801301660f441b9802b2216079c7f887950e262e9405680ef02da021c00b80a30076026400980b307a2008c1b9802b22161e54274860d0ffe139c0f3879d0ac6483c2cb800d1fe21acc43c8883174a02b43f780190f323d2444c80070072022405e84672246010c2e484851a160804a4a83ad1bc1004e00b80a30076183401180070072009400181e9005e1c7c7fb80db002500960038039004610ec04480bd0475008e0038039004600ac0148003004a023c05640258052000c05880248053026401480ad013e041c07093170f361f3c0d5802e8053001c01c809f002e028c0708057013229840798761146e1d2c017402380ae027c0038039046a008c00183a101c200d404f8023000602640f1934b0f361f3c0568a6b005d008e011803b26e2009602b809f0132001c01c806d0159008e00b80a3013e183404c910b0f2a478c05681e7046a015c00380390046000c1d080e100f1008e00380f50071005e00e803b253600ac885879d102a1fbc2b181e7005e001c01c8089017a02d4001871f0746079431c8243040216540df901503460bd4141833a80271e840564007805e008c0568013013e000404c856b000e007401d871d002d008e009809f0046168405940238026027c003801d0076008c416903122160dcc0154023800e00741508013013e141404480bd0156113c839836108ce046408e9123093a010a009c0130af2001c00e803b0e3a038c37b915f0056139463a80ac8027004c003801d0a0a0f3c0a2803b005601741e58a5e80274a6c00340118022001c01c808921a602cc45f8b8b081e01ac02140118146001c00080570072004401d802b03ce442c3ce8563241e16543f7857f007600ac30681e71fe21c4c000809f090e0ce42978e8b00060354215907f074212fc10081bf0346077c14183cc802300ac000809f087e15fc03a848700060acc1e58e8b03c62b42003c02f002602640518011210a1c740118013004a001c92e80e30af21e743cd915f0ac63cec26e84e5289a48740168467012e302405940078002001ca1d80a4804b028c014801080470044051910b0f3a079c3068563066a18ca00cc205038208fa003c00700020282009c0a30022) (ReplayFast.packedGroup 5 0x10f418491850b5e123c143864b04ba5002009c00701ae034432b801300960092009c0111f72003a008c00701a208d409e80090022463c166817f262e1e5441b82bf0e9615cc2a4400f800e195c0688235027a003c00b80d7002600440a193170f2a1eec5c48b8e8027001c32b8013005203442de80168027001c32b80d1007500460039213000e006c005819b00a6548c015400b8d06001c0118235027a088c0058623046243942e9816e8017001c0e98223002209a40f086f12426008c11a813d003a14dc0048013003600cc3ca8799105e3f447a4800b081e4d3c1f392db055605fc16885950d72035c00a93250c0202742e0840100963882005c00703a6088c008826903c2006c019879b1e761e647a486f1056a0ae49098235027a008c00e80090c0e30642ca83e7049a52d4209814b0a5a036408a857f08da00b43a8800a8027001c2258013197e422a009c2b505721d44a27814c8023001c1de844b00b609640048370801f001c0048050801b0ae49044009800e22a40088009001a003c3428020801f0024006800f002208d409e80130043005c01081472282434c00d4021800e0024006819b053e0162009c00705d616f4020400f800e013c0db400d800e002400c8011046a04f42238cf31bca10742ea805d004200340178685016e004a006c007001a4a4411a813d1bca175400f844700ba126c378921300121d7c010841d0b9e004467980190072004c0078259006900e60038009001a4a4412e8235027a37942ea801f088e017424d801119e6006401ac235027a0a5402a400f9ce611b4290800e805f001c0ce8061036d00260038c7b0011002e86285df22290026003801109ee0bf4003800904461a0c226842b07be19e2004c00704461a0c0b28011003a113427b8235027a04c4005857f204a0a0401a8315114e1d44024801b0012199437780670e8a0984860852904b200b6988802d0ee61dbc5a2402d968e1dd45b84011800e00bc27e802d003a004401ac08d000d00b6003802f242600a401680072426005c0cd80e301a2014c92e81b700361e6c38e85791e76146c2338c08805b001c0179213005900be003805f005e1a1403480c904da01940ce402f800e017c00c8035035208d409e8057004a137c0358003076e0ef4023803d005e00e42ea8de48073001c02b819b01a2010a017c007005e0b2c859842f00de0ac401c40198032001a01ec0070352009402b84df00d6000c1de8235027a086c1288253007a008c8594047800e08d409e8017008e111c00f821b093501ae073913b0a860afa02fc007006a1a0c02f887480cf03b48a082be80bf3dcc02d82591cad))) (q (ReplayFast.packedGroup 4 0x1e643cd8469102a20bc7e887cf19b24c9401f81bf0386070404e86db0626068c00182830742078c1a188130c56142c463853120ad00360098023001a003c071925d0f2a1e644178fd12a56006c004841323be4fd466c9325184218a42e240198026007400480248027004c0158001003254ac0088029041100669978082802700ac00485b1266a069421181f504fa018c00c94010d3a004c1d7402b805a00ac01b402d99fa02ea015c0f900020fdc00484870b0a02aca2b8fe9027e311c87592e70a3a024489a853a805300240138005041607fc88584670819009e004822a8047008c012d52b0035008e00482dd17ea007a003c045000d00860458006803f0134003401985ca001a004c0070012048200bcde5000d005663d800680274644003401180120a9a007c0090549003600482a2801709ec004c007228e001c005800906b20492005c00700120dcca9581d902490026003800f0012093c00592130335002600385370012003c11a813d042e4a6c0cd8447003e3794a5d85d5001a126c1c98bac801f00240078011253605da008c007228e4a6c00380090022006c02981cf03d9004686980d7001e0d7c018879b1e76009c012400f800e002432b80d1001e004400a801302fd00560038419001204241a384a127de111c00c8235027a) (q (ReplayFast.packedGroup 3 0x104444800a801b001418d800b8006001e003801e800b002c004952b0009002e00480170b820004245802704120754306800b112619743a581fe8017406c0084003801a004c011800f00360024209800b0032062c019800303c21cf462c878f2a4900660058013001e006c00480b90046104c00685050f3a1e543cc8815105e3f447a48cd9264a448c1f381bf0136119c2ca86b90626479c0d1800306de0a0c1d081e30686204c95593450df61624289400b8026003c00d8009027a002c00f400fa1a60036a9580130036002400c800d001e09bc1a9801e801f00242d880b90026008c20980e324ba477c9fa879d0f2a) (ReplayFast.packedGroup 1 0x18001000a54ac11440058002000c004832b000d0006000870d003600840044001802a000400292a1001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37536 : (runProg 6 (evenMask 217) (s37536,get4 s37536 0) p37536).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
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
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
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
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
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
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 45] [58] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6705 := (m.poolC false [53, 63] [24] 0 0 (by decide))
  have Z6707 := (m.poolC false [53, 63] [58] 0 0 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h4 h6 h8 h18 h38 h39 h56 h70 h74 h82 h85 h104 h108 h116 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u6 (R u4 (R u1 Z36 1) 4) 6)
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u68 := (R u4 Z141 4)
  have u10 := (R u74 Z459 74)
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s37536 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3575,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1148,Z4668,Z1148,Z1148⟩,⟨Z1789,Z6330,Z1789,Z1789⟩,⟨(R u116 Z2695 116),Z7459,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3784,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4899 u8 8) u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u74 Z2152 74),Z6533,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨Z2889,(R Z7710 u104 104),Z2889,Z2889⟩⟩,⟨⟨Z724,Z4080,Z724,Z724⟩,⟨Z1476,Z5327,Z1476,Z1476⟩,⟨(R u101 Z2322 101),Z6681,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z3136 121)⟩,⟨⟨Z820,Z4388,Z820,Z820⟩,⟨(R u27 Z1565 27),Z6105,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2465,Z7332,Z2465,Z2465⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3620,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1183,Z4728,Z1183,Z1183⟩,⟨(R u37 Z1885 37),Z6458,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 Z2740 101),(R Z7635 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z3835,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u27 Z1362 27),Z4999,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u108 Z2198 108),Z6559,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2940 121),(R Z7740 u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z755,Z4160,Z755,Z755⟩,⟨Z1508,Z5595,Z1508,Z1508⟩,⟨Z2369,(R Z7074 u104 104),Z2369,Z2369⟩,Z3174⟩,⟨⟨(R u82 (R (R Z932 u66 66) u81 81) 82),Z4468,(R u82 (R (R Z932 u66 66) u81 81) 82),(R u82 (R (R Z932 u66 66) u81 81) 82)⟩,⟨Z1620,Z6145,Z1620,Z1620⟩,⟨(R u116 Z2568 116),(R Z7352 u128 128),(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3382⟩⟩,⟨⟨⟨Z332,Z3689,Z332,Z332⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4776 u8 8),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R (R Z1957 u70 70) u104 104),(R Z6489 u128 128),(R (R Z1957 u70 70) u104 104),(R (R Z1957 u70 70) u104 104)⟩,⟨Z2790,Z7657,Z2790,Z2790⟩⟩,⟨⟨(R Z644 u5 5),Z3877,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1385 91),Z5100,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2262 108),Z6594,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2974 121),(R Z7770 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z775,Z4232,Z775,Z775⟩,⟨Z1525,(R Z5734 u56 56),Z1525,Z1525⟩,⟨Z2398,Z7122,Z2398,Z2398⟩,(R Z3206 u128 128)⟩,⟨⟨(R u4 Z995 4),Z4532,(R u4 Z995 4),(R u4 Z995 4)⟩,⟨Z1646,Z6260,Z1646,Z1646⟩,⟨Z2594,Z7385,Z2594,Z2594⟩,Z3452⟩⟩,⟨⟨⟨Z406,Z3724,Z406,Z406⟩,⟨Z1245,(R Z4859 u8 8),Z1245,Z1245⟩,⟨(R u121 Z2096 121),Z6510,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R (R Z2830 u39 39) u56 56),Z7688,(R (R Z2830 u39 39) u56 56),(R (R Z2830 u39 39) u56 56)⟩⟩,⟨⟨(R u6 Z685 6),(R Z4012 u8 8),(R u6 Z685 6),(R u6 Z685 6)⟩,⟨(R u27 Z1404 27),Z5235,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u37 Z2281 37),(R Z6621 u104 104),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7811 u104 104) u128 128),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z803 u8 8),Z4308,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1542,Z5821,Z1542,Z1542⟩,⟨Z2432,(R Z7149 u104 104),Z2432,Z2432⟩,Z3263⟩,⟨⟨Z1095,Z4596,Z1095,Z1095⟩,⟨Z1712,Z6305,Z1712,Z1712⟩,⟨(R u116 Z2678 116),(R Z7436 u104 104),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3589,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1167,(R Z4680 u56 56),Z1167,Z1167⟩,⟨Z1814,Z6339,Z1814,Z1814⟩,⟨(R u116 Z2699 116),(R Z7465 u104 104),(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R u27 Z529 27),Z3810,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨(R Z1330 u10 10),Z4909,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u108 Z2157 108),(R Z6537 u104 104),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z2915 57),Z7721,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z729,Z4100,Z729,Z729⟩,⟨Z1483,Z5401,Z1483,Z1483⟩,⟨Z2339,(R Z6707 u128 128),Z2339,Z2339⟩,(R u121 Z3143 121)⟩,⟨⟨Z824,Z4412,Z824,Z824⟩,⟨(R u91 Z1580 91),Z6121,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u57 Z2490 57),Z7337,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3339⟩⟩,⟨⟨⟨(R (R u4 (R Z162 u2 2) 4) u8 8),Z3637,(R (R u4 (R Z162 u2 2) 4) u8 8),(R (R u4 (R Z162 u2 2) 4) u8 8)⟩,⟨(R u85 Z1188 85),(R Z4753 u8 8),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1891 101),(R Z6463 u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2753,Z7641,Z2753,Z2753⟩⟩,⟨⟨(R u74 Z603 74),Z3854,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u27 Z1368 27),(R Z5038 u56 56),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2207,Z6564,Z2207,Z2207⟩,⟨Z2946,(R Z7746 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z760,Z4172,Z760,Z760⟩,⟨Z1512,(R Z5634 u56 56),Z1512,Z1512⟩,⟨Z2375,Z7107,Z2375,Z2375⟩,Z3181⟩,⟨⟨Z936,Z4484,Z936,Z936⟩,⟨Z1626,Z6157,Z1626,Z1626⟩,⟨(R u82 Z2574 82),Z7357,(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3388⟩⟩,⟨⟨⟨(R Z347 u69 69),Z3696,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1231,(R Z4792 u8 8),Z1231,Z1231⟩,⟨(R u101 Z1998 101),Z6493,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2797,(R Z7662 u104 104),Z2797,Z2797⟩⟩,⟨⟨Z660,Z3883,Z660,Z660⟩,⟨(R u91 Z1392 91),Z5121,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2266 108),(R Z6600 u128 128),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z2978 121),(R (R Z7775 u104 104) u128 128),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z780,Z4252,Z780,Z780⟩,⟨Z1529,(R Z5749 u56 56),Z1529,Z1529⟩,⟨(R Z2406 u39 39),(R Z7127 u128 128),(R Z2406 u39 39),(R Z2406 u39 39)⟩,Z3211⟩,⟨⟨(R u116 (R u82 Z1019 82) 116),Z4548,(R u116 (R u82 Z1019 82) 116),(R u116 (R u82 Z1019 82) 116)⟩,⟨(R Z1655 u128 128),Z6269,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2618 u52 52),(R Z7396 u128 128),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3463⟩⟩,⟨⟨⟨(R u74 (R u65 Z434 65) 74),Z3749,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1249,(R (R Z4864 u8 8) u56 56),Z1249,Z1249⟩,⟨Z2122,Z6515,Z2122,Z2122⟩,⟨Z2839,Z7694,Z2839,Z2839⟩⟩,⟨⟨(R Z694 u10 10),(R Z4028 u8 8),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u91 Z1424 91),Z5245,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u37 Z2290 37),(R (R Z6625 u104 104) u128 128),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7834,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z808,Z4332,Z808,Z808⟩,⟨Z1546,Z5845,Z1546,Z1546⟩,⟨Z2437,Z7164,Z2437,Z2437⟩,Z3270⟩,⟨⟨(R u6 Z1115 6),Z4616,(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨(R (R Z1737 u2 2) u38 38),Z6310,(R (R Z1737 u2 2) u38 38),(R (R Z1737 u2 2) u38 38)⟩,⟨(R u116 Z2682 116),Z7442,(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨Z88,Z3595,Z88,Z88⟩,⟨Z1173,(R Z4696 u56 56),Z1173,Z1173⟩,⟨Z1819,(R Z6345 u128 128),Z1819,Z1819⟩,⟨(R u37 Z2708 37),Z7476,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u91 Z554 91),Z3818,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u74 Z1345 74),Z4919,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u74 Z2161 74),Z6545,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u57 Z2925 57),(R Z7726 u128 128),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z739,Z4120,Z739,Z739⟩,⟨Z1500,(R Z5505 u56 56),Z1500,Z1500⟩,⟨Z2348,Z7056,Z2348,Z2348⟩,Z3155⟩,⟨⟨Z828,Z4432,Z828,Z828⟩,⟨(R u91 Z1590 91),Z6130,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2516 121),(R Z7342 u128 128),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3353⟩⟩,⟨⟨⟨(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38),Z3644,(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38),(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38)⟩,⟨Z1194,(R Z4761 u8 8),Z1194,Z1194⟩,⟨(R u101 Z1896 101),Z6471,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7646,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z618,Z3861,Z618,Z618⟩,⟨(R u27 Z1377 27),Z5060,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2252 108),(R Z6568 u128 128),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z2950 57),Z7757,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z765,Z4184,Z765,Z765⟩,⟨Z1516,(R Z5659 u56 56),Z1516,Z1516⟩,⟨Z2379,Z7112,Z2379,Z2379⟩,Z3192⟩,⟨⟨(R u27 Z951 27),(R Z4500 u56 56),(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1630,(R Z6166 u128 128),Z1630,Z1630⟩,⟨(R u116 (R u82 Z2580 82) 116),(R Z7362 u104 104),(R u116 (R u82 Z2580 82) 116),(R u116 (R u82 Z2580 82) 116)⟩,Z3433⟩⟩,⟨⟨⟨(R Z352 u69 69),Z3712,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1235,(R (R Z4822 u8 8) u56 56),Z1235,Z1235⟩,⟨(R (R (R Z2032 u38 38) u39 39) u56 56),Z6497,(R (R (R Z2032 u38 38) u39 39) u56 56),(R (R (R Z2032 u38 38) u39 39) u56 56)⟩,⟨Z2803,Z7673,Z2803,Z2803⟩⟩,⟨⟨(R Z669 u69 69),(R Z3984 u8 8),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1396 27),Z5141,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2270 108),(R Z6608 u104 104),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z2982 121),(R Z7790 u128 128),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z787,Z4276,Z787,Z787⟩,⟨Z1533,Z5772,Z1533,Z1533⟩,⟨Z2415,Z7132,Z2415,Z2415⟩,Z3251⟩,⟨⟨(R u116 (R u82 Z1030 82) 116),Z4564,(R u116 (R u82 Z1030 82) 116),(R u116 (R u82 Z1030 82) 116)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6285,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2626 116),(R Z7426 u104 104),(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z450 65),Z3757,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1253,(R Z4883 u8 8),Z1253,Z1253⟩,⟨(R (R Z2140 u10 10) u44 44),Z6523,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨Z2850,Z7699,Z2850,Z2850⟩⟩,⟨⟨(R u74 Z703 74),(R Z4040 u8 8),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u91 Z1429 91),Z5261,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2304 101),Z6654,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u116 (R u108 Z3098 108) 116),Z7846,(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨Z812,Z4348,Z812,Z812⟩,⟨Z1551,(R Z5869 u56 56),Z1551,Z1551⟩,⟨Z2444,Z7296,Z2444,Z2444⟩,Z3277⟩,⟨⟨(R u85 Z1125 85),(R Z4636 u56 56),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R Z1761 u66 66),Z6314,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u116 Z2687 116),Z7447,(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3614,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 Z1178 85),(R Z4712 u56 56),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u108 Z1846 108),Z6452,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u101 Z2732 101),Z7486,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z560,Z3824,Z560,Z560⟩,⟨(R u82 (R u74 Z1350 74) 82),Z4986,(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,⟨(R Z2193 u44 44),Z6550,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2933 121),Z7735,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z751,Z4144,Z751,Z751⟩,⟨Z1504,(R Z5568 u56 56),Z1504,Z1504⟩,⟨(R Z2354 u38 38),Z7065,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3167⟩,⟨⟨(R u82 Z922 82),Z4452,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R u91 Z1597 91),(R Z6137 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2558,Z7347,Z2558,Z2558⟩,Z3375⟩⟩,⟨⟨⟨Z300,Z3663,Z300,Z300⟩,⟨Z1203,(R Z4771 u8 8),Z1203,Z1203⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6482,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z7651 u128 128),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R Z639 u5 5),Z3866,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1381 91),Z5071,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2256 108),Z6582,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z2954 57),(R Z7762 u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z771,Z4212,Z771,Z771⟩,⟨Z1521,Z5699,Z1521,Z1521⟩,⟨Z2385,(R Z7117 u128 128),Z2385,Z2385⟩,Z3202⟩,⟨⟨(R u91 Z979 91),Z4516,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1635,Z6249,Z1635,Z1635⟩,⟨Z2584,(R Z7374 u104 104),Z2584,Z2584⟩,Z3439⟩⟩,⟨⟨⟨(R (R (R Z402 u68 68) u70 70) u104 104),Z3718,(R (R (R Z402 u68 68) u70 70) u104 104),(R (R (R Z402 u68 68) u70 70) u104 104)⟩,⟨Z1241,(R Z4849 u8 8),Z1241,Z1241⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z6502 u104 104),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨Z2821,Z7679,Z2821,Z2821⟩⟩,⟨⟨Z675,(R Z3996 u8 8),Z675,Z675⟩,⟨(R u27 Z1400 27),Z5177,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2274 108),(R Z6617 u104 104),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7806 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z796,Z4292,Z796,Z796⟩,⟨Z1538,(R Z5785 u56 56),Z1538,Z1538⟩,⟨Z2428,(R Z7137 u104 104),Z2428,Z2428⟩,(R Z3258 u128 128)⟩,⟨⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),Z4580,(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6301,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2646,Z7432,Z2646,Z2646⟩,Z3510⟩⟩,⟨⟨⟨(R u74 (R Z506 u66 66) 74),Z3776,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4887 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2145 108),(R Z6529 u128 128),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z2856,(R Z7704 u128 128),Z2856,Z2856⟩⟩,⟨⟨(R u74 Z710 74),Z4060,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R Z1469 u21 21),Z5295,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u101 Z2313 101),Z6664,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u57 Z3111 57)⟩,⟨⟨Z816,Z4368,Z816,Z816⟩,⟨(R u27 Z1558 27),Z5894,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2451,Z7301,Z2451,Z2451⟩,(R Z3288 u56 56)⟩,⟨⟨(R u82 Z1132 82),Z4652,(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨Z1773,(R Z6320 u104 104),Z1773,Z1773⟩,⟨(R u116 Z2691 116),(R Z7452 u128 128),(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3577,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1154,Z4671,Z1154,Z1154⟩,⟨(R Z1791 u39 39),Z6332,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u116 Z2696 116),(R Z7460 u128 128),(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨Z512,Z3786,Z512,Z512⟩,⟨Z1307,(R (R Z4900 u8 8) u56 56),Z1307,Z1307⟩,⟨(R u108 Z2154 108),Z6534,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u116 Z2892 116),(R (R Z7711 u104 104) u128 128),(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z725,Z4084,Z725,Z725⟩,⟨Z1477,Z5347,Z1477,Z1477⟩,⟨Z2325,Z6701,Z2325,Z2325⟩,(R u121 Z3137 121)⟩,⟨⟨Z821,Z4396,Z821,Z821⟩,⟨(R u27 Z1566 27),Z6106,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u108 Z2468 108),Z7333,(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3632,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1184,Z4732,Z1184,Z1184⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),Z6459,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7637,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u74 Z592 74),Z3839,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u27 Z1363 27),Z5000,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2201 108),Z6560,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2941 121),(R Z7742 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z757,Z4163,Z757,Z757⟩,⟨Z1509,Z5596,Z1509,Z1509⟩,⟨Z2370,Z7076,Z2370,Z2370⟩,Z3175⟩,⟨⟨(R u82 (R (R Z933 u66 66) u81 81) 82),Z4472,(R u82 (R (R Z933 u66 66) u81 81) 82),(R u82 (R (R Z933 u66 66) u81 81) 82)⟩,⟨Z1621,Z6146,Z1621,Z1621⟩,⟨(R u116 Z2570 116),Z7353,(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3384⟩⟩,⟨⟨⟨Z334,Z3690,Z334,Z334⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z4777 u8 8),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u101 Z1995 101),(R Z6490 u128 128),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2792,Z7658,Z2792,Z2792⟩⟩,⟨⟨Z647,Z3879,Z647,Z647⟩,⟨(R u91 Z1387 91),Z5108,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2263 108),(R Z6597 u128 128),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2975 121),(R Z7771 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z776,(R Z4240 u56 56),Z776,Z776⟩,⟨Z1526,Z5736,Z1526,Z1526⟩,⟨Z2401,Z7123,Z2401,Z2401⟩,(R Z3207 u128 128)⟩,⟨⟨(R u4 Z1006 4),Z4536,(R u4 Z1006 4),(R u4 Z1006 4)⟩,⟨Z1649,(R Z6261 u104 104),Z1649,Z1649⟩,⟨Z2606,Z7386,Z2606,Z2606⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z417 1),Z3743,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1246,(R Z4861 u8 8),Z1246,Z1246⟩,⟨(R u121 Z2106 121),Z6511,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R (R Z2831 u39 39) u56 56),(R Z7689 u104 104),(R (R Z2831 u39 39) u56 56),(R (R Z2831 u39 39) u56 56)⟩⟩,⟨⟨(R u6 Z686 6),(R Z4016 u8 8),(R u6 Z686 6),(R u6 Z686 6)⟩,⟨(R u91 Z1421 91),Z5240,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2284 37),(R Z6622 u104 104),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7815 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z805,Z4312,Z805,Z805⟩,⟨Z1543,Z5829,Z1543,Z1543⟩,⟨Z2433,(R Z7150 u104 104),Z2433,Z2433⟩,Z3265⟩,⟨⟨(R u6 Z1109 6),Z4604,(R u6 Z1109 6),(R u6 Z1109 6)⟩,⟨Z1726,Z6306,Z1726,Z1726⟩,⟨(R u116 Z2679 116),Z7438,(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3591,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1168,Z4684,Z1168,Z1168⟩,⟨Z1815,Z6340,Z1815,Z1815⟩,⟨Z2700,(R Z7466 u104 104),Z2700,Z2700⟩⟩,⟨⟨(R u27 Z531 27),Z3811,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R (R Z1331 u10 10) u18 18),Z4910,(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨(R u108 (R u74 Z2158 74) 108),(R Z6538 u104 104),(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,⟨(R u57 Z2917 57),(R Z7722 u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z731,(R Z4108 u56 56),Z731,Z731⟩,⟨(R u85 Z1487 85),Z5402,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2341,(R Z6709 u128 128),Z2341,Z2341⟩,(R u121 Z3144 121)⟩,⟨⟨Z825,Z4416,Z825,Z825⟩,⟨(R u91 Z1584 91),Z6122,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u57 Z2493 57),Z7338,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3341⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u2 2) 4) u8 8),Z3639,(R (R u4 (R Z163 u2 2) 4) u8 8),(R (R u4 (R Z163 u2 2) 4) u8 8)⟩,⟨(R u85 Z1189 85),(R Z4755 u8 8),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z1892 101),(R Z6464 u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2758,(R Z7642 u128 128),Z2758,Z2758⟩⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z3858,(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨(R u27 Z1369 27),Z5039,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2222,(R Z6565 u128 128),Z2222,Z2222⟩,⟨(R u57 Z2947 57),(R (R Z7747 u104 104) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z761,(R Z4175 u56 56),Z761,Z761⟩,⟨Z1513,Z5644,Z1513,Z1513⟩,⟨Z2376,Z7108,Z2376,Z2376⟩,Z3182⟩,⟨⟨(R u27 Z938 27),Z4488,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1627,Z6158,Z1627,Z1627⟩,⟨(R u82 Z2577 82),Z7359,(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3390⟩⟩,⟨⟨⟨(R Z348 u69 69),Z3707,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1232,(R Z4802 u8 8),Z1232,Z1232⟩,⟨(R u101 Z1999 101),Z6494,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2800,(R Z7664 u104 104),Z2800,Z2800⟩⟩,⟨⟨(R Z665 u69 69),Z3891,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1393 91),Z5122,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2267 108),(R Z6605 u104 104),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z2979 121),Z7782,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z781,Z4264,Z781,Z781⟩,⟨Z1530,Z5760,Z1530,Z1530⟩,⟨(R Z2407 u39 39),Z7128,(R Z2407 u39 39),(R Z2407 u39 39)⟩,Z3219⟩,⟨⟨(R u116 Z1022 116),Z4552,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R Z1656 u128 128),Z6270,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R Z2619 u52 52),Z7423,(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3465⟩⟩,⟨⟨⟨(R u74 (R u65 Z437 65) 74),Z3750,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1250,(R Z4865 u8 8),Z1250,Z1250⟩,⟨Z2134,Z6516,Z2134,Z2134⟩,⟨Z2841,Z7695,Z2841,Z2841⟩⟩,⟨⟨(R u74 Z698 74),(R Z4032 u8 8),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u91 Z1425 91),Z5253,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u37 Z2291 37),(R (R Z6626 u104 104) u128 128),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R (R Z3077 u44 44) u52 52),(R Z7836 u128 128),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z809,Z4336,Z809,Z809⟩,⟨Z1547,(R Z5847 u56 56),Z1547,Z1547⟩,⟨Z2438,(R Z7166 u128 128),Z2438,Z2438⟩,Z3271⟩,⟨⟨(R (R Z1117 u18 18) u21 21),Z4620,(R (R Z1117 u18 18) u21 21),(R (R Z1117 u18 18) u21 21)⟩,⟨Z1755,Z6311,Z1755,Z1755⟩,⟨(R u116 Z2684 116),(R Z7443 u128 128),(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3602,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u85 Z1175 85),Z4700,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u4 Z1822 4),(R Z6346 u128 128),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u37 Z2712 37),Z7477,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u91 Z555 91),Z3820,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u82 (R u74 Z1347 74) 82),Z4930,(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,⟨(R u74 Z2162 74),Z6546,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u57 Z2926 57),(R Z7731 u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z742,Z4124,Z742,Z742⟩,⟨Z1501,Z5516,Z1501,Z1501⟩,⟨(R Z2350 u38 38),Z7057,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3158⟩,⟨⟨Z829,Z4436,Z829,Z829⟩,⟨(R u91 Z1591 91),Z6132,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2537 u81 81),Z7343,(R Z2537 u81 81),(R Z2537 u81 81)⟩,Z3359⟩⟩,⟨⟨⟨(R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u38 38),Z3645,(R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u38 38),(R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u38 38)⟩,⟨Z1199,(R (R Z4764 u8 8) u56 56),Z1199,Z1199⟩,⟨(R u101 Z1898 101),Z6473,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R Z2776 u38 38) u56 56),Z7647,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z619,Z3862,Z619,Z619⟩,⟨(R u91 Z1378 91),Z5061,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2253 108),(R Z6570 u104 104),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z2951 57),(R Z7758 u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z766,Z4187,Z766,Z766⟩,⟨Z1518,Z5671,Z1518,Z1518⟩,⟨Z2380,Z7113,Z2380,Z2380⟩,Z3193⟩,⟨⟨(R u27 Z954 27),Z4504,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1631,Z6245,Z1631,Z1631⟩,⟨(R u116 Z2581 116),Z7364,(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3434⟩⟩,⟨⟨⟨Z387,Z3713,Z387,Z387⟩,⟨Z1236,(R Z4828 u8 8),Z1236,Z1236⟩,⟨(R (R (R Z2033 u8 8) u38 38) u39 39),Z6498,(R (R (R Z2033 u8 8) u38 38) u39 39),(R (R (R Z2033 u8 8) u38 38) u39 39)⟩,⟨Z2804,Z7675,Z2804,Z2804⟩⟩,⟨⟨(R Z670 u69 69),(R Z3988 u8 8),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1397 27),Z5146,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2271 108),(R Z6609 u104 104),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z2998,(R Z7795 u128 128),Z2998,Z2998⟩⟩,⟨⟨Z789,Z4280,Z789,Z789⟩,⟨Z1534,Z5773,Z1534,Z1534⟩,⟨Z2418,Z7134,Z2418,Z2418⟩,Z3252⟩,⟨⟨(R u116 Z1033 116),Z4568,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6286,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2627 116),Z7428,(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3483⟩⟩,⟨⟨⟨(R u74 Z497 74),Z3762,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1254,(R Z4884 u8 8),Z1254,Z1254⟩,⟨(R (R Z2141 u10 10) u44 44),Z6524,(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨Z2853,Z7700,Z2853,Z2853⟩⟩,⟨⟨(R u74 Z704 74),(R Z4044 u8 8),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1446,Z5276,Z1446,Z1446⟩,⟨(R u101 Z2307 101),Z6661,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3105,(R Z7847 u128 128),Z3105,Z3105⟩⟩,⟨⟨Z813,(R Z4356 u56 56),Z813,Z813⟩,⟨Z1552,(R Z5870 u56 56),Z1552,Z1552⟩,⟨Z2445,Z7297,Z2445,Z2445⟩,Z3280⟩,⟨⟨(R u85 (R u82 Z1126 82) 85),Z4640,(R u85 (R u82 Z1126 82) 85),(R u85 (R u82 Z1126 82) 85)⟩,⟨(R Z1762 u66 66),(R Z6317 u104 104),(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u116 Z2688 116),Z7448,(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3615,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1180,(R Z4716 u56 56),Z1180,Z1180⟩,⟨(R u116 Z1847 116),Z6454,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u101 Z2734 101),(R Z7487 u128 128),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z565,Z3825,Z565,Z565⟩,⟨(R u82 Z1351 82),Z4989,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R Z2194 u44 44),Z6552,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2934 121),Z7736,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z752,Z4148,Z752,Z752⟩,⟨Z1505,Z5570,Z1505,Z1505⟩,⟨(R Z2355 u38 38),Z7070,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3169⟩,⟨⟨(R u82 Z924 82),(R Z4456 u56 56),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u91 Z1598 91),(R Z6138 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2562 u52 52),Z7348,(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3376⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3665,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1206,(R Z4773 u8 8),Z1206,Z1206⟩,⟨(R u101 Z1936 101),Z6483,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2781,(R Z7652 u104 104),Z2781,Z2781⟩⟩,⟨⟨(R Z640 u5 5),Z3868,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1382 91),Z5072,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2259 108),Z6584,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z2955 57),Z7766,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z772,Z4220,Z772,Z772⟩,⟨Z1522,Z5705,Z1522,Z1522⟩,⟨Z2388,Z7118,Z2388,Z2388⟩,Z3203⟩,⟨⟨(R u91 Z980 91),Z4520,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1640,Z6250,Z1640,Z1640⟩,⟨(R u82 Z2585 82),(R Z7375 u104 104),(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3441⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u104 104),Z3719,(R (R Z403 u70 70) u104 104),(R (R Z403 u70 70) u104 104)⟩,⟨Z1242,(R Z4852 u8 8),Z1242,Z1242⟩,⟨(R u57 Z2067 57),(R Z6503 u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2824,Z7680,Z2824,Z2824⟩⟩,⟨⟨(R u6 Z679 6),(R Z4000 u8 8),(R u6 Z679 6),(R u6 Z679 6)⟩,⟨(R u27 Z1401 27),Z5180,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2275 108),(R Z6618 u104 104),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7807 u104 104) u128 128),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z799 u8 8),Z4296,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1539,Z5787,Z1539,Z1539⟩,⟨Z2429,(R Z7144 u128 128),Z2429,Z2429⟩,(R Z3259 u128 128)⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),Z4584,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6302,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 Z2674 116),(R Z7433 u128 128),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3512⟩⟩,⟨⟨⟨(R u74 (R Z507 u66 66) 74),Z3780,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4888 u8 8),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 (R u74 Z2147 74) 108),(R Z6530 u128 128),(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,⟨Z2857,(R Z7706 u104 104),Z2857,Z2857⟩⟩,⟨⟨Z713,Z4064,Z713,Z713⟩,⟨Z1470,Z5297,Z1470,Z1470⟩,⟨(R u101 Z2316 101),Z6665,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u57 Z3112 57)⟩,⟨⟨Z817,Z4372,Z817,Z817⟩,⟨(R u27 Z1559 27),Z5907,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2455,Z7302,Z2455,Z2455⟩,Z3317⟩,⟨⟨(R u82 Z1134 82),Z4656,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R Z1786 u39 39),Z6325,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u116 Z2692 116),(R Z7453 u104 104),(R u116 Z2692 116),(R u116 Z2692 116)⟩,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3578,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1155,Z4672,Z1155,Z1155⟩,⟨Z1812,Z6337,Z1812,Z1812⟩,⟨(R u116 Z2697 116),(R Z7462 u104 104),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u27 Z518 27),Z3789,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R (R Z1328 u10 10) u18 18),(R Z4903 u8 8),(R (R Z1328 u10 10) u18 18),(R (R Z1328 u10 10) u18 18)⟩,⟨(R u108 Z2155 108),Z6535,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u116 Z2898 116),Z7718,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z726,Z4088,Z726,Z726⟩,⟨(R u85 Z1481 85),Z5360,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2329,Z6702,Z2329,Z2329⟩,(R u121 Z3138 121)⟩,⟨⟨Z822,Z4400,Z822,Z822⟩,⟨(R u27 Z1570 27),Z6109,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u108 Z2474 108),Z7334,(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3331⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3633,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u85 Z1186 85),(R (R Z4747 u8 8) u56 56),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1889 101),(R Z6461 u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7638,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z3840,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u27 Z1364 27),Z5005,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2203 108),Z6561,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2942 121),(R Z7743 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z758,Z4164,Z758,Z758⟩,⟨Z1510,(R Z5604 u56 56),Z1510,Z1510⟩,⟨Z2371,Z7079,Z2371,Z2371⟩,Z3178⟩,⟨⟨(R u82 (R (R Z934 u66 66) u81 81) 82),Z4476,(R u82 (R (R Z934 u66 66) u81 81) 82),(R u82 (R (R Z934 u66 66) u81 81) 82)⟩,⟨Z1622,Z6149,Z1622,Z1622⟩,⟨(R u116 (R u82 Z2571 82) 116),(R Z7354 u104 104),(R u116 (R u82 Z2571 82) 116),(R u116 (R u82 Z2571 82) 116)⟩,Z3385⟩⟩,⟨⟨⟨Z336,Z3691,Z336,Z336⟩,⟨Z1229,(R (R Z4780 u8 8) u56 56),Z1229,Z1229⟩,⟨(R u101 Z1996 101),(R Z6491 u128 128),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2794,(R Z7659 u128 128),Z2794,Z2794⟩⟩,⟨⟨Z650,Z3880,Z650,Z650⟩,⟨(R u91 Z1388 91),Z5115,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2264 108),(R Z6598 u128 128),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z2976 121),(R Z7773 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z777,Z4244,Z777,Z777⟩,⟨Z1527,(R Z5747 u56 56),Z1527,Z1527⟩,⟨(R Z2403 u39 39),Z7125,(R Z2403 u39 39),(R Z2403 u39 39)⟩,(R Z3208 u128 128)⟩,⟨⟨(R (R Z1011 u18 18) u52 52),(R Z4540 u56 56),(R (R Z1011 u18 18) u52 52),(R (R Z1011 u18 18) u52 52)⟩,⟨Z1653,(R Z6262 u104 104),Z1653,Z1653⟩,⟨Z2613,Z7389,Z2613,Z2613⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z424 1),Z3746,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1247,(R Z4862 u8 8),Z1247,Z1247⟩,⟨Z2112,Z6513,Z2112,Z2112⟩,⟨Z2834,Z7691,Z2834,Z2834⟩⟩,⟨⟨Z687,(R Z4020 u8 8),Z687,Z687⟩,⟨(R u91 Z1422 91),Z5242,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u37 Z2285 37),(R Z6623 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3052,(R (R Z7816 u104 104) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z806,Z4324,Z806,Z806⟩,⟨Z1544,(R Z5834 u56 56),Z1544,Z1544⟩,⟨Z2434,(R (R Z7151 u104 104) u128 128),Z2434,Z2434⟩,Z3267⟩,⟨⟨Z1110,(R Z4608 u56 56),Z1110,Z1110⟩,⟨(R (R Z1734 u2 2) u38 38),Z6308,(R (R Z1734 u2 2) u38 38),(R (R Z1734 u2 2) u38 38)⟩,⟨(R u116 Z2680 116),Z7439,(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3593,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1169 u21 21),Z4688,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z1817,Z6341,Z1817,Z1817⟩,⟨(R u37 Z2703 37),(R (R Z7467 u104 104) u128 128),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u91 Z544 91),Z3816,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R Z1332 u10 10) u18 18),Z4914,(R (R Z1332 u10 10) u18 18),(R (R Z1332 u10 10) u18 18)⟩,⟨(R u108 (R u74 Z2159 74) 108),(R Z6539 u104 104),(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,⟨(R u57 Z2918 57),Z7724,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z732,Z4112,Z732,Z732⟩,⟨(R u85 Z1493 85),(R Z5460 u56 56),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2342,(R Z6710 u128 128),Z2342,Z2342⟩,(R u121 Z3149 121)⟩,⟨⟨Z826,Z4420,Z826,Z826⟩,⟨(R u91 Z1585 91),Z6124,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u57 Z2497 57),Z7340,(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3351⟩⟩,⟨⟨⟨(R (R u4 (R Z164 u2 2) 4) u8 8),Z3641,(R (R u4 (R Z164 u2 2) 4) u8 8),(R (R u4 (R Z164 u2 2) 4) u8 8)⟩,⟨(R u85 Z1190 85),(R Z4757 u8 8),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z1894 101),Z6469,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2760,Z7643,Z2760,Z2760⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z3859,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u27 Z1372 27),Z5048,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2250 108),(R Z6566 u128 128),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z2948 57),Z7754,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z763,(R Z4176 u56 56),Z763,Z763⟩,⟨Z1514,(R Z5649 u56 56),Z1514,Z1514⟩,⟨Z2377,Z7109,Z2377,Z2377⟩,Z3183⟩,⟨⟨(R u27 Z941 27),Z4492,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1628,Z6162,Z1628,Z1628⟩,⟨(R u116 Z2578 116),Z7360,(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3408⟩⟩,⟨⟨⟨(R Z349 u69 69),Z3708,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1233,(R (R Z4809 u8 8) u56 56),Z1233,Z1233⟩,⟨(R u101 Z2000 101),Z6495,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2801,(R Z7665 u104 104),Z2801,Z2801⟩⟩,⟨⟨(R Z666 u69 69),(R Z3976 u8 8),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1394,Z5124,Z1394,Z1394⟩,⟨(R u108 Z2268 108),(R Z6606 u104 104),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z2980 121),Z7784,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z783,Z4268,Z783,Z783⟩,⟨Z1531,Z5767,Z1531,Z1531⟩,⟨(R Z2408 u39 39),(R Z7129 u104 104),(R Z2408 u39 39),(R Z2408 u39 39)⟩,Z3220⟩,⟨⟨(R u82 Z1026 82),Z4556,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R Z1657 u128 128),Z6282,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u116 Z2621 116),Z7424,(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3470⟩⟩,⟨⟨⟨(R u74 (R u65 Z441 65) 74),Z3752,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1251,(R Z4866 u8 8),Z1251,Z1251⟩,⟨(R Z2138 u44 44),Z6521,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2842,(R Z7696 u128 128),Z2842,Z2842⟩⟩,⟨⟨Z700,(R (R Z4035 u8 8) u56 56),Z700,Z700⟩,⟨(R u91 Z1426 91),Z5255,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u37 Z2294 37),(R (R Z6627 u104 104) u128 128),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u116 (R u108 Z3092 108) 116),Z7840,(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨Z810,Z4340,Z810,Z810⟩,⟨Z1548,(R Z5848 u56 56),Z1548,Z1548⟩,⟨Z2439,(R Z7171 u128 128),Z2439,Z2439⟩,Z3274⟩,⟨⟨(R u85 (R u82 Z1122 82) 85),Z4624,(R u85 (R u82 Z1122 82) 85),(R u85 (R u82 Z1122 82) 85)⟩,⟨Z1759,Z6312,Z1759,Z1759⟩,⟨(R u116 Z2685 116),Z7444,(R u116 Z2685 116),(R u116 Z2685 116)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3603,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u85 Z1176 85),Z4704,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u4 Z1825 4),Z6449,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u37 Z2714 37),(R Z7478 u128 128),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u91 Z557 91),Z3821,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u82 Z1348 82),Z4935,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2170,Z6547,Z2170,Z2170⟩,⟨(R u57 Z2929 57),(R Z7732 u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z747,Z4128,Z747,Z747⟩,⟨Z1502,Z5529,Z1502,Z1502⟩,⟨(R Z2351 u38 38),Z7058,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3160⟩,⟨⟨(R (R Z852 u18 18) u21 21),Z4444,(R (R Z852 u18 18) u21 21),(R (R Z852 u18 18) u21 21)⟩,⟨(R u91 Z1592 91),Z6133,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2541,Z7344,Z2541,Z2541⟩,Z3372⟩⟩,⟨⟨⟨(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),Z3651,(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38)⟩,⟨Z1201,(R Z4766 u8 8),Z1201,Z1201⟩,⟨(R u101 Z1899 101),Z6474,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R (R Z2777 u38 38) u56 56),Z7649,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z621,Z3863,Z621,Z621⟩,⟨(R u91 Z1379 91),Z5066,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2254 108),(R Z6572 u104 104),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z2952 57),Z7760,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z768,Z4188,Z768,Z768⟩,⟨Z1519,(R Z5689 u56 56),Z1519,Z1519⟩,⟨Z2381,Z7115,Z2381,Z2381⟩,Z3194⟩,⟨⟨(R u91 Z967 91),Z4508,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1632,Z6246,Z1632,Z1632⟩,⟨(R u116 (R u82 Z2582 82) 116),(R Z7371 u104 104),(R u116 (R u82 Z2582 82) 116),(R u116 (R u82 Z2582 82) 116)⟩,Z3436⟩⟩,⟨⟨⟨(R (R Z400 u68 68) u70 70),Z3715,(R (R Z400 u68 68) u70 70),(R (R Z400 u68 68) u70 70)⟩,⟨Z1237,(R Z4831 u8 8),Z1237,Z1237⟩,⟨(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56),Z6500,(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56),(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56)⟩,⟨Z2805,Z7676,Z2805,Z2805⟩⟩,⟨⟨Z671,(R Z3991 u8 8),Z671,Z671⟩,⟨(R u27 Z1398 27),Z5156,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2272 108),(R Z6610 u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7803 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z790,Z4284,Z790,Z790⟩,⟨Z1536,Z5778,Z1536,Z1536⟩,⟨Z2425,Z7135,Z2425,Z2425⟩,Z3253⟩,⟨⟨(R u85 Z1070 85),Z4572,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6288,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u116 Z2630 116),Z7429,(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3508⟩⟩,⟨⟨⟨(R u74 Z501 74),Z3763,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4885 u8 8) u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2143 u10 10) u44 44),Z6525,(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,⟨Z2854,Z7702,Z2854,Z2854⟩⟩,⟨⟨Z707,(R Z4048 u8 8),Z707,Z707⟩,⟨Z1447,Z5285,Z1447,Z1447⟩,⟨(R u101 Z2310 101),Z6662,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z3106 57),(R Z7848 u128 128),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z814,Z4360,Z814,Z814⟩,⟨Z1553,(R Z5871 u56 56),Z1553,Z1553⟩,⟨Z2449,Z7298,Z2449,Z2449⟩,Z3283⟩,⟨⟨(R u85 (R u82 Z1128 82) 85),Z4644,(R u85 (R u82 Z1128 82) 85),(R u85 (R u82 Z1128 82) 85)⟩,⟨(R Z1763 u66 66),(R Z6318 u104 104),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u116 Z2689 116),Z7450,(R u116 Z2689 116),(R u116 Z2689 116)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3616,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1181,(R Z4720 u56 56),Z1181,Z1181⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6456,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7633,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R u4 Z570 4),Z3830,(R u4 Z570 4),(R u4 Z570 4)⟩,⟨(R u74 Z1352 74),Z4995,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R Z2195 u44 44),Z6557,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2935 121),Z7738,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z753,Z4152,Z753,Z753⟩,⟨Z1506,Z5591,Z1506,Z1506⟩,⟨Z2367,Z7071,Z2367,Z2367⟩,Z3172⟩,⟨⟨(R u82 Z927 82),Z4460,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1606,(R Z6139 u104 104),Z1606,Z1606⟩,⟨(R (R Z2563 u18 18) u52 52),Z7350,(R (R Z2563 u18 18) u52 52),(R (R Z2563 u18 18) u52 52)⟩,Z3378⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3666,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1212,(R Z4774 u8 8),Z1212,Z1212⟩,⟨(R u101 Z1937 101),Z6485,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2784,Z7654,Z2784,Z2784⟩⟩,⟨⟨(R Z642 u5 5),Z3874,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1383 91),Z5074,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2260 108),Z6590,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 Z2956 57),(R Z7767 u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z773,Z4224,Z773,Z773⟩,⟨Z1523,Z5710,Z1523,Z1523⟩,⟨Z2389,Z7119,Z2389,Z2389⟩,Z3204⟩,⟨⟨(R Z985 u81 81),Z4524,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1643,Z6254,Z1643,Z1643⟩,⟨(R u82 Z2586 82),(R (R Z7376 u104 104) u128 128),(R u82 Z2586 82),(R u82 Z2586 82)⟩,Z3443⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u104 104),Z3721,(R (R Z404 u68 68) u104 104),(R (R Z404 u68 68) u104 104)⟩,⟨Z1243,(R (R Z4855 u8 8) u56 56),Z1243,Z1243⟩,⟨(R u57 Z2070 57),(R Z6504 u104 104),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R (R Z2827 u39 39) u56 56),(R Z7681 u128 128),(R (R Z2827 u39 39) u56 56),(R (R Z2827 u39 39) u56 56)⟩⟩,⟨⟨(R u6 Z680 6),(R Z4004 u8 8),(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R u27 Z1402 27),Z5185,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2276,(R Z6619 u104 104),Z2276,Z2276⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7809 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z801 u8 8),(R Z4300 u56 56),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1540,Z5788,Z1540,Z1540⟩,⟨Z2430,(R Z7146 u104 104),Z2430,Z2430⟩,(R Z3260 u128 128)⟩,⟨⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),Z4588,(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6303,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2675 116),Z7434,(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3514⟩⟩,⟨⟨⟨(R u74 (R Z509 u66 66) 74),Z3782,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4894 u8 8) u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2148,(R Z6531 u128 128),Z2148,Z2148⟩,⟨Z2858,(R Z7707 u104 104),Z2858,Z2858⟩⟩,⟨⟨(R u74 Z716 74),Z4068,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R Z1473 u21 21),Z5300,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u101 Z2317 101),Z6666,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u57 Z3116 57)⟩,⟨⟨Z818,Z4380,Z818,Z818⟩,⟨(R u27 Z1560 27),Z5910,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2460 u44 44),Z7304,(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3319⟩,⟨⟨Z1136,(R Z4660 u56 56),Z1136,Z1136⟩,⟨(R Z1787 u39 39),Z6326,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u116 Z2693 116),Z7455,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3579,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨Z1158,Z4676,Z1158,Z1158⟩,⟨Z1813,Z6338,Z1813,Z1813⟩,⟨(R u116 Z2698 116),(R Z7463 u104 104),(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u27 Z522 27),Z3792,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1329 u18 18),Z4908,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u108 (R u74 Z2156 74) 108),Z6536,(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,⟨(R (R Z2909 u104 104) u128 128),Z7720,(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨Z728,Z4096,Z728,Z728⟩,⟨(R u85 Z1482 85),Z5381,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2336,(R Z6705 u128 128),Z2336,Z2336⟩,(R u121 Z3142 121)⟩,⟨⟨Z823,(R Z4408 u56 56),Z823,Z823⟩,⟨(R u27 Z1572 27),Z6110,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R Z2485 u104 104) u128 128),(R Z7335 u104 104),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,Z3337⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3635,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R u85 Z1187 85),(R Z4751 u8 8),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z1890 101),(R Z6462 u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7640,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u108 Z598 108),Z3841,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u27 Z1367 27),Z5020,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 Z2205 108),Z6562,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2945 121),(R Z7745 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z759,Z4168,Z759,Z759⟩,⟨Z1511,Z5616,Z1511,Z1511⟩,⟨Z2374,(R Z7081 u128 128),Z2374,Z2374⟩,Z3179⟩,⟨⟨(R u82 (R Z935 u66 66) 82),Z4480,(R u82 (R Z935 u66 66) 82),(R u82 (R Z935 u66 66) 82)⟩,⟨Z1625,Z6150,Z1625,Z1625⟩,⟨Z2573,Z7356,Z2573,Z2573⟩,Z3386⟩⟩,⟨⟨⟨Z346,Z3694,Z346,Z346⟩,⟨Z1230,(R Z4789 u8 8),Z1230,Z1230⟩,⟨(R u101 Z1997 101),(R Z6492 u128 128),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2795,(R Z7661 u104 104),Z2795,Z2795⟩⟩,⟨⟨Z656,Z3881,Z656,Z656⟩,⟨(R u91 Z1389 91),Z5120,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2265 108),(R Z6599 u128 128),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z2977 121),(R Z7774 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z778,Z4248,Z778,Z778⟩,⟨Z1528,(R Z5748 u56 56),Z1528,Z1528⟩,⟨(R Z2404 u39 39),Z7126,(R Z2404 u39 39),(R Z2404 u39 39)⟩,(R Z3210 u128 128)⟩,⟨⟨(R u82 Z1016 82),Z4544,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R Z1654 u128 128),(R Z6264 u104 104),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2616 u52 52),Z7395,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3462⟩⟩,⟨⟨⟨(R Z429 u10 10),Z3747,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1248,(R Z4863 u8 8),Z1248,Z1248⟩,⟨Z2117,Z6514,Z2117,Z2117⟩,⟨Z2837,Z7692,Z2837,Z2837⟩⟩,⟨⟨(R u6 Z691 6),(R Z4024 u8 8),(R u6 Z691 6),(R u6 Z691 6)⟩,⟨(R u91 Z1423 91),Z5244,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u37 Z2287 37),(R Z6624 u104 104),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R Z3074 u52 52),(R (R Z7817 u104 104) u128 128),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z807,Z4328,Z807,Z807⟩,⟨Z1545,(R Z5843 u56 56),Z1545,Z1545⟩,⟨Z2435,Z7160,Z2435,Z2435⟩,Z3268⟩,⟨⟨(R u6 Z1111 6),Z4612,(R u6 Z1111 6),(R u6 Z1111 6)⟩,⟨(R (R Z1735 u2 2) u38 38),Z6309,(R (R Z1735 u2 2) u38 38),(R (R Z1735 u2 2) u38 38)⟩,⟨(R u116 Z2681 116),Z7441,(R u116 Z2681 116),(R u116 Z2681 116)⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z3594,(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,⟨(R Z1170 u21 21),Z4692,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z1818,Z6342,Z1818,Z1818⟩,⟨(R u37 Z2706 37),Z7474,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u91 Z550 91),Z3817,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u82 Z1344 82),Z4918,(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨Z2160,(R Z6540 u104 104),Z2160,Z2160⟩,⟨(R u57 Z2919 57),Z7725,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨Z733,Z4116,Z733,Z733⟩,⟨Z1496,Z5472,Z1496,Z1496⟩,⟨Z2345,Z7053,Z2345,Z2345⟩,(R u121 Z3150 121)⟩,⟨⟨Z827,Z4428,Z827,Z827⟩,⟨(R u91 Z1586 91),Z6125,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u57 Z2506 57),Z7341,(R u57 Z2506 57),(R u57 Z2506 57)⟩,Z3352⟩⟩,⟨⟨⟨(R (R u4 (R Z167 u2 2) 4) u8 8),Z3642,(R (R u4 (R Z167 u2 2) 4) u8 8),(R (R u4 (R Z167 u2 2) 4) u8 8)⟩,⟨Z1193,(R Z4758 u8 8),Z1193,Z1193⟩,⟨(R u101 Z1895 101),Z6470,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2771,(R Z7644 u104 104),Z2771,Z2771⟩⟩,⟨⟨(R u108 Z610 108),Z3860,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1374 27),(R Z5053 u56 56),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2251 108),(R Z6567 u128 128),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 Z2949 57),Z7756,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z764,Z4180,Z764,Z764⟩,⟨Z1515,Z5650,Z1515,Z1515⟩,⟨Z2378,(R Z7110 u104 104),Z2378,Z2378⟩,Z3184⟩,⟨⟨(R u27 Z945 27),Z4496,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1629,(R Z6165 u128 128),Z1629,Z1629⟩,⟨(R u116 Z2579 116),(R Z7361 u128 128),(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3432⟩⟩,⟨⟨⟨(R Z350 u69 69),Z3710,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1234,(R Z4816 u8 8),Z1234,Z1234⟩,⟨(R Z2009 u104 104),Z6496,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2802,(R (R Z7666 u104 104) u128 128),Z2802,Z2802⟩⟩,⟨⟨(R Z668 u69 69),(R Z3980 u8 8),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1395 27),Z5135,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2269 108),(R Z6607 u104 104),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z2981 121),(R Z7786 u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z784,Z4272,Z784,Z784⟩,⟨Z1532,Z5771,Z1532,Z1532⟩,⟨Z2414,Z7131,Z2414,Z2414⟩,Z3234⟩,⟨⟨(R u116 (R u82 Z1028 82) 116),Z4560,(R u116 (R u82 Z1028 82) 116),(R u116 (R u82 Z1028 82) 116)⟩,⟨(R Z1658 u128 128),Z6284,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u116 Z2623 116),Z7425,(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z443 65),Z3756,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1252,(R Z4867 u8 8),Z1252,Z1252⟩,⟨(R (R Z2139 u10 10) u44 44),Z6522,(R (R Z2139 u10 10) u44 44),(R (R Z2139 u10 10) u44 44)⟩,⟨Z2843,(R Z7697 u104 104),Z2843,Z2843⟩⟩,⟨⟨Z701,(R (R Z4036 u8 8) u56 56),Z701,Z701⟩,⟨(R u91 Z1427 91),Z5256,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u37 Z2296 37),(R (R Z6628 u104 104) u128 128),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u108 Z3094 108),(R Z7841 u128 128),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z811,Z4344,Z811,Z811⟩,⟨Z1550,(R Z5849 u56 56),Z1550,Z1550⟩,⟨Z2443,Z7295,Z2443,Z2443⟩,Z3276⟩,⟨⟨(R u85 Z1123 85),Z4628,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R Z1760 u66 66),Z6313,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u116 Z2686 116),(R Z7445 u104 104),(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3613,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 Z1177 85),Z4708,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u4 Z1831 4),Z6450,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u101 Z2729 101),(R Z7482 u128 128),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u91 Z558 91),Z3823,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u74 Z1349 74),Z4979,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2188,Z6548,Z2188,Z2188⟩,⟨(R u121 Z2931 121),(R Z7733 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z749,Z4140,Z749,Z749⟩,⟨Z1503,Z5550,Z1503,Z1503⟩,⟨(R Z2353 u38 38),(R Z7060 u104 104),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3166⟩,⟨⟨(R u82 Z920 82),Z4448,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u91 Z1596 91),Z6134,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2547,(R Z7345 u104 104),Z2547,Z2547⟩,Z3373⟩⟩,⟨⟨⟨(R (R u6 (R (R Z272 u2 2) u5 5) 6) u38 38),Z3661,(R (R u6 (R (R Z272 u2 2) u5 5) 6) u38 38),(R (R u6 (R (R Z272 u2 2) u5 5) 6) u38 38)⟩,⟨Z1202,(R Z4767 u8 8),Z1202,Z1202⟩,⟨(R u101 Z1901 101),Z6481,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2778 u38 38),Z7650,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z622,Z3864,Z622,Z622⟩,⟨(R u91 Z1380 91),Z5070,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2255 108),Z6578,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z2953 57),Z7761,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z770,Z4192,Z770,Z770⟩,⟨Z1520,Z5690,Z1520,Z1520⟩,⟨Z2382,Z7116,Z2382,Z2382⟩,Z3201⟩,⟨⟨(R u91 Z971 91),Z4512,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1634,Z6247,Z1634,Z1634⟩,⟨(R u116 (R u82 Z2583 82) 116),(R Z7372 u104 104),(R u116 (R u82 Z2583 82) 116),(R u116 (R u82 Z2583 82) 116)⟩,Z3437⟩⟩,⟨⟨⟨(R (R (R Z401 u68 68) u70 70) u104 104),Z3716,(R (R (R Z401 u68 68) u70 70) u104 104),(R (R (R Z401 u68 68) u70 70) u104 104)⟩,⟨Z1238,(R Z4842 u8 8),Z1238,Z1238⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),(R Z6501 u104 104),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56)⟩,⟨Z2806,(R Z7677 u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u6 Z673 6),(R Z3992 u8 8),(R u6 Z673 6),(R u6 Z673 6)⟩,⟨(R u27 Z1399 27),(R Z5174 u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2273 108),(R Z6612 u104 104),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7805 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z793,Z4288,Z793,Z793⟩,⟨Z1537,Z5782,Z1537,Z1537⟩,⟨Z2427,(R Z7136 u128 128),Z2427,Z2427⟩,Z3257⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R Z4576 u56 56),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z6289 u128 128),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2639,Z7431,Z2639,Z2639⟩,Z3509⟩⟩,⟨⟨⟨(R u74 Z504 74),Z3775,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4886 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2144 108),Z6528,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z2855,Z7703,Z2855,Z2855⟩⟩,⟨⟨(R u74 Z709 74),Z4052,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1457,(R Z5294 u56 56),Z1457,Z1457⟩,⟨(R u101 Z2311 101),Z6663,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z3110 57),(R Z7852 u128 128),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z815,Z4364,Z815,Z815⟩,⟨(R u27 Z1554 27),Z5882,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2450,(R Z7299 u104 104),Z2450,Z2450⟩,(R Z3285 u56 56)⟩,⟨⟨(R u85 Z1130 85),Z4648,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1765,(R Z6319 u104 104),Z1765,Z1765⟩,⟨(R u116 Z2690 116),Z7451,(R u116 Z2690 116),(R u116 Z2690 116)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3619,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1182,Z4724,Z1182,Z1182⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6457,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u101 Z2738 101),Z7634,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u4 Z582 4),Z3833,(R u4 Z582 4),(R u4 Z582 4)⟩,⟨(R u82 (R u74 Z1353 74) 82),Z4997,(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,⟨(R u108 Z2197 108),Z6558,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2939 121),Z7739,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z754,Z4156,Z754,Z754⟩,⟨Z1507,Z5593,Z1507,Z1507⟩,⟨Z2368,Z7072,Z2368,Z2368⟩,Z3173⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),Z4464,(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨Z1608,(R Z6140 u104 104),Z1608,Z1608⟩,⟨(R (R Z2565 u18 18) u52 52),Z7351,(R (R Z2565 u18 18) u52 52),(R (R Z2565 u18 18) u52 52)⟩,Z3380⟩⟩,⟨⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3670,(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4775 u8 8),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u101 Z1939 101),Z6488,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2788,Z7655,Z2788,Z2788⟩⟩,⟨⟨(R Z643 u5 5),Z3875,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1384 91),Z5085,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2261 108),Z6593,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z2973 121),(R Z7768 u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z774,Z4228,Z774,Z774⟩,⟨Z1524,Z5716,Z1524,Z1524⟩,⟨Z2392,(R Z7120 u104 104),Z2392,Z2392⟩,(R Z3205 u128 128)⟩,⟨⟨Z989,Z4528,Z989,Z989⟩,⟨Z1644,Z6258,Z1644,Z1644⟩,⟨(R u82 Z2587 82),Z7383,(R u82 Z2587 82),(R u82 Z2587 82)⟩,Z3446⟩⟩,⟨⟨⟨(R (R (R Z405 u68 68) u70 70) u104 104),Z3722,(R (R (R Z405 u68 68) u70 70) u104 104),(R (R (R Z405 u68 68) u70 70) u104 104)⟩,⟨Z1244,(R Z4857 u8 8),Z1244,Z1244⟩,⟨(R u121 Z2093 121),Z6509,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R (R Z2829 u39 39) u56 56),(R Z7686 u128 128),(R (R Z2829 u39 39) u56 56),(R (R Z2829 u39 39) u56 56)⟩⟩,⟨⟨Z681,(R Z4008 u8 8),Z681,Z681⟩,⟨(R u27 Z1403 27),(R Z5189 u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u37 Z2278 37),(R Z6620 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7810 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z802 u8 8),Z4304,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1541,(R Z5819 u56 56),Z1541,Z1541⟩,⟨Z2431,(R Z7147 u104 104),Z2431,Z2431⟩,(R Z3262 u128 128)⟩,⟨⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z4592,(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6304,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2677 116),Z7435,(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3515⟩⟩,⟨⟨⟨(R u74 (R Z510 u66 66) 74),Z3783,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4898 u8 8) u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u74 Z2150 74),(R Z6532 u128 128),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u116 Z2886 116),(R Z7709 u104 104),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R Z721 u70 70),Z4072,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u85 Z1475 85),Z5310,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u101 Z2320 101),Z6678,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z3132 121)⟩,⟨⟨Z819,Z4384,Z819,Z819⟩,⟨(R u27 Z1564 27),Z5946,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u108 Z2462 108),Z7305,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3321⟩,⟨⟨(R u82 Z1139 82),Z4664,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R Z1788 u39 39),Z6329,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u116 Z2694 116),Z7458,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3574⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37536 ok37536)
