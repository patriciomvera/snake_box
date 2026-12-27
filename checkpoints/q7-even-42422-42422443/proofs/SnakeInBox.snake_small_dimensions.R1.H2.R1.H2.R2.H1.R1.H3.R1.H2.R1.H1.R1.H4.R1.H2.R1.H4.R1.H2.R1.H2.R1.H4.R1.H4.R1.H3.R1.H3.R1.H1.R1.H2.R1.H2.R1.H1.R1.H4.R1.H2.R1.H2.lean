import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s20849 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1035940073407561804) (lf 90117) (lf 90117)) (node (lf 97318524510375) (lf 1144027563506122806) (lf 97318524510375) (lf 97318524510375)) (node (lf 120960373571738) (lf 7969786150348663422988) (lf 120960373571738) (lf 120960373571738)) (lf 1720444884832141422)) (node (node (lf 7379454317793767374980) (lf 1144039658738401380) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 69823216672815) (lf 963883578277150798) (lf 69823216672815) (lf 69823216672815)) (node (lf 9003074083391570215076) (lf 87970862596116) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3260741)) (node (node (lf 7748434236364146507923) (lf 16643981370) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 13893198019) (lf 15234859020) (lf 13893198019) (lf 13893198019)) (node (lf 1859755) (lf 7969741125347505913888) (lf 1859755) (lf 1859755)) (lf 3473789)) (node (node (lf 15369281699) (lf 1144009971319881774) (lf 15369281699) (lf 15369281699)) (node (lf 132506252353681) (lf 1022435873809694758) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023669) (lf 8117540274411494113342) (lf 2023669) (lf 2023669)) (lf 1144009971924451374))) (node (node (node (lf 1335435) (lf 113258019799045) (lf 1335435) (lf 1335435)) (node (lf 1369155862660448272) (lf 1144039658134208566) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 2089185) (lf 7969660050658608447502) (lf 2089185) (lf 2089185)) (lf 3260681)) (node (node (lf 9887797105876965343236) (lf 1144050653720461432) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1613893) (lf 1080990361923141716) (lf 1613893) (lf 1613893)) (node (lf 9076870067985174806694) (lf 8117450179329202356244) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424599)) (node (node (lf 1253401) (lf 126457662455886) (lf 1253401) (lf 1253401)) (node (lf 114912724082829) (lf 1022431474555158548) (lf 114912724082829) (lf 114912724082829)) (node (lf 1957999) (lf 114359947362336) (lf 1957999) (lf 1957999)) (lf 11678048302)) (node (node (lf 3825541159) (lf 8265105211006091182126) (lf 3825541159) (lf 3825541159)) (node (lf 51133264076869) (lf 972881979761164350) (lf 51133264076869) (lf 51133264076869)) (node (lf 7852564565) (lf 120960238452816) (lf 7852564565) (lf 7852564565)) (lf 131950321729588))) (node (node (node (lf 188423) (lf 9060712532) (lf 188423) (lf 188423)) (node (lf 3959873587) (lf 1008923970718318650) (lf 3959873587) (lf 3959873587)) (node (lf 15101305049) (lf 90169483231246) (lf 15101305049) (lf 15101305049)) (lf 3277089)) (node (node (lf 3288473615) (lf 475188) (lf 3288473615) (lf 3288473615)) (node (lf 7896134315035445444742) (lf 9371972927815693402198) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132506789404873) (lf 7674593214670058078230) (lf 132506789404873) (lf 132506789404873)) (lf 3424615)) (node (node (lf 12416393365) (lf 131955757547606) (lf 12416393365) (lf 12416393365)) (node (lf 12322920481182758551622) (lf 1022413882771505178) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16040911055) (lf 7674674288259443916838) (lf 16040911055) (lf 16040911055)) (lf 15301640197)) (node (node (lf 15637881001) (lf 139646432919604) (lf 15637881001) (lf 15637881001)) (node (lf 16577667287) (lf 15235481688) (lf 16577667287) (lf 16577667287)) (lf 16712130791) (lf 125353251864630))) (node (node (node (lf 79791760605869320014184452) (lf 1026943869269082208) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1515577) (lf 8486466156383682871372) (lf 1515577) (lf 1515577)) (node (lf 1859779) (lf 108861181181966) (lf 1859779) (lf 1859779)) (lf 3424565)) (node (node (lf 14027071633) (lf 14362001462) (lf 14027071633) (lf 14027071633)) (node (lf 13490512069) (lf 9372026979807314968678) (lf 13490512069) (lf 13490512069)) (node (lf 893027) (lf 6789140494130157486106) (lf 893027) (lf 893027)) (lf 3391859)) (node (node (lf 6241394701) (lf 136354877866086) (lf 6241394701) (lf 6241394701)) (node (lf 62127843434569) (lf 1022438072430329888) (lf 62127843434569) (lf 62127843434569)) (node (lf 1085498367919587536) (lf 104465416306736) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 17046757502)) (node (node (lf 1450125) (lf 1080989262411497524) (lf 1450125) (lf 1450125)) (node (lf 136904298930391) (lf 6124994649384040972300) (lf 136904298930391) (lf 136904298930391)) (lf 1121531563521933528) (lf 125351036928005)))) (node (node (node (node (lf 548875) (lf 112158508154885) (lf 548875) (lf 548875)) (node (lf 131404458746023) (lf 131948912214070) (lf 131404458746023) (lf 131404458746023)) (node (lf 6510321749) (lf 8117450174931155845132) (lf 6510321749) (lf 6510321749)) (lf 14093884496544902529086)) (node (node (lf 1812062219) (lf 1117019160485757030) (lf 1812062219) (lf 1812062219)) (node (lf 1564849) (lf 1026938369496236116) (lf 1564849) (lf 1564849)) (node (lf 108203214782563847118798886) (lf 7231862348601457147924) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3260743)) (node (node (lf 83418980840614172431630340) (lf 13690896460) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1679437) (lf 936826794463068174) (lf 1679437) (lf 1679437)) (node (lf 7584194661) (lf 7969786161343779700768) (lf 7584194661) (lf 7584194661)) (lf 3383707)) (node (node (lf 56628540153895) (lf 1144009971319914542) (lf 56628540153895) (lf 56628540153895)) (node (lf 8855446076609906966672) (lf 1022418282294476848) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2023635) (lf 7674737355146901635140) (lf 2023635) (lf 2023635)) (lf 8925954100))) (node (node (node (lf 1597603) (lf 125353251864660) (lf 1597603) (lf 1597603)) (node (lf 11879702697) (lf 1144050653250650166) (lf 11879702697) (lf 11879702697)) (node (lf 2089175) (lf 6124994650483552600078) (lf 2089175) (lf 2089175)) (lf 3244301)) (node (node (lf 1171471) (lf 11677417518) (lf 1171471) (lf 1171471)) (node (lf 97926681079912863791333380) (lf 1117024657037197396) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731273498665) (lf 114359142055956) (lf 57731273498665) (lf 57731273498665)) (lf 3277145)) (node (node (lf 5972893719) (lf 139651802185806) (lf 5972893719) (lf 5972893719)) (node (lf 121510062301325) (lf 9932922900) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584210991) (lf 7674593222366639472676) (lf 7584210991) (lf 7584210991)) (lf 1089590)) (node (node (lf 7046766629) (lf 9371954891426951331886) (lf 7046766629) (lf 7046766629)) (node (lf 102762974726248130400632900) (lf 1022431477910601798) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16645005540) (lf 127558113624156) (lf 16645005540) (lf 16645005540)) (lf 8926494772))) (node (node (node (lf 1237127) (lf 1008923970718318599) (lf 1237127) (lf 1237127)) (node (lf 29140480991253) (lf 1144037459110920250) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101272225) (lf 91268994875406) (lf 15101272225) (lf 15101272225)) (lf 3227943)) (node (node (lf 5435957261) (lf 14362001460) (lf 5435957261) (lf 5435957261)) (node (lf 8486466157489704943750) (lf 8486529217773582450784) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789388489) (lf 101165136543766) (lf 132506789388489) (lf 132506789388489)) (lf 3228009)) (node (node (lf 14564139161) (lf 125359358771296) (lf 14564139161) (lf 14564139161)) (node (lf 114912858300559) (lf 1022435873004388378) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040714415) (lf 7674701309857208188966) (lf 16040714415) (lf 16040714415)) (lf 15436144742)) (node (node (lf 1433771) (lf 1144026463994478644) (lf 1433771) (lf 1433771)) (node (lf 14430036119) (lf 15571116136) (lf 14430036119) (lf 14430036119)) (lf 16577781975) (lf 8926494774))) (node (node (node (lf 1384583) (lf 1144037459580928096) (lf 1384583) (lf 1384583)) (node (lf 11511025036863824265240) (lf 8855464088253328293964) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 107598678076773038304280644) (lf 127552879132686) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3473719)) (node (node (lf 1543675923) (lf 16107044918) (lf 1543675923) (lf 1543675923)) (node (lf 14027399365) (lf 1022395190134030348) (lf 14027399365) (lf 14027399365)) (node (lf 909355) (lf 7969786158045244817434) (lf 909355) (lf 909355)) (lf 3539315)) (node (node (lf 1297089471455625232) (lf 16107143280) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 101553310987325458780586000) (lf 1022408385884373028) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1085498367650955440) (lf 118759067680816) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 918829990421299246)) (node (node (lf 15906152589) (lf 1117019159478976564) (lf 15906152589) (lf 15906152589)) (node (lf 136904298930329) (lf 7969687071156861091852) (lf 136904298930329) (lf 136904298930329)) (lf 1121531562716496056) (lf 131950321729594)))) (node (node (node (node (lf 1204357) (lf 113258758045774) (lf 1204357) (lf 1204357)) (node (lf 8781442908838841073806) (lf 1117010363385823286) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 68725718556749) (lf 114358605185036) (lf 68725718556749) (lf 68725718556749)) (lf 3162371)) (node (node (lf 13624254603) (lf 1144040758250029158) (lf 13624254603) (lf 13624254603)) (node (lf 1515681) (lf 1035951066443415636) (lf 1515681) (lf 1515681)) (node (lf 135805324288167) (lf 91269397528596) (lf 135805324288167) (lf 135805324288167)) (lf 3440975)) (node (node (lf 10201768068) (lf 131955086458956) (lf 10201768068) (lf 10201768068)) (node (lf 44535388872717) (lf 1022399588717477908) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693645) (lf 104464342564896) (lf 7315693645) (lf 7315693645)) (lf 3506559)) (node (node (lf 783718705347707014) (lf 9371864819434403758126) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5704933443) (lf 1022435874480783408) (lf 5704933443) (lf 5704933443)) (node (lf 2007157) (lf 120959433146436) (lf 2007157) (lf 2007157)) (lf 5637570565))) (node (node (node (lf 172037) (lf 126452897726548) (lf 172037) (lf 172037)) (node (lf 16174686377) (lf 1144026463994478650) (lf 16174686377) (lf 16174686377)) (node (lf 53332555800657) (lf 7010456380421731205134) (lf 53332555800657) (lf 53332555800657)) (lf 3326223)) (node (node (lf 783705509597364358) (lf 117659421818926) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1026930679425286276) (lf 139646433460308) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129454227529) (lf 6125012669280108625942) (lf 62129454227529) (lf 62129454227529)) (lf 3473761)) (node (node (lf 3825475609) (lf 15435874388) (lf 3825475609) (lf 3825475609)) (node (lf 8117504253868195217548) (lf 1022413882503069718) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523735119) (lf 96768029491236) (lf 8523735119) (lf 8523735119)) (lf 13825064965)) (node (node (lf 11342766245) (lf 9371981913024715604014) (lf 11342766245) (lf 11342766245)) (node (lf 102762974726248130400518164) (lf 15235334214) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 8121147447) (lf 8925954102))) (node (node (node (lf 204807) (lf 1035945571099918422) (lf 204807) (lf 204807)) (node (lf 31339772796951) (lf 139646433460282) (lf 31339772796951) (lf 31339772796951)) (node (lf 123709622460577) (lf 8560081961807954444302) (lf 123709622460577) (lf 123709622460577)) (lf 3457327)) (node (node (lf 9731956877) (lf 16107044916) (lf 9731956877) (lf 9731956877)) (node (lf 5973286983) (lf 1080987064193646688) (lf 5973286983) (lf 5973286983)) (node (lf 136905372803241) (lf 7969885235038023893014) (lf 136905372803241) (lf 136905372803241)) (lf 3457387)) (node (node (lf 2214813717) (lf 15033401440) (lf 2214813717) (lf 2214813717)) (node (lf 14027448463) (lf 1022407286104293408) (lf 14027448463) (lf 14027448463)) (node (lf 62129454063665) (lf 108862791794726) (lf 62129454063665) (lf 62129454063665)) (lf 16643981317)) (node (node (lf 11745452171) (lf 136347495596084) (lf 11745452171) (lf 11745452171)) (node (lf 1777753) (lf 7969633027961332547596) (lf 1777753) (lf 1777753)) (lf 13872496543863466164280) (lf 139647037456438))) (node (node (node (lf 1384581) (lf 1080989263955099748) (lf 1384581) (lf 1384581)) (node (lf 136351858360472) (lf 9150666036628746534988) (lf 136351858360472) (lf 136351858360472)) (node (lf 134705812644037) (lf 82473304375316) (lf 134705812644037) (lf 134705812644037)) (lf 3359035)) (node (node (lf 10403094675) (lf 13690830906) (lf 10403094675) (lf 10403094675)) (node (lf 15638077641) (lf 1022407284762116108) (lf 15638077641) (lf 15638077641)) (node (lf 1958125) (lf 8117504225823265783834) (lf 1958125) (lf 1958125)) (lf 3424633)) (node (node (lf 2617548835) (lf 17046683772) (lf 2617548835) (lf 2617548835)) (node (lf 132506252353743) (lf 1044959919126413348) (lf 132506252353743) (lf 132506252353743)) (node (lf 958547) (lf 104465953177656) (lf 958547) (lf 958547)) (lf 95666572001326)) (node (node (lf 26941189349415) (lf 139646433460276) (lf 26941189349415) (lf 26941189349415)) (node (lf 1117012018962432152) (lf 7674566187574735667212) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 1007675) (lf 927853678659469317)))) (node (node (node (node (lf 1204359) (lf 1080977167783411717) (lf 1204359) (lf 1204359)) (node (lf 62125695688745) (lf 123153624596534) (lf 62125695688745) (lf 62125695688745)) (node (lf 15101305037) (lf 127552744914956) (lf 15101305037) (lf 15101305037)) (lf 3383707)) (node (node (lf 7453250302387237781643) (lf 1144046255808168048) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4765294659) (lf 1080989262411497556) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266394310) (lf 7969822183543728963604) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3375445)) (node (node (lf 83573018345606) (lf 13825114190) (lf 83573018345606) (lf 83573018345606)) (node (lf 100344237589254090412032012) (lf 1022408384810631188) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1974509) (lf 7969885240535582031904) (lf 1974509) (lf 1974509)) (lf 9060384773)) (node (node (lf 1035923583015338118) (lf 1026916379263664174) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1728659) (lf 1022421581366280248) (lf 1728659) (lf 1728659)) (node (lf 8121131061) (lf 118760544075846) (lf 8121131061) (lf 8121131061)) (lf 125351036878853))) (node (node (node (lf 1220741) (lf 136348368306260) (lf 1220741) (lf 1220741)) (node (lf 16174686377) (lf 125351037141050) (lf 16174686377) (lf 16174686377)) (node (lf 1585320401323098192) (lf 7674566188674247294990) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3227927)) (node (node (lf 927837190347636870) (lf 136351119769646) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 56630687948871) (lf 9371954913417183887446) (lf 56630687948871) (lf 56630687948871)) (node (lf 108807751488355205353373736) (lf 6789122477532624715798) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3424613)) (node (node (lf 10805780631) (lf 17046683732) (lf 10805780631) (lf 10805780631)) (node (lf 8707854109071898083468) (lf 1022438071759241238) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114734831) (lf 6789194543922755797030) (lf 17114734831) (lf 17114734831)) (lf 1106004)) (node (node (lf 12416524453) (lf 5637586996) (lf 12416524453) (lf 12416524453)) (node (lf 12618104419557713788950) (lf 15235416144) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 7986798679) (lf 5637586949))) (node (node (node (lf 335877) (lf 1117010364258517078) (lf 335877) (lf 335877)) (node (lf 30239992635415) (lf 1035940071327039564) (lf 30239992635415) (lf 30239992635415)) (node (lf 811075) (lf 8117423154432903200782) (lf 811075) (lf 811075)) (lf 3260721)) (node (node (lf 10805715085) (lf 475190) (lf 10805715085) (lf 10805715085)) (node (lf 7047028805) (lf 9371981942711529554020) (lf 7047028805) (lf 7047028805)) (node (lf 9150634525732254580904) (lf 120956346138646) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3441009)) (node (node (lf 6241345557) (lf 136354743648356) (lf 6241345557) (lf 6241345557)) (node (lf 8781587041621250719886) (lf 1022424878290599968) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507191877809) (lf 127554489745446) (lf 132507191877809) (lf 132507191877809)) (lf 1106044)) (node (node (lf 11476967565) (lf 117656066375732) (lf 11476967565) (lf 11476967565)) (node (lf 66526963769431) (lf 6789068428839538032652) (lf 66526963769431) (lf 66526963769431)) (lf 136905641238745) (lf 8926167098))) (node (node (node (lf 1646737) (lf 125352647884805) (lf 1646737) (lf 1646737)) (node (lf 1564735) (lf 1080977167783460942) (lf 1564735) (lf 1564735)) (node (lf 9003074085041039229124) (lf 84672327663636) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3522875)) (node (node (lf 12013723795) (lf 15033172026) (lf 12013723795) (lf 12013723795)) (node (lf 13893214411) (lf 1022431474018287628) (lf 13893214411) (lf 13893214411)) (node (lf 1958115) (lf 127553684439066) (lf 1958115) (lf 1958115)) (lf 3375485)) (node (node (lf 12013854883) (lf 95663149203502) (lf 12013854883) (lf 12013854883)) (node (lf 132506252353741) (lf 1022421580158320678) (lf 132506252353741) (lf 132506252353741)) (node (lf 811091) (lf 120958627840056) (lf 811091) (lf 811091)) (lf 1080959577006932014)) (node (node (lf 34637904994319) (lf 1144026463994478646) (lf 34637904994319) (lf 34637904994319)) (node (lf 1810635) (lf 7010510422517748121612) (lf 1810635) (lf 1810635)) (lf 1711436586065690716) (lf 963882479503720524))))) (node (node (node (node (node (lf 286727) (lf 1035940073541779532) (lf 286727) (lf 286727)) (node (lf 97318524510351) (lf 123151745450038) (lf 97318524510351) (lf 97318524510351)) (node (lf 1810525) (lf 96766418878476) (lf 1810525) (lf 1810525)) (lf 14093884496544902529086)) (node (node (lf 1006739467) (lf 1080990363332509798) (lf 1006739467) (lf 1006739467)) (node (lf 17114325167) (lf 8412724217184495861838) (lf 17114325167) (lf 17114325167)) (node (lf 1892455) (lf 6493992585651732906004) (lf 1892455) (lf 1892455)) (lf 3342661)) (node (node (lf 1220629) (lf 1015866) (lf 1220629) (lf 1220629)) (node (lf 1695947) (lf 1022398488803180558) (lf 1695947) (lf 1695947)) (node (lf 1663147) (lf 91270202834976) (lf 1663147) (lf 1663147)) (lf 3506557)) (node (node (lf 15369314469) (lf 1008901980485533742) (lf 15369314469) (lf 15369314469)) (node (lf 8855446076609906966728) (lf 1022438072832983078) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2007267) (lf 118760007204926) (lf 2007267) (lf 2007267)) (lf 3624304645))) (node (node (node (lf 1597579) (lf 113258624155726) (lf 1597579) (lf 1597579)) (node (lf 1450159) (lf 1117019159478976566) (lf 1450159) (lf 1450159)) (node (lf 15101255887) (lf 8117234003248553295886) (lf 15101255887) (lf 15101255887)) (lf 3293449)) (node (node (lf 13758472331) (lf 139646903238780) (lf 13758472331) (lf 13758472331)) (node (lf 55531042054213) (lf 1117019159478976596) (lf 55531042054213) (lf 55531042054213)) (node (lf 1908841) (lf 107762072190996) (lf 1908841) (lf 1908841)) (lf 3473751)) (node (node (lf 1677910037) (lf 131955220676686) (lf 1677910037) (lf 1677910037)) (node (lf 121509793849485) (lf 1022435872601735188) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584211047) (lf 118757993938976) (lf 7584211047) (lf 7584211047)) (lf 425989)) (node (node (lf 7046766631) (lf 9371909855430677545006) (lf 7046766631) (lf 7046766631)) (node (lf 51133264076821) (lf 15235268670) (lf 51133264076821) (lf 51133264076821)) (node (lf 7852564533) (lf 127557308317776) (lf 7852564533) (lf 7852564533)) (lf 136348368306228))) (node (node (node (lf 319495) (lf 139646903238740) (lf 319495) (lf 319495)) (node (lf 3691405347) (lf 1026943867054456890) (lf 3691405347) (lf 3691405347)) (node (lf 15101305041) (lf 7674593210272011567118) (lf 15101305041) (lf 15101305041)) (lf 3227941)) (node (node (lf 5435957263) (lf 13690830900) (lf 5435957263) (lf 5435957263)) (node (lf 8486430125394151096454) (lf 1035945570361720918) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789404841) (lf 91269531746326) (lf 132506789404841) (lf 132506789404841)) (lf 3457383)) (node (node (lf 14563877013) (lf 136353804124246) (lf 14563877013) (lf 14563877013)) (node (lf 100949364581849158054887438) (lf 1022418280818081818) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16040911023) (lf 7969822193439333613606) (lf 16040911023) (lf 16040911023)) (lf 15301927012)) (node (node (lf 1400875) (lf 112155823800372) (lf 1400875) (lf 1400875)) (node (lf 14564384919) (lf 1044959922884509788) (lf 14564384919) (lf 14564384919)) (lf 16712130775) (lf 126452763508790))) (node (node (node (lf 1106053) (lf 1026943869403299936) (lf 1106053) (lf 1106053)) (node (lf 66524279136309) (lf 8412724216084984234060) (lf 66524279136309) (lf 66524279136309)) (node (lf 1859747) (lf 114358739402766) (lf 1859747) (lf 1859747)) (lf 3522869)) (node (node (lf 14027202705) (lf 15033172022) (lf 14027202705) (lf 14027202705)) (node (lf 14027399367) (lf 1117019159747559526) (lf 14027399367) (lf 14027399367)) (node (lf 893003) (lf 90170288537626) (lf 893003) (lf 893003)) (lf 3424627)) (node (node (lf 6241296397) (lf 15436054630) (lf 6241296397) (lf 6241296397)) (node (lf 62128917192783) (lf 1044959918857977888) (lf 62128917192783) (lf 62128917192783)) (node (lf 1085498367919587504) (lf 107763951239216) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 95666437521454)) (node (node (lf 15906250893) (lf 1117018059967332404) (lf 15906250893) (lf 15906250893)) (node (lf 136903762043081) (lf 7010438364923710062604) (lf 136903762043081) (lf 136903762043081)) (lf 1121531563521933496) (lf 125353251864634)))) (node (node (node (node (lf 286739) (lf 1144026464464650316) (lf 286739) (lf 286739)) (node (lf 131404458745999) (lf 139646433132598) (lf 131404458745999) (lf 131404458745999)) (node (lf 68725987057741) (lf 107761535320076) (lf 68725987057741) (lf 68725987057741)) (lf 17114783935)) (node (node (lf 9597722763) (lf 126452763689062) (lf 9597722763) (lf 9597722763)) (node (lf 1564833) (lf 1035945568885194836) (lf 1564833) (lf 1564833)) (node (lf 108203214782563297027211302) (lf 8117306064141126238228) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3342663)) (node (node (lf 83572884127876) (lf 117661435084876) (lf 83572884127876) (lf 83572884127876)) (node (lf 51132458688581) (lf 1022431474152505358) (lf 51132458688581) (lf 51132458688581)) (node (lf 8389533805) (lf 96767761055776) (lf 8389533805) (lf 8389533805)) (lf 3408255)) (node (node (lf 56628540137507) (lf 7600977388355065577518) (lf 56628540137507) (lf 56628540137507)) (node (lf 8855446076609906933904) (lf 1022424879364341808) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1859795) (lf 7969885260326791331908) (lf 1859795) (lf 1859795)) (lf 112155286732805))) (node (node (node (lf 7158066364012550996100) (lf 125351037140999) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879702673) (lf 139646433460278) (lf 11879702673) (lf 11879702673)) (node (lf 2089167) (lf 7305586271203111387150) (lf 2089167) (lf 2089167)) (lf 3162383)) (node (node (lf 9961448974183116652550) (lf 112161863598126) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 125907840344261) (lf 131949717749844) (lf 125907840344261) (lf 125907840344261)) (node (lf 66528037642343) (lf 118757188632596) (lf 66528037642343) (lf 66528037642343)) (lf 3318163)) (node (node (lf 2214797333) (lf 14362001492) (lf 2214797333) (lf 2214797333)) (node (lf 130306155323533) (lf 15234924564) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735143) (lf 91270471270436) (lf 8523735143) (lf 8523735143)) (lf 1105974)) (node (node (lf 3825606697) (lf 1026916380874407982) (lf 3825606697) (lf 3825606697)) (node (lf 102762089264516544363790356) (lf 1022435875957178438) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 8523817079) (lf 139646903238708))) (node (node (node (lf 1368199) (lf 1026938369496236039) (lf 1368199) (lf 1368199)) (node (lf 31339638464533) (lf 125352647884858) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101206689) (lf 7674638246268285353998) (lf 15101206689) (lf 15101206689)) (lf 3260711)) (node (node (lf 3288604689) (lf 15033172020) (lf 3288604689) (lf 3288604689)) (node (lf 1646665) (lf 1026943868665102432) (lf 1646665) (lf 1646665)) (node (lf 136904835899593) (lf 7674701301061115166742) (lf 136904835899593) (lf 136904835899593)) (lf 3309929)) (node (node (lf 1269787) (lf 126458870415456) (lf 1269787) (lf 1269787)) (node (lf 14027448519) (lf 1022438072027676698) (lf 14027448519) (lf 14027448519)) (node (lf 9372026984762097385646) (lf 8117423167627042734118) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 16107044869)) (node (node (lf 1400995) (lf 113258019799092) (lf 1400995) (lf 1400995)) (node (lf 16577650839) (lf 5903597691702104670220) (lf 16577650839) (lf 16577650839)) (lf 2039929) (lf 139646432886789))) (node (node (node (lf 1646727) (lf 1035953267547095140) (lf 1646727) (lf 1646727)) (node (lf 11511308765289750265880) (lf 9150611993433217990732) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 107598678076773038304280612) (lf 5903633724897170210836) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3522871)) (node (node (lf 1812111379) (lf 16643981366) (lf 1812111379) (lf 1812111379)) (node (lf 14564270277) (lf 1022398488668962828) (lf 14564270277) (lf 14564270277)) (node (lf 811051) (lf 96767358402586) (lf 811051) (lf 811051)) (lf 3252619)) (node (node (lf 15100813465) (lf 139654083887216) (lf 15100813465) (lf 15100813465)) (node (lf 101553901283135817486237712) (lf 1022413883442593828) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1085497268139327664) (lf 120958090969136) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 927837189676056622)) (node (node (lf 1941645) (lf 126452159529012) (lf 1941645) (lf 1941645)) (node (lf 1117015867454570696) (lf 8117261023746805940236) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 1121530463204868280) (lf 136348368306234)))) (node (node (node (node (lf 1335429) (lf 1008919575154917454) (lf 1335429) (lf 1335429)) (node (lf 8781505959783715651726) (lf 1144031961552699446) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6241820749) (lf 118756651761676) (lf 6241820749) (lf 6241820749)) (lf 3416479)) (node (node (lf 10403045515) (lf 131949717749765) (lf 10403045515) (lf 10403045515)) (node (lf 1450145) (lf 123153624596564) (lf 1450145) (lf 1450145)) (node (lf 128108608413863) (lf 7969786154746709934100) (lf 128108608413863) (lf 128108608413863)) (lf 3457359)) (node (node (lf 1237015) (lf 136353133035596) (lf 1237015) (lf 1237015)) (node (lf 51132727140365) (lf 1022401787740766228) (lf 51132727140365) (lf 51132727140365)) (node (lf 8389501005) (lf 7969876233336327274528) (lf 8389501005) (lf 8389501005)) (lf 3539327)) (node (node (lf 8486285992611741450374) (lf 927837186387722286) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5704933395) (lf 1022438073504071728) (lf 5704933395) (lf 5704933395)) (node (lf 8389599349) (lf 127556503011396) (lf 8389599349) (lf 8389599349)) (lf 8926167092))) (node (node (node (lf 303109) (lf 131950321729620) (lf 303109) (lf 303109)) (node (lf 1450129) (lf 1026933971449659450) (lf 1450129) (lf 1450129)) (node (lf 53332555800609) (lf 7969687072256372719630) (lf 53332555800609) (lf 53332555800609)) (lf 3277077)) (node (node (lf 927820697673220230) (lf 123156980039726) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1026932878448541828) (lf 8486511197877514797142) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66528037642313) (lf 7010456384819777716246) (lf 66528037642313) (lf 66528037642313)) (lf 3490145)) (node (node (lf 5972959257) (lf 16107044948) (lf 5972959257) (lf 5972959257)) (node (lf 8707800064226900869260) (lf 1022418280549646358) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735087) (lf 8560118002699601379364) (lf 8523735087) (lf 8523735087)) (lf 13825531982)) (node (node (lf 11879653543) (lf 9372026949020989390894) (lf 11879653543) (lf 11879653543)) (node (lf 1761367) (lf 1022435876628267088) (lf 1761367) (lf 1761367)) (lf 8523800679) (lf 112155286749189))) (node (node (node (lf 335879) (lf 1080981567239487574) (lf 335879) (lf 335879)) (node (lf 34638441930791) (lf 963882476215369804) (lf 34638441930791) (lf 34638441930791)) (node (lf 1013430876934635680) (lf 96766553096206) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3178801)) (node (node (lf 10805715087) (lf 16643981364) (lf 10805715087) (lf 10805715087)) (node (lf 7047028807) (lf 1144037459111149664) (lf 7047028807) (lf 7047028807)) (node (lf 9150666052579048063176) (lf 108861718052886) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3285391)) (node (node (lf 2214813709) (lf 139653010145376) (lf 2214813709) (lf 2214813709)) (node (lf 13893198023) (lf 1022408385615937568) (lf 13893198023) (lf 13893198023)) (node (lf 13577312605488510992464) (lf 114360350015526) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 16643981319)) (node (node (lf 1450155) (lf 8322187316) (lf 1450155) (lf 1450155)) (node (lf 53332287348821) (lf 78074720927756) (lf 53332287348821) (lf 53332287348821)) (lf 13872496543863466033208) (lf 112155286781957))) (node (node (node (lf 1646725) (lf 1117018060839911524) (lf 1646725) (lf 1646725)) (node (lf 11585104751532957909034) (lf 9372026965513663807564) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 134705812644005) (lf 6789095454835348815892) (lf 134705812644005) (lf 134705812644005)) (lf 3391803)) (node (node (lf 12013707411) (lf 13825065018) (lf 12013707411) (lf 12013707411)) (node (lf 15638143177) (lf 1022408384273760268) (lf 15638143177) (lf 15638143177)) (node (lf 1941731) (lf 114359544709146) (lf 1941731) (lf 1941731)) (lf 3449251)) (node (node (lf 2885984291) (lf 927837185984856110) (lf 2885984291) (lf 2885984291)) (node (lf 132505178595473) (lf 15235055652) (lf 132505178595473) (lf 132505178595473)) (node (lf 958515) (lf 107764488110136) (lf 958515) (lf 958515)) (lf 1026916381478387758)) (node (node (lf 26941189349391) (lf 123151745237046) (lf 26941189349391) (lf 26941189349391)) (node (lf 9150593986187843141784) (lf 87970325725196) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 14020088513050675347548) (lf 927853682484691020)))) (node (node (node (node (lf 1335431) (lf 1080977169192976462) (lf 1335431) (lf 1335431)) (node (lf 62125695688721) (lf 1144037459110920246) (lf 62125695688721) (lf 62125695688721)) (node (lf 15034196172) (lf 6051198666989325418510) (lf 15034196172) (lf 15034196172)) (lf 3178761)) (node (node (lf 1155085) (lf 136347764326405) (lf 1155085) (lf 1155085)) (node (lf 13356277955) (lf 1117018059967332436) (lf 13356277955) (lf 13356277955)) (node (lf 9076870068535266394278) (lf 101165002326036) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424597)) (node (node (lf 963853893275631750) (lf 117661569302606) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 100344827939109294114947084) (lf 1022413882368851988) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906676941) (lf 108862389141536) (lf 15906676941) (lf 15906676941)) (lf 8926494727)) (node (node (lf 1384489) (lf 1035923578652622894) (lf 1384489) (lf 1384489)) (node (lf 48933972369477) (lf 1022435875017654328) (lf 48933972369477) (lf 48933972369477)) (node (lf 8389566565) (lf 120959567364166) (lf 8389566565) (lf 8389566565)) (lf 125353251864628))) (node (node (node (lf 1351813) (lf 136347495596039) (lf 1351813) (lf 1351813)) (node (lf 16174686353) (lf 131948912214074) (lf 16174686353) (lf 16174686353)) (node (lf 1585320401323098144) (lf 7969714093854136991758) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3277079)) (node (node (lf 1187857) (lf 11677958190) (lf 1187857) (lf 1187857)) (node (lf 98530627489893313900199942) (lf 8486529212276024311894) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132506789404901) (lf 7010483406417541988374) (lf 132506789404901) (lf 132506789404901)) (lf 3457381)) (node (node (lf 12416393367) (lf 123159664394326) (lf 12416393367) (lf 12416393367)) (node (lf 1695823) (lf 1044959918186889238) (lf 1695823) (lf 1695823)) (node (lf 16175194319) (lf 8117360117232259432486) (lf 16175194319) (lf 16175194319)) (lf 14362001413)) (node (node (lf 15637749925) (lf 131948911968308) (lf 15637749925) (lf 15637749925)) (node (lf 12618104419007622332438) (lf 1022438076188426328) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 7986798647) (lf 8926167094))) (node (node (node (lf 598021) (lf 117656066375685) (lf 598021) (lf 598021)) (node (lf 34638307581975) (lf 1117004865827668044) (lf 34638307581975) (lf 34638307581975)) (node (lf 811043) (lf 8560145012202737745934) (lf 811043) (lf 811043)) (lf 3309873)) (node (node (lf 11879456909) (lf 13690830902) (lf 11879456909) (lf 11879456909)) (node (lf 5973352521) (lf 9372026978707803340900) (lf 5973352521) (lf 5973352521)) (node (lf 9150666052579047833768) (lf 127553416003606) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3457393)) (node (node (lf 6241345549) (lf 15301836900) (lf 6241345549) (lf 6241345549)) (node (lf 1712209) (lf 1022425977802244128) (lf 1712209) (lf 1712209)) (node (lf 132507057856721) (lf 8560118009296671146032) (lf 132507057856721) (lf 132507057856721)) (lf 17046683653)) (node (node (lf 1400973) (lf 1144031961552699444) (lf 1400973) (lf 1400973)) (node (lf 66526963769429) (lf 7231790286609372577804) (lf 66526963769429) (lf 66526963769429)) (lf 136905641238713) (lf 117656670355514))) (node (node (node (lf 1384601) (lf 125353252061284) (lf 1384601) (lf 1384601)) (node (lf 34638576148527) (lf 113258019848270) (lf 34638576148527) (lf 34638576148527)) (node (lf 9003074085041039229092) (lf 6789122476433113088020) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3350935)) (node (node (lf 14161207443) (lf 15301640250) (lf 14161207443) (lf 14161207443)) (node (lf 13758980291) (lf 1022435872064864268) (lf 13758980291) (lf 13758980291)) (node (lf 1958091) (lf 6493992592248802672672) (lf 1958091) (lf 1958091)) (lf 3391869)) (node (node (lf 1351717) (lf 1008901980485500974) (lf 1351717) (lf 1351717)) (node (lf 123709085556881) (lf 1022424878693253158) (lf 123709085556881) (lf 123709085556881)) (node (lf 811059) (lf 7969885257028256448574) (lf 811059) (lf 811059)) (lf 1116988374025961518)) (node (node (lf 34637770711055) (lf 1008919572671742006) (lf 34637770711055) (lf 34637770711055)) (node (lf 1810587) (lf 7969741114352389636108) (lf 1810587) (lf 1810587)) (lf 14020088513050675347548) (lf 1008918475777507404))))) (node (node (node (node (node (lf 155659) (lf 1080976069681348684) (lf 155659) (lf 155659)) (node (lf 97318524477583) (lf 125351037141046) (lf 97318524477583) (lf 97318524477583)) (node (lf 53332555767885) (lf 101164465455116) (lf 53332555767885) (lf 53332555767885)) (lf 1720444884832141374)) (node (node (lf 1812045835) (lf 1080990363466727526) (lf 1812045835) (lf 1812045835)) (node (lf 17047216302) (lf 9150611994532729618510) (lf 17047216302) (lf 17047216302)) (node (lf 57731273252903) (lf 6789140490831622602772) (lf 57731273252903) (lf 57731273252903)) (lf 3162439)) (node (node (lf 5704425491) (lf 17046683706) (lf 5704425491) (lf 5704425491)) (node (lf 13893197963) (lf 1022405085873045518) (lf 13893197963) (lf 13893197963)) (node (lf 1071986468854513834) (lf 6789194540624220913696) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 3539325)) (node (node (lf 1026913085091496068) (lf 1116988373153038382) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8265082710607389065360) (lf 1044959919260631078) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2007251) (lf 120959030493246) (lf 2007251) (lf 2007251)) (lf 8925921332))) (node (node (node (lf 1335443) (lf 117656804573268) (lf 1335443) (lf 1335443)) (node (lf 11879702673) (lf 1144040757645852726) (lf 11879702673) (lf 11879702673)) (node (lf 17114603735) (lf 8559955861018387841038) (lf 17114603735) (lf 17114603735)) (lf 3326217)) (node (node (lf 13758505101) (lf 11677368366) (lf 13758505101) (lf 13758505101)) (node (lf 55531042086981) (lf 126452159529044) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454243941) (lf 108861583835156) (lf 62129454243941) (lf 62129454243941)) (lf 3178841)) (node (node (lf 2214797335) (lf 136353267253326) (lf 2214797335) (lf 2214797335)) (node (lf 121510062301381) (lf 1022438071625023508) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523751535) (lf 120957017227296) (lf 8523751535) (lf 8523751535)) (lf 1089588)) (node (node (lf 3288670245) (lf 8412724199592309817390) (lf 3288670245) (lf 3288670245)) (node (lf 48933972254741) (lf 1022425980218163268) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852433461) (lf 120960775323736) (lf 7852433461) (lf 7852433461)) (lf 136347495333895))) (node (node (node (lf 581639) (lf 139647037456468) (lf 581639) (lf 581639)) (node (lf 12013813906) (lf 1035951066443415610) (lf 12013813906) (lf 12013813906)) (node (lf 15101304993) (lf 8117315068041846112270) (lf 15101304993) (lf 15101304993)) (lf 3309861)) (node (node (lf 2214731789) (lf 13825065012) (lf 2214731789) (lf 2214731789)) (node (lf 8486466154191170060422) (lf 9371981935014948159574) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835915945) (lf 96767089967126) (lf 136904835915945) (lf 136904835915945)) (lf 3539303)) (node (node (lf 12416458905) (lf 14362312790) (lf 12416458905) (lf 12416458905)) (node (lf 12322920481182758551566) (lf 1022425977399590938) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 17114718415) (lf 8560118003799113007142) (lf 17114718415) (lf 17114718415)) (lf 15435874309)) (node (node (lf 3959808043) (lf 1008918473160097844) (lf 3959808043) (lf 3959808043)) (node (lf 119311441649815) (lf 14764761180) (lf 119311441649815) (lf 119311441649815)) (lf 17114783975) (lf 131950321729590))) (node (node (node (lf 1187975) (lf 1035951068658057312) (lf 1187975) (lf 1187975)) (node (lf 66524279136297) (lf 1008918475039309900) (lf 66524279136297) (lf 66524279136297)) (node (lf 1876069) (lf 118756785979406) (lf 1876069) (lf 1876069)) (lf 3408183)) (node (node (lf 7674638256168252850316) (lf 15301640246) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 14564270279) (lf 9372063008604333998182) (lf 14564270279) (lf 14564270279)) (node (lf 892971) (lf 7010510430214329516058) (lf 892971) (lf 892971)) (lf 3473779)) (node (node (lf 1318945) (lf 139653412798566) (lf 1318945) (lf 1318945)) (node (lf 62128917192781) (lf 10738229280) (lf 62128917192781) (lf 62128917192781)) (node (lf 8892402629997261095088) (lf 108863462883376) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 95666437537838)) (node (node (lf 1351821) (lf 1144039658134208564) (lf 1351821) (lf 1351821)) (node (lf 136903762043033) (lf 82472767504396) (lf 136903762043033) (lf 136903762043033)) (lf 1121531563521802424) (lf 126452763508794)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144026464598868044) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7010555477762724118670) (lf 1008923970718318646) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6510321741) (lf 8117459182130410602508) (lf 6510321741) (lf 6510321741)) (lf 17114718399)) (node (node (lf 10403029131) (lf 126452897906790) (lf 10403029131) (lf 10403029131)) (node (lf 12819243169) (lf 1117010363385823316) (lf 12819243169) (lf 12819243169)) (node (lf 131407277777095) (lf 90169885884436) (lf 131407277777095) (lf 131407277777095)) (lf 3457357)) (node (node (lf 83572884127876) (lf 123158993305676) (lf 83572884127876) (lf 83572884127876)) (node (lf 42336231399437) (lf 1044959917650018318) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194637) (lf 7969822190140798730272) (lf 7584194637) (lf 7584194637)) (lf 3441023)) (node (node (lf 56628540203047) (lf 8265060175009817395246) (lf 56628540203047) (lf 56628540203047)) (node (lf 8855446076609772716176) (lf 1022425978875985968) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1859763) (lf 108864805060676) (lf 1859763) (lf 1859763)) (lf 112159112134708))) (node (node (node (lf 1089541) (lf 125353386082388) (lf 1089541) (lf 1089541)) (node (lf 16174686383) (lf 1008918473160097850) (lf 16174686383) (lf 16174686383)) (node (lf 139653010866382) (lf 82472901722126) (lf 139653010866382) (lf 139653010866382)) (lf 3244303)) (node (node (lf 9961593089371192508422) (lf 113261375242286) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 918844288368394372) (lf 136347764326484) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 62129454243913) (lf 120956211920916) (lf 62129454243913) (lf 62129454243913)) (lf 3375457)) (node (node (lf 3825410069) (lf 15033172052) (lf 3825410069) (lf 3825410069)) (node (lf 121509793800333) (lf 1022405086409916438) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449927759) (lf 6789194542823244169252) (lf 7449927759) (lf 7449927759)) (lf 1089594)) (node (node (lf 7046832169) (lf 9371972905825460846638) (lf 7046832169) (lf 7046832169)) (node (lf 102762974726248130400632852) (lf 1022438074980466758) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8121147495) (lf 139646432870407))) (node (node (node (lf 1630343) (lf 1026938371845161046) (lf 1630343) (lf 1630343)) (node (lf 11363716797751741530132) (lf 1144039658134208570) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 123709890961569) (lf 7969786151448175050766) (lf 123709890961569) (lf 123709890961569)) (lf 3162411)) (node (node (lf 5436088337) (lf 15301640244) (lf 5436088337) (lf 5436088337)) (node (lf 4899528773) (lf 1035951067919859808) (lf 4899528773) (lf 4899528773)) (node (lf 136904835899561) (lf 104463671476246) (lf 136904835899561) (lf 136904835899561)) (lf 3359083)) (node (node (lf 3959644171) (lf 131956428636256) (lf 3959644171) (lf 3959644171)) (node (lf 114912858267791) (lf 1044959918455324698) (lf 114912858267791) (lf 114912858267791)) (node (lf 1974385) (lf 104464745218086) (lf 1974385) (lf 1974385)) (lf 16107217008)) (node (node (lf 1400971) (lf 125351037141044) (lf 1400971) (lf 1400971)) (node (lf 135804116066455) (lf 6493893502061884063756) (lf 135804116066455) (lf 135804116066455)) (lf 66527500640313) (lf 139646903238710))) (node (node (node (lf 1187973) (lf 1035953267681312868) (lf 1187973) (lf 1187973)) (node (lf 16711622825) (lf 8855473095452583051340) (lf 16711622825) (lf 16711622825)) (node (lf 107598382910851810972958756) (lf 6789077440436839301140) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3277113)) (node (node (lf 1812127763) (lf 1015862) (lf 1812127763) (lf 1812127763)) (node (lf 15638012101) (lf 1022401787203895308) (lf 15638012101) (lf 15638012101)) (node (lf 614443) (lf 101165404979226) (lf 614443) (lf 614443)) (lf 3375481)) (node (node (lf 15100813457) (lf 16644014200) (lf 15100813457) (lf 15100813457)) (node (lf 101553901350691461164236816) (lf 1022425978070679588) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 974965) (lf 127555160834096) (lf 974965) (lf 974965)) (lf 95663149137925)) (node (node (lf 1062946280492531852) (lf 1117024657037197364) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 1008925627905540248) (lf 84671790792716) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 1024123) (lf 8926494778)))) (node (node (node (node (lf 1597573) (lf 1026933973664432206) (lf 1597573) (lf 1597573)) (node (lf 8781505959783715618958) (lf 1035951066443415606) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8389369941) (lf 8560280119092047478796) (lf 8389369941) (lf 8389369941)) (lf 3482023)) (node (node (lf 11476787339) (lf 131950321827952) (lf 11476787339) (lf 11476787339)) (node (lf 12416589985) (lf 1144037459110920276) (lf 12416589985) (lf 12416589985)) (node (lf 131407143297191) (lf 8117360107336654782484) (lf 131407143297191) (lf 131407143297191)) (lf 3244369)) (node (node (lf 10256632912558071889926) (lf 13691224140) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 51132458639373) (lf 1022405086275698708) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175177957) (lf 107762877497376) (lf 16175177957) (lf 16175177957)) (lf 9060139013)) (node (node (lf 1035920284480454790) (lf 8486430111093989425198) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1761491) (lf 1044959919931719728) (lf 1761491) (lf 1761491)) (node (lf 8121131109) (lf 114362497499206) (lf 8121131109) (lf 8121131109)) (lf 9060384820))) (node (node (node (lf 565253) (lf 131950455947348) (lf 565253) (lf 565253)) (node (lf 1974449) (lf 113258019799098) (lf 1974449) (lf 1974449)) (node (lf 53332555735073) (lf 84671925010446) (lf 53332555735073) (lf 53332555735073)) (lf 3162391)) (node (node (lf 7600842263877932630150) (lf 125356003328046) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1026932878649892996) (lf 8855446079352376918102) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 108807456308923179341512744) (lf 84672461881366) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3514795)) (node (node (lf 5973155865) (lf 16643981396) (lf 5973155865) (lf 5973155865)) (node (lf 8707854109071898132620) (lf 1022425977131155478) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449731119) (lf 120957285662756) (lf 7449731119) (lf 7449731119)) (lf 688133)) (node (node (lf 12416524455) (lf 9372062977818008420398) (lf 12416524455) (lf 12416524455)) (node (lf 48934106488855) (lf 1022438075651555408) (lf 48934106488855) (lf 48934106488855)) (lf 8523800663) (lf 112159112134710))) (node (node (node (lf 598023) (lf 1080981567373705302) (lf 598023) (lf 598023)) (node (lf 34638441930775) (lf 1008918473160163404) (lf 34638441930775) (lf 34638441930775)) (node (lf 827491) (lf 8560117990604973473806) (lf 827491) (lf 827491)) (lf 3211569)) (node (node (lf 11879456911) (lf 1015860) (lf 11879456911) (lf 11879456911)) (node (lf 5436416069) (lf 9150621013826612281444) (lf 5436416069) (lf 5436416069)) (node (lf 9150666052579048063144) (lf 114359276273686) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3375473)) (node (node (lf 6241394715) (lf 126459138850916) (lf 6241394715) (lf 6241394715)) (node (lf 16040714439) (lf 1022413883174158368) (lf 16040714439) (lf 16040714439)) (node (lf 13577312605488510992432) (lf 118758396592166) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 1015813)) (node (node (lf 11879669901) (lf 139646433132596) (lf 11879669901) (lf 11879669901)) (node (lf 66526426882133) (lf 5903624713299868942348) (lf 66526426882133) (lf 66526426882133)) (lf 136905775456473) (lf 112159112134714))) (node (node (node (lf 1253521) (lf 1117018059967332359) (lf 1253521) (lf 1253521)) (node (lf 11585104751532957909018) (lf 1117004866096398412) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 128108474179749) (lf 7674539170375017906196) (lf 128108474179749) (lf 128108474179749)) (lf 3440955)) (node (node (lf 14161191059) (lf 688186) (lf 14161191059) (lf 14161191059)) (node (lf 1663051) (lf 1022418279878557708) (lf 1663051) (lf 1663051)) (node (lf 1941707) (lf 118757591285786) (lf 1941707) (lf 1941707)) (lf 3187075)) (node (node (lf 11208532131) (lf 95663149187118) (lf 11208532131) (lf 11208532131)) (node (lf 123709085556937) (lf 1022413883576811558) (lf 123709085556937) (lf 123709085556937)) (node (lf 974947) (lf 114361557975096) (lf 974947) (lf 974947)) (lf 1035923580733145134)) (node (node (lf 34637904994343) (lf 136347495383094) (lf 34637904994343) (lf 34637904994343)) (node (lf 1117015867454455960) (lf 7231862344203410636812) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 1711436586065756268) (lf 112155823800325)))) (node (node (node (node (lf 1597575) (lf 1117005965339246597) (lf 1597575) (lf 1597575)) (node (lf 1369121227842846736) (lf 1035953265466703926) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1843415) (lf 6124985643284297842702) (lf 1843415) (lf 1843415)) (lf 3211529)) (node (node (lf 5167489035) (lf 136348368339064) (lf 5167489035) (lf 5167489035)) (node (lf 14161584323) (lf 125352647884884) (lf 14161584323) (lf 14161584323)) (node (lf 8781695141208057757862) (lf 104463537258516) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3490133)) (node (node (lf 117657945956486) (lf 123159127523406) (lf 117657945956486) (lf 117657945956486)) (node (lf 100344827939107644646129676) (lf 1022418280415428628) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941733) (lf 7969930276531855818784) (lf 1941733) (lf 1941733)) (lf 11678031918)) (node (node (lf 2751782949) (lf 95665833803822) (lf 2751782949) (lf 2751782949)) (node (lf 48933972369429) (lf 1044959920468590648) (lf 48933972369429) (lf 48933972369429)) (node (lf 8389566549) (lf 127556637229126) (lf 8389566549) (lf 8389566549)) (lf 125351036878855))) (node (node (node (lf 1613957) (lf 136348502523988) (lf 1613957) (lf 1613957)) (node (lf 3691421747) (lf 8322187322) (lf 3691421747) (lf 3691421747)) (node (lf 1585320401323032608) (lf 87970459942926) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3293463)) (node (node (lf 1140973581) (lf 139649654702126) (lf 1140973581) (lf 1140973581)) (node (lf 98531217821732469624815622) (lf 9150611998930776129622) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835916005) (lf 7969714098252183502870) (lf 136904835916005) (lf 136904835916005)) (lf 3506533)) (node (node (lf 14563877015) (lf 125358687682646) (lf 14563877015) (lf 14563877015)) (node (lf 44535523106831) (lf 15234940950) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175194287) (lf 8560081975002093977638) (lf 16175194287) (lf 16175194287)) (lf 14362402902)) (node (node (lf 12416589993) (lf 5637619764) (lf 12416589993) (lf 12416589993)) (node (lf 14564384979) (lf 1044959922616074328) (lf 14564384979) (lf 14564384979)) (lf 7986667575) (lf 117656670355510))) (node (node (node (lf 204817) (lf 1144031962022789206) (lf 204817) (lf 204817)) (node (lf 93696104730989123407855654) (lf 112158508220492) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1876195) (lf 104463134605326) (lf 1876195) (lf 1876195)) (lf 3375413)) (node (node (lf 14026940557) (lf 13825065014) (lf 14026940557) (lf 14026940557)) (node (lf 7047094345) (lf 1117018060235931748) (lf 7047094345) (lf 7047094345)) (node (lf 9150666052578913616040) (lf 7674566195271317061658) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3482023)) (node (node (lf 2214764557) (lf 139653278580836) (lf 2214764557) (lf 2214764557)) (node (lf 53331750412365) (lf 1022431475360464928) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057660081) (lf 101166881374256) (lf 132507057660081) (lf 132507057660081)) (lf 17046741118)) (node (node (lf 1450149) (lf 123153624596532) (lf 1450149) (lf 1450149)) (node (lf 103971162662587912732344344) (lf 8117234002149041668108) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 136905641107641) (lf 123151745236997))) (node (node (node (lf 1646745) (lf 125353386279012) (lf 1646745) (lf 1646745)) (node (lf 69823216705591) (lf 1144027563506171982) (lf 69823216705591) (lf 69823216705591)) (node (lf 8707908163813707907236) (lf 7674566191972782178324) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3547567)) (node (node (lf 12013756563) (lf 15435874362) (lf 12013756563) (lf 12013756563)) (node (lf 1679563) (lf 1022438071088152588) (lf 1679563) (lf 1679563)) (node (lf 1958059) (lf 6789140497428692369440) (lf 1958059) (lf 1958059)) (lf 3416479)) (node (node (lf 10773132748219717271556) (lf 1116988373153005614) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 132505178579089) (lf 1022425978204897318) (lf 132505178579089) (lf 132505178579089)) (node (lf 679987) (lf 108864402407486) (lf 679987) (lf 679987)) (lf 95666438111278)) (node (node (lf 91277957943850287122169894) (lf 1026933971449659446) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1728667) (lf 8117315066942334484492) (lf 1728667) (lf 1728667)) (lf 1711436585663037532) (lf 1026932874152804428))))) (node (node (node (node (node (lf 286731) (lf 1117004866834595916) (lf 286731) (lf 286731)) (node (lf 131403519221903) (lf 126450682986550) (lf 131403519221903) (lf 131403519221903)) (node (lf 68725987057749) (lf 104463000387596) (lf 68725987057749) (lf 68725987057749)) (lf 1720444884832075838)) (node (node (lf 2885787659) (lf 1117019160351539302) (lf 2885787659) (lf 2885787659)) (node (lf 1564857) (lf 9150621001731984375886) (lf 1564857) (lf 1564857)) (node (lf 108203214782563847118798918) (lf 7010501419716539875348) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3211591)) (node (node (lf 5704687637) (lf 113263388508236) (lf 5704687637) (lf 5704687637)) (node (lf 1663171) (lf 1022413881966198798) (lf 1663171) (lf 1663171)) (node (lf 1941613) (lf 7674638256163890004000) (lf 1941613) (lf 1941613)) (lf 3359103)) (node (node (lf 1368103) (lf 95665833590830) (lf 1368103) (lf 1368103)) (node (lf 8855378520966094717072) (lf 15235072038) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2023651) (lf 127556100358206) (lf 2023651) (lf 2023651)) (lf 3892740101))) (node (node (node (lf 1597587) (lf 123154362794068) (lf 1597587) (lf 1597587)) (node (lf 16174686383) (lf 1144046255204073526) (lf 16174686383) (lf 16174686383)) (node (lf 1761487) (lf 81373390077966) (lf 1761487) (lf 1761487)) (lf 3195149)) (node (node (lf 918813498284261508) (lf 11677384750) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 97926090784102505085681668) (lf 1144040757645852756) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66527500755045) (lf 8117504222524730900500) (lf 66527500755045) (lf 66527500755045)) (lf 3227993)) (node (node (lf 3825410071) (lf 13825441870) (lf 3825410071) (lf 3825410071)) (node (lf 114912724033677) (lf 1044959918052671508) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584211023) (lf 127554087092256) (lf 7584211023) (lf 7584211023)) (lf 1105972)) (node (node (lf 3825541157) (lf 1008901982364893230) (lf 3825541157) (lf 3825541157)) (node (lf 51132995510293) (lf 15235317828) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712114405) (lf 127557845188696) (lf 16712114405) (lf 16712114405)) (lf 8321925125))) (node (node (node (lf 1171591) (lf 1008923970718318597) (lf 1171591) (lf 1171591)) (node (lf 31339638579221) (lf 123153624596538) (lf 31339638579221) (lf 31339638579221)) (node (lf 15101272273) (lf 8560036925811680657422) (lf 15101272273) (lf 15101272273)) (lf 3162407)) (node (node (lf 3288473613) (lf 688180) (lf 3288473613) (lf 3288473613)) (node (lf 8486466157489772093574) (lf 1144031961553010774) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 136905372803301) (lf 7674674279463350894614) (lf 136905372803301) (lf 136905372803301)) (lf 3178857)) (node (node (lf 14563942553) (lf 139652339056726) (lf 14563942553) (lf 14563942553)) (node (lf 14027448523) (lf 1022431474957811738) (lf 14027448523) (lf 14027448523)) (node (lf 17114718383) (lf 101166210285606) (lf 17114718383) (lf 17114718383)) (lf 15435874311)) (node (node (lf 10994520702000933650442) (lf 112158508154932) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 118211661586583) (lf 15235514460) (lf 118211661586583) (lf 118211661586583)) (lf 17114783959) (lf 136348368306230))) (node (node (node (lf 1253511) (lf 123153624596485) (lf 1253511) (lf 1253511)) (node (lf 66524279136281) (lf 8486529206778466173004) (lf 66524279136281) (lf 66524279136281)) (node (lf 57731139018789) (lf 120955809267726) (lf 57731139018789) (lf 57731139018789)) (lf 3424567)) (node (node (lf 1204243) (lf 15435874358) (lf 1204243) (lf 1204243)) (node (lf 15638012103) (lf 1144040757646032998) (lf 15638012103) (lf 15638012103)) (node (lf 909411) (lf 91269800181786) (lf 909411) (lf 909411)) (lf 3506547)) (node (node (lf 6509830161) (lf 136355548954736) (lf 6509830161) (lf 6509830161)) (node (lf 62128917192777) (lf 15235022880) (lf 62128917192777) (lf 62128917192777)) (node (lf 1085498367919390896) (lf 114361021104176) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 95666437570606)) (node (node (lf 1941669) (lf 1080990361923141684) (lf 1941669) (lf 1941669)) (node (lf 136904298930377) (lf 6789095450437302304780) (lf 136904298930377) (lf 136904298930377)) (lf 9187586568371679461560) (lf 131948912001029)))) (node (node (node (node (lf 1138821) (lf 113255335444485) (lf 1138821) (lf 1138821)) (node (lf 8781505959783715651750) (lf 1035945568885194806) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8389402717) (lf 108861046964236) (lf 8389402717) (lf 8389402717)) (lf 140204243271870)) (node (node (lf 11476770955) (lf 1144040758115811430) (lf 11476770955) (lf 11476770955)) (node (lf 1515697) (lf 1026943867054456916) (lf 1515697) (lf 1515697)) (node (lf 131407277777063) (lf 7010510426915794632724) (lf 131407277777063) (lf 131407277777063)) (lf 3490125)) (node (node (lf 10000416900) (lf 125358016593996) (lf 10000416900) (lf 10000416900)) (node (lf 51132727140421) (lf 15234875406) (lf 51132727140421) (lf 51132727140421)) (node (lf 8389501029) (lf 101165807632416) (lf 8389501029) (lf 8389501029)) (lf 3473791)) (node (node (lf 88858040197222780681601030) (lf 918829989817319470) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5839167571) (lf 1022431476434206768) (lf 5839167571) (lf 5839167571)) (node (lf 1108019663920054450) (lf 114362363281476) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 113258623778868))) (node (node (node (lf 106501) (lf 126452763508820) (lf 106501) (lf 106501)) (node (lf 1450153) (lf 112158508154938) (lf 1450153) (lf 1450153)) (node (lf 1843297) (lf 6125012664882062114830) (lf 1843297) (lf 1843297)) (lf 3260687)) (node (node (lf 113811198713999) (lf 11677630510) (lf 113811198713999) (lf 113811198713999)) (node (lf 8412634141899923931268) (lf 1144050653250650196) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642341) (lf 127553281785876) (lf 66528037642341) (lf 66528037642341)) (lf 3408225)) (node (node (lf 5972893717) (lf 15301640276) (lf 5972893717) (lf 5972893717)) (node (lf 8707854109071898132676) (lf 1022408384944848918) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449927727) (lf 8560081973902582349860) (lf 7449927727) (lf 7449927727)) (lf 1105978)) (node (node (lf 7046897705) (lf 1035923580129165358) (lf 7046897705) (lf 7046897705)) (node (lf 102762974726246480931749908) (lf 1044959921408114758) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 8121147479) (lf 3892756485))) (node (node (node (lf 139271) (lf 1035945570965700694) (lf 139271) (lf 139271)) (node (lf 11363716796102272647188) (lf 1144050653250650170) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 123709890896033) (lf 8117360104038119899150) (lf 123709890896033) (lf 123709890896033)) (lf 3408175)) (node (node (lf 5436219409) (lf 15435874356) (lf 5436219409) (lf 5436219409)) (node (lf 5436416071) (lf 9371981940512506298464) (lf 5436416071) (lf 5436416071)) (node (lf 136905372803273) (lf 7305793441184017317910) (lf 136905372803273) (lf 136905372803273)) (lf 3391851)) (node (node (lf 10403070090) (lf 136354475212896) (lf 10403070090) (lf 10403070090)) (node (lf 16040730831) (lf 15234973722) (lf 16040730831) (lf 16040730831)) (node (lf 62129722499121) (lf 7969885243834116915238) (lf 62129722499121) (lf 62129722499121)) (lf 16107233392)) (node (node (lf 11745452195) (lf 131948912214068) (lf 11745452195) (lf 11745452195)) (node (lf 9076770979996205891734) (lf 7674485122781442850828) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 13872496543863466164312) (lf 139646432886791))) (node (node (node (lf 1253509) (lf 1080989263820882020) (lf 1253509) (lf 1253509)) (node (lf 16711622809) (lf 9150621000632472748108) (lf 16711622809) (lf 16711622809)) (node (lf 107598678076771388835266596) (lf 7969669061156398088212) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3309881)) (node (node (lf 10134659219) (lf 17046683702) (lf 10134659219) (lf 10134659219)) (node (lf 14564335817) (lf 1022405085738827788) (lf 14564335817) (lf 14564335817)) (node (lf 109412288176133264657432618) (lf 104463939911706) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3408249)) (node (node (lf 123156108083344) (lf 139654620758136) (lf 123156108083344) (lf 123156108083344)) (node (lf 132505178595533) (lf 1022435873675477028) (lf 132505178595533) (lf 132505178595533)) (node (lf 958563) (lf 7674701319752812838968) (lf 958563) (lf 958563)) (lf 95666437783598)) (node (node (lf 1433647) (lf 131949717749812) (lf 1433647) (lf 1433647)) (node (lf 1117015867454570648) (lf 6493974566855176880140) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 1040507) (lf 139646903238714)))) (node (node (node (node (lf 1138823) (lf 1035941172919189582) (lf 1138823) (lf 1138823)) (node (lf 1450033) (lf 1080987063388209206) (lf 1450033) (lf 1450033)) (node (lf 8389369933) (lf 120955675049996) (lf 8389369933) (lf 8389369933)) (lf 3514795)) (node (node (lf 13624270987) (lf 1144046255673950320) (lf 13624270987) (lf 13624270987)) (node (lf 104465954111648) (lf 1035953265466703956) (lf 104465954111648) (lf 104465954111648)) (node (lf 135805189808295) (lf 96766955749396) (lf 135805189808295) (lf 135805189808295)) (lf 3342673)) (node (node (lf 10256777027746147745798) (lf 139651667968076) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 100344827939109294114947140) (lf 1022407285298987028) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175177933) (lf 7674737335355692335136) (lf 16175177933) (lf 16175177933)) (lf 113258757996549)) (node (node (lf 1035923583082487942) (lf 927837189072076846) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1728707) (lf 15235153968) (lf 1728707) (lf 1728707)) (node (lf 8121131093) (lf 8560262136579375169606) (lf 8121131093) (lf 8121131093)) (lf 123151745187845))) (node (node (node (lf 1155205) (lf 136347495596037) (lf 1155205) (lf 1155205)) (node (lf 16174686353) (lf 123151745450042) (lf 16174686353) (lf 16174686353)) (node (lf 53332287299617) (lf 6493974567954688507918) (lf 53332287299617) (lf 53332287299617)) (lf 3211543)) (node (node (lf 927837190414786694) (lf 131953073193006) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1630279) (lf 1008923972597448790) (lf 1630279) (lf 1630279)) (node (lf 108807751456828358694338600) (lf 6125039690877872898070) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3375461)) (node (node (lf 10268893333) (lf 1015892) (lf 10268893333) (lf 10268893333)) (node (lf 8707854107422429315212) (lf 1022431474689376278) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194343) (lf 127554355527716) (lf 16175194343) (lf 16175194343)) (lf 1089620)) (node (node (lf 15637749927) (lf 1144009971320455214) (lf 15637749927) (lf 15637749927)) (node (lf 12618104419557713788998) (lf 1044959922079203408) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 8523800631) (lf 113258623778870))) (node (node (node (lf 139269) (lf 1117010363385823237) (lf 139269) (lf 139269)) (node (lf 31339772698647) (lf 1026932871938080844) (lf 31339772698647) (lf 31339772698647)) (node (lf 843875) (lf 101164599672846) (lf 843875) (lf 843875)) (lf 3244337)) (node (node (lf 14026940559) (lf 17046683700) (lf 14026940559) (lf 14026940559)) (node (lf 5973286981) (lf 1035953266943115364) (lf 5973286981) (lf 5973286981)) (node (lf 8855486620552901755048) (lf 118757322850326) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3408241)) (node (node (lf 1812111373) (lf 131956697071716) (lf 1812111373) (lf 1812111373)) (node (lf 13893165199) (lf 1022418281220735008) (lf 13893165199) (lf 13893165199)) (node (lf 13577312605488510795824) (lf 120957419880486) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 1089660)) (node (node (lf 1400997) (lf 1008923970718318644) (lf 1400997) (lf 1400997)) (node (lf 48934106603545) (lf 6051198665889813790732) (lf 48934106603545) (lf 48934106603545)) (lf 136905775456441) (lf 113258623778874))) (node (node (node (lf 1384593) (lf 1117018060974129252) (lf 1384593) (lf 1384593)) (node (lf 11585104749883086422042) (lf 1008919572671791182) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 134705543946405) (lf 8117261028144852451348) (lf 134705543946405) (lf 134705543946405)) (lf 3473723)) (node (node (lf 10403111059) (lf 14362001466) (lf 10403111059) (lf 10403111059)) (node (lf 5302231115) (lf 1022425976460066828) (lf 5302231115) (lf 5302231115)) (node (lf 1941675) (lf 120956614574106) (lf 1941675) (lf 1941675)) (lf 3219847)) (node (node (lf 11476983971) (lf 95665833541678) (lf 11476983971) (lf 11476983971)) (node (lf 132505178579145) (lf 1022418281623388198) (lf 132505178579145) (lf 132505178579145)) (node (lf 974899) (lf 118759604551736) (lf 974899) (lf 974899)) (lf 1080959575597105157)) (node (node (lf 26941189316623) (lf 8321974326) (lf 26941189316623) (lf 26941189316623)) (node (lf 1810643) (lf 8117306059743079727116) (lf 1810643) (lf 1810643)) (lf 1711436586065756252) (lf 112159112200268)))) (node (node (node (node (lf 1204363) (lf 1117005966212005966) (lf 1204363) (lf 1204363)) (node (lf 11216124826914795094032) (lf 1117018059967332406) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1843407) (lf 7010429358823966933006) (lf 1843407) (lf 1843407)) (lf 3227913)) (node (node (lf 5167521805) (lf 1144050653250650117) (lf 5167521805) (lf 5167521805)) (node (lf 13624729795) (lf 1144039658134208596) (lf 13624729795) (lf 13624729795)) (node (lf 9076843046387410583718) (lf 7305793440084505690132) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3408215)) (node (node (lf 117657878806662) (lf 125358150811726) (lf 117657878806662) (lf 117657878806662)) (node (lf 100344827939109294114897932) (lf 1022425976996937748) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941709) (lf 8117504229121800667168) (lf 1941709) (lf 1941709)) (lf 11677319175)) (node (node (lf 3288670247) (lf 1144009971320127534) (lf 3288670247) (lf 3288670247)) (node (lf 51132995625029) (lf 15235219512) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389566517) (lf 118761215164496) (lf 8389566517) (lf 8389566517)) (lf 126452763508788))) (node (node (node (lf 122887) (lf 8926494804) (lf 122887) (lf 122887)) (node (lf 3959857203) (lf 139646433132602) (lf 3959857203) (lf 3959857203)) (node (lf 12986944727638820388896) (lf 8560027918612425900046) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3244321)) (node (node (lf 2214731791) (lf 442420) (lf 2214731791) (lf 2214731791)) (node (lf 127008023109831) (lf 1026938371106963542) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905372803303) (lf 87970996813846) (lf 136905372803303) (lf 136905372803303)) (lf 3408231)) (node (node (lf 10805780629) (lf 126458199326806) (lf 10805780629) (lf 10805780629)) (node (lf 43435743043599) (lf 1022405086678351898) (lf 43435743043599) (lf 43435743043599)) (node (lf 17114718439) (lf 96768163708966) (lf 17114718439) (lf 17114718439)) (lf 15033491552)) (node (node (lf 15637815465) (lf 123151745237044) (lf 15637815465) (lf 15637815465)) (node (lf 14564384967) (lf 14496325720) (lf 14564384967) (lf 14564384967)) (lf 17114800375) (lf 123154228576310))) (node (node (node (lf 598033) (lf 1144031962157006934) (lf 598033) (lf 598033)) (node (lf 93696104730988573316399126) (lf 1144026463994544204) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1892579) (lf 107761669537806) (lf 1892579) (lf 1892579)) (lf 3391797)) (node (node (lf 11879587985) (lf 688182) (lf 11879587985) (lf 11879587985)) (node (lf 7047159881) (lf 9372063007504822370404) (lf 7047159881) (lf 7047159881)) (node (lf 909421) (lf 87971265249306) (lf 909421) (lf 909421)) (lf 3359091)) (node (node (lf 6241394709) (lf 131956831289446) (lf 6241394709) (lf 6241394709)) (node (lf 62127843434573) (lf 1022435873407041568) (lf 62127843434573) (lf 62127843434573)) (node (lf 132506789224625) (lf 8117423173124600873008) (lf 132506789224625) (lf 132506789224625)) (lf 17046683655)) (node (node (lf 11879620749) (lf 1035953265466703924) (lf 11879620749) (lf 11879620749)) (node (lf 103972048137830297584074776) (lf 81373255860236) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 136904835801273) (lf 123154228576314))) (node (node (node (lf 1646761) (lf 1144039658604183652) (lf 1646761) (lf 1646761)) (node (lf 69823216705583) (lf 8265105228598277226574) (lf 69823216705583) (lf 69823216705583)) (node (lf 9003056068993060733092) (lf 7969714097152671875092) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3195205)) (node (node (lf 14161240211) (lf 16107044922) (lf 14161240211) (lf 14161240211)) (node (lf 13758980235) (lf 1044959917515800588) (lf 13758980235) (lf 13758980235)) (node (lf 1859787) (lf 7010510433512864399392) (lf 1859787) (lf 1859787)) (lf 3441021)) (node (node (lf 10773348921001831055364) (lf 95665833558062) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 132506252353737) (lf 936839988602601510) (lf 132506252353737) (lf 132506252353737)) (node (lf 111830139851395718072385586) (lf 114361960628286) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1144009971790233646)) (node (node (lf 91277957943849737030778894) (lf 1080977167783411766) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1663131) (lf 91268860657676) (lf 1663131) (lf 1663131)) (lf 2089087) (lf 1026932874287022156))))))
set_option maxRecDepth 524288 in
private def p20849 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x222c19f87be83fb1944361853b03fa3a54244433f80c601c400981911cea09e42f6803d0d820cfc3b987e310d636bc11a8457031a16ec29786771cf61b7425186c309110cfe11e859f04f217b401b803b007a143c19f8767046a07b40e1850304e619c438486f90bf6100c20b8e8e867f143c22a823d0b3e018c0388013032239d413c85ed006e00ec74f830b85ea16dc29982351cf607b425181c309fa159c3ef837906e20cfc6d786710cee19d438486dd0de61adc37c86d10dc611a42fd84ef0afe0c2c1cf87f6867f14cc2db87e50faa1f5c17b833e8fbf14cc287859f1bee1f7a750c18d09111f7e3f287df081e17ca74fc4210a1e167c13c85ed0e5a36bc33887090df217ec201853900da00dc01d803d00e608d40f685670a060cdc21583849d3b14cc6fbc5ed1bed3a6e3ea84110fb11efe3c282790bda00f4360859f0f621f043b28daf0a1e19c438486f90bf6105c2018e9b0f7d0bd601e86c110fe08d473d8e8709460bd44474e9b9d261ed274cc59b0a1e17d62f685f49ceb117c73a4e978b7e39f274ac4a3042e158a749c037007a0de419c4e9182ae2cfa3dfc40f0f7d17de2f685f69b5f07146d74e75897e170473a4e8f866e1da2746cc811d172fcc0ab8cde9d1314ec1b885669d0f12fc6fec5370ac537de2fa87079bee1c1a349c6dd0d250bd628784550b3e17b401b803d0fde37f43bf81c5047e09cc17a86710e121adc37c84690bf6100c1858337101537f63f7877f038a08fc139852f1bf93a16122858e9d0717c40e2827b04e53a063898e149117222c73bc0370076089c0e481ec91171df43d48e77097e222c29784a3007a1b0443d8455006e00ec11a81ed03861fb42f8823f0f9216ec0c6827b0912397c1394e7f89fa159a0cec19d170939f629c860e9cf700dc01d856309fa07b273bce771cf308d42b14e77806e00ec27e823503d939d629b849a9ce714f411685628d83117473946918d821bcc3484e738b4e131c23c46bb8dba1aea056c03f015939c629584868c3f1bac30f80609cab39540304e6f8d721bcc37f4e618276020272dc1691cc20f7a06fce5b01be1792736c6a50c6b1bd431a46fd87d2020206fc14501bd1b8637e86e10afd39ae07481169cd304f408c4e6787d227de1c0808092ff27dc4bf8a2a8ccf1bcc3334e658b46398e37986e30afd197e37e865e8d4f1bac353462b8dea18aa730c6a70dd618fa304c5b30a560f3c15b86091c1a121a72fce3f0ced397613d8a2a8d4716e41db86a3090d189e37b86269cb7051c06fc0df0101396613e897f84fe25fa72bc2ef0bc1218e07080808d331a641d6486190c2218c040462180c218843544e558c3e1bac34a4e53851e158a321c6eb0c85220643f88810101394606b80809c9f05240404e4d847608e40404e4b844e14f41094e499c6610042828399072e07340e5802a9c8f171429f860e8d431bcc3504e45829206f407180808cf319f433c4e438446083a720c223042519a63348e3f8dba1b0a6fec4ef1bfa19da6fdc5f104fa37ea383c7070ce2180e2f786030aee09ca71ecdb50df138ee145860e9c731bf43574dff88ae37fa71bc5b30a56180271ac0d5016538ce27f858b080138c615c84869c5f0bb40404e2d86b6128c2b04e2b8c420182337c6ab0cdd38a628b85609c4f14943004e258a7a159a711c6d109dd0c1628c8303060927462ce89d08c27184c37d4e2186be155a303c5ef0c0d387e03c807d02dd387629886068d6716dc30246178c2e1aca70dc0f7023d0fbe29285b70c010fae1f5807d07dd386629985ef0b6e0a0430143058a761412180c305060200aa2f9c5ef0be6385e30a8e158bde16cc29586028917115c2454e138a2617f62ce85fc9c2306dc0d8847a8d9b117c23181928c33186436684ee9c1f17ec27786f90e121b32706ce010e19382e2308463005538262da86009c0f1c04346c6dd0d1938162aa8e038df61bf436b46cf89aa1b52339c5250c9f17bc30146159bee1c1a19fc45709de1b3c309870b0c1107fe22b86730cee184c30a864f0d7e1b440ff848b067e13ba700c6f30d8137fe15c848a8d471b0c36e86a29bfb1b743684dfb848209ca6fcc38f076d18062f786009bef1c2437c4df58322150c0ca4df3809606442a18dd89be309ac030866d0c431b4c3104def85360b0a6f6c03b036205d40c24d1d81ea03cc2c741118072044268ccd171a320b3c68e4d1785a20b6c68b4deb807205040404ddf89260b9c6ef43538a36145c26b429f86a60a7c1604de985c20b8c1974ddf8096377a085c0f10215379e0d582689bcb03c40a0810a9bc7072428f8de185fa14126efc19500520b126eec2e306960e2a6edcd270aa234826ebc04b1bad37660d8804b02ea06526ebc195002602026eac04b0366065a342c6f50d09374e2df8dce9ba30dd40404dcf8a8e0a0c3074dcd84da09bc0404dcb8b3a17bc2da838f09c313842fd86f90c3219c436f827309d615fa270c4e109ca37262bf82730dc61bcc33a4dc781de043a6e2c07507d9370e1c783d3076d36d63848670871336d421c4383870601e41c44dc186ba0bdc18d4dbf87a610e26dec45d08f136ee31c86eb0c5936e617e84009b6f0bac2f04db589aa1ab26d9c70b1b631bf43394daf847e09ca6d6c24104ed36ae14d82e10b4e0ac226ac7090e0d134e269807f09a9) (ReplayFast.packedGroup 6 0x38aa77ac5930bed3b9e2888ee69de703dc08d4ef180ea043215fc5410b920afc24c4eef8b3a17da776c4e50bf53bae0e482129dd307242824ee7854a11ba180c3010a093b962fd86150c093b8e2e4858e893f169c24f4ee1811600aa76fc59f0bf50ee61ea83b89dbb0f541d44669831a07fc334825c9db7115c2dd8e629db3167c2fb4ed78c4a1be276ac07f00f60fd2769c24104e93b4609e811c9d9f03641994ecd836a065a765c07700f605ba764c14502de01dc13841e783ce1412763c13902310ede1c783b69d8b14742404e558a360ac221dc2f50875091e34d86b91cc60eb412385d286d739541b54ec38e163b0630985fa9d7f143c2cd85fa893f170424f4db79b6e10ea75bc29d055936de35786ad0c2613542fd84df0c01127e25e8499093e13c42a18db71d6e064275ec6150be93aee08383af0bf63ae634e87029d6f05d423d4eb585360b02711ce230e053ace2fa8e3d04e93ac629f85c505ca0bcc24c4eaf8506391a756cd211a360cf461e4eab836e064233dc2a70cf601821dbc3d5076d3aa617282e70bc13a9e6918d1b076a32fa23cc4cb08f10aae28d82ab1b793a9604980b09d47184c3774e0f85ee383a750c16d1b993a7e0e084d69d3b070426d41cf842608540e781948cb7196c3114e9582820432749c2450042053a05cc09301713a3e6938d230b9a343a73bc6230cb6087a384c5110e1139c666683b51b0539ae31a861a9cd3041c4dd4e67812602ca115c5b90e1e399c3864229845608a40404e679c7e1a8436983b709460f442f4440b8816392e28985fa9c73171c6e74e3581ae02da718c0e102dd388e30b84389b7f101c6df4e0f8bda07147074e1d837e135a70dc233045e02026d7c59707b6173a6d6c6230cb608823c7c1bf0b4e135a384c2a508d11bde0df84da8deb035405b46f385360b12378c1311be11bae1ea85ce8c1317bc30444e18bda138204bc047012d0896112878e8d87117436146a388ae1a8a374c37f1ccd11e622e84788dcf16e471844ef82be13ba372c5f11b5d1b760208e6a8da7115c73846b38bde1aca364c08d029d11a622a8468890f115c243417f806605fa0bec03302f90aa601a82a8854f00d415340a1805e028208bc041022d04560208114821300c408440ab807e02aa0c7c043031d1ad62f88dac857b011415e42bb808a0aea302c5ef0c09122622b84888c4b1c2431246818da61a02325c6d30c95196636986588c5f1b4c31746898da61a2233ec6eb0d91192637586488c731bac31c466b8cfa19aa331c67d0cc51a7635a869c8d1f1ad434746db8dba388a365c6dd0db51ae637986f08cc31bcc330469b8de61a6a341c6f30d7119ee33d86828d2f19ec34b468b8cf61a2a355c6ab0d95196e355865a8c8b1aac322467f8dee19fa0e3c6f5038d003637a800c8c8f1bd4323457f8dd215fa36fc6e70afd1936372857e8c4b1b7c2bf41c78c9a071a030c62500c1188e31180608c3b1874030461b8c360182708c5ef1c3909ce2f8827284eb17c413a42778be209da2fdc5ed0bf517e62f685f888d71154235446d88aa11b2237c45508dd1bee02386fa861714641854df5809239a26f9c0471c690dc628b83709bdf145c7494de58392392a6efc1b11be5371e0258df49b6f11747084dab809a37ba62ec0491c352fae2988e08853f013414f488b807237923fbc1b71bbd042e01c810a8323012c0c841938096064a0cac04b032906660258198858b013416242c9809a0b22161c04d05850b0602682c0858f013416341978096065a053c037014d043e01c810e816b011c05a40b9808e02e2250c45f09411f7e01c8dc68237012408d411f8092047a08ec049023902de02380b68163011c05840b3808e02ca086c03902190466024811888f7117423d447f88ba11fa24fc45f093d127622f849c8937117c24d449988be12620c2c03b03090abe01e82ae855b00f415642b3807a0aca158c03d05610ad601e82b488fb117423e448188ba12021a4c04706911b0628a86c08f7f146473b46cd80961b323cfc03d1b5518461818504801b184400640978162025404b85048f37163c080850109fe0264705434981ae0d2437d478f8392035c06e82111bb207b237ec5830b0e178237dc09701651b8e023804b04211b462d384c70bc11b0e2318501030a07b2338c45508ae2b5a185c2370615194662e81f71a9911e62d38db708f117ae6758153180517a62f485810bd514be1f386fc89df05440ae8bea86e314ec1b78566861714ec1b9856680c739dc03141ff88ae14bc2dd8ea083fb10543dd4063911600f436081fd1d2e018c3b1879b0f121eac287859b038a07fa031c1fd00c6222a0ffc27f1d39018e74b85ed007a1b0403187730fc621fc11a8e7b04fe14cc74384a31b5e21ac33b84570b661b743618489031a1f02031c59f1d2e00dc0318013007601c428781ff032239d418587670efe1dd411a81ed04fa14ac0e18df686170c2c13d82810fdd0c2e03180710026064473a823d0a1e11542cf85ed006e00ec18541ff83fe1d9219fc43f05eb38e437d41ff9d2e07fc3d8827f0f9907fe287859f1d2e00dc01d82f50a6608d40f681c31bee1ec20fec88b0bda00f43608063002601c413c87bf032239d419f87630f361e243cf84550a1e07141208273031a16ec297867703fe1b740fe878e867f)) (q (ReplayFast.packedGroup 6 0x19bc1344fa380f201dc158802903093e8616382c900f2008c05a4f9f828604326e2c0791b8904de06581369f3b0e2c1c28517066d3e4604480aa96e30ed459d4a9b969210dc5a34a97817e2c2a538c4ab152d29be09180e90229278622f89e115360a9453889e3894a29ba4f0c4af094e29b41528aa093bf117422f89df13c612ac4f0419d9f2206745b84f9b826604ac5914f9981a23e5e04580b09f2b050c1fa49ed819e030458549e993da27a27c9c329014d3e460d481a316d13e3e06280cd15f13e3619682b29f17005c03280a69f13022c05a4b959f122e540cf8b849f1306b40d18b7490970b944254f87964610dc5904f858abe3a7a588cb1f076a2c42551c13f02212a6e22e845f1552296654d84a51545295e52d8a59094e295a7a9c1171cda0f727a7c0f1021d27b625289ec9e6f02f47154ea98c5602aa0dcc45d08c606e272dc01f014d2d662338b58966b049408b4a8b808a010459a4a8988ba117c54584a71511395e2c3858b08be11841e7834b058537b65e48bc10b9a2e7a6eec45f08c6065262fcc5f086e10d45dd4c5f976a10cc5d94c5788ba118c0dd8184973b2e9c1d28bc0846f08dc2b3487588ba118415840e380da01dc06e80e30d85212e22f8461077e0b1241dcbc1177210dc5b3482b864a0ba415747f784ae2cb223bc03908ed1e965b88b2704962e723cfc14102211e7622e845f00d601a426b46818d022bf40ae8b248d03057c0b08aea892b2f0c0aa84948cfb03747a741378c3e04da32dc65b043918fe6f6820e8c4303741c244b78b0e160c1788e56892f161c2c18ea8837306e40c24495969a2f0c0af8161164e2bfc23bc0f1011a382a1e6c45d08be01f403d84d687932c041e3c15d16550f16071838a853f14942d5864e809f01040278c2c840318841ee417989e213dc10940559bda14746de405385360ac2027c04518c20f2402740518d021aa2027c04f00fa0472027c05118ca0114630804318921fdc634811f009e01146308027004a03bc1628c2700a6013c0218c491ea6315c2e6883b0f4a0e941258c5f188211dc1584053808a31840218c49092a16043cf85a71f0a317c62083a508ce20aa028c04518c2010c62487f718d2013c09e82e502360fc4077879f0bba169c6138c5f18ae37b4620824b08ce1e72027c043189201146308b0f009e04f41e282e50236009c07c84970589013e0228c610792013c7818c3c809f010c624804518c22c3c02983c7079a163c07c8179009e065403d8118809f011463083b318ca08040218c4909260a7c634804f0b9a3d4c62b404f809e014402a8e5a80a731940218c49008a318442584830926125c14f805318d104de31f816880a72c3c07c8201008631240228c61009e014402a80531ea6315c2e6883b023601f409b8c2702d20e9431f8c5f0cfa0a6c25b84650561212e63280431892011463086f318be37746ec87f7188211fc63484671056212c1ea88749bbb1fdc6ee813b0bd1377608d87f7004a17a42acc1b503290a7e24984970bc108060218c49008a3184587842f086e318c171834b1e6e0f2414f82c7004e00a42498495023601ec03a81911bba0e1428b8563040215627c2c1851bda06ec24d4eab89423aac24c4f5d8b2a3d72767c0db01c60cca752c0e11d9d15760698ea48ab315742ac85049f0715a414a85e89f03373404084d10bd13dfe2db864e9efb14dc25f85609ef708d47434f799d7a18022b5ce4d0ad315ac27885689eef145c1bc85608dcf115c3734f758bf63a8c2e74f73847a16f43124f71827604727b7c7010d96154a389c6790e26193a7b6c6270ca9197e32f86ee873b193c2748272849b198435c8e63049a0e742e94f6b8b9212627b4c4bb0a6e15827b3c6ef0ba13d9634786bc9ec70bb415a46a385721a8a7b0c5250a1a0d942a94f5f8a1617e420a88ae9eb73d6c3874f5d895e11a27adc6cb0aa925e62cf85f48d9f1b3c30046c5872a163a335c27d12f117f620385fc84bf07fc0c686c50cd6097a7acc4d100c602022eac5d90baa163a07dc11b01f303ec07c858e9eaf022c06880a71e6202c4774c2f90a923ba2318c68b0c610ce627884fb06650cc619c84f506613d5609f810c9ea704ec0da827087e701ec1f94f5180ea0fca7a7c32907193d3606e838a80170454005818e9e970b9c1634f4989e213ec19a4ee98a3e3ba27a3c14707e53d1603f807707150aa625282a89e87177c26d4df581ee37d2794c50b1e513d06190832b0a093cfe0d380330082049c715464d9c7e193279ec0fd0b1d11ce0dd80251a3a11cc0c241b18362064279dc47509b93ce62ef82709e6f0d2c1e482c09e6b02340534f3385360ab2798c08b01a202ca797c4d51b6a180a796c5750af63cae3278db39b6609ca794ce050bf53c9e2ce84070bed38be01e8e2e9e4b11d415a4f2389be193a376c6250dd93c8612084e08aef15dc1394d07818202fc6834f1f811202b278ec0cd018630da78dc031006a00cc6444f1985b62eda78bcbab170212145de46ab8186188c35584b89e2b3a8c2fb4ebb8b3e3aea379c2e10de53c4e35c870c9e2336f415586f29e1f00f401b83329e1b050c0884f0b828e0fb403c816e9e1318542fc4f0787a6041c782c38f07593c0e09c811c9e03034c05b4eff8a82141277ec5330c9d3bee330824c9df3041c1264ef78352) (q (ReplayFast.packedGroup 6 0x291c20a86b3148a26fc5248429148126fe5238e150e16184c2fb46b393e6391c52489bf0df2135435949bf948e105476c89bea0f7145483d509185e20e12847c5cb211d3b0e2928ec2a11f0fac506508d838a186283ac3032029283683a8a0ca11714ec2b34ba18b960fac22b8ba107aa2aca844c5cb156e0fac83a4a418b960fac83a8a409ebb165c2578f5ca10f06dc0cb4f238bda1b84731870b0dfe3c8a842c23506e11bb62cb838f0dd9420e22f84d31791420611f824e9c4b08b471246998b5e1a6283fc15119553cae13f8533038a3caa34cc597071e0f543128698a0fb12bc22a85ab0bde165c387870d0d761ae47ae8e628d6f36d435b507b8976158a30cc53505ee186283cc4150bed41ce20a9072a0ef14640f64f239e4617ea83ac3d51b0541ce47c88cb1db208fc838c6f909aa36d41ce448b8a56122a564c4af159141be11f8ed712f140e62cb902120722aca836c0d3016541ae2088e4aa0d33f7c2098a64815f02bc1065067995a36941d28d908acb14ec1b785648aff17bc2bf4f9d8be236c47ce504182aa4102832c53d1bc5418e33a90628aff3cb42bf8e630cf2418e386839c9e5b13ac7965005a00a1b92830c083017a028280ac53d202941366928cad02ba305a7ced04d0dc13c3e039803d006e01b47ce8f0ea0bf0dbc17c8332a063393c1799030893314fc24c46ed8b5e1bb437542b585d60ad204bc0d3012d19ee15c867aa0bb0194015502b871e40aa82dc38f077141660ba81eca0af106482ac2fd0669414e2e783a108d1198e331870486eb0cd41ba8336a08709042ce9042a0a316742f6904f871e40ba826c4eb0af609ca821c38f2085412e8228916a093041c3d550478b821262822c51b1fed383e28985351c1d410e2de84e09ebb173c1cd8f5ca08305441d6503f8096013425045038a0607b23b9d03d0ee5192e0c7864b0c753c862d88f20849b16c411e824c8913148c25585ad091140ce35d9032a07b147423e503b806200d41d75039895616b42e8502f88ae40ba72dc0751cb540de68e810e9d0b009c0148e84a06b0d7c18b46df8d3a1b7a375c5970dd540862cb90209dbb0e3c76e46118a921842819c2a51eb91bae2d786eaa06301ec26e502f8b72398a816c53f0b8a126a815c3d5075909362cb824ca0530bac15650278046009c0a743b98b5e0ee21bac3750561378628b8de0863b0bdc18e4e218a4e3882571c4af15c5409604780a6a0470bac158449f804e043a14dc5a7097a127c23d847f05c20a6c28d82aca04316bc1ea85d2a03f06d40c9501d89562b6280dc235203314642b3446b8a1e166c2354dd188be20c4705437b86f637427adc5250a120a7c2578f5aa02f16fc307501583921464282500f89e216043074f138502403c789829ea0273af432749f786fe27da808c9791c7a1b92538c4af14e1403e13185b10ba119ee22b867a9eb3133c7ac460988ae1822761c50b1d85401e285900680a30b5c0284091859a0242389c5b70e25097e2dd825e9e23146c7884f2d89ce3cb2361c4f30d85402629f90089eff14947bf42a780920a9a195c32906553f5e0618fd69fc3031c0504faf81863eba7e8c1b71fa10c1e1838fe0868f0c841a34f4383823d0a7e7c1bb1f9d3fd61738ff49e7706ec79d4f3983823ce2071c4f301c53d762848f5c8dcf14b43734f698a2a3da2683c0c31a0d3c760678f1c8dbb048c36e46d38b661b4a10fc0c1043e3aa43294ff981a23fe2806c13f0215013e01f804e80a70b840294f8981a23e22805c2eb10e93ad61708eb49bbf05d46ef4dab85c236aa389c27d0e2637ea804c5c51d553b0e7618f7ea00f3af47bf50058cf21c142fb50039b6a09ca264c4c90555400626f84e51e55393e17983f4837b06f47274fff8dc2199412e4ffd85b6033c30d4ffb85c60d2c1634fcf85da3f3a7fcc08b1e6215240584ff78b4e11ea7fac49305853fce06b83511ccd3c961768f249fe3007415846418cb219027f6c0e1071906c60ba81b090c7145c28242a78272218a028c051054d0c5e17b83169c07380c2ab4fd38b0a16242f24f5185c60b0a78fcf1f01da3f4a10ac0791ea1083610a84fd04193f8e7f18fed12593fbe200839508593fb67f1841512a10cae195808d1c66023a7f5c51f065d3fa672a83349fc710247f14fe788c2117403e82b09fcb034c7334fe3881e24da07ac13f021a042c07a84009fc3008c0138397029e1002717c517037e157c717832e9fbf105c20a8a549fbb14dc24c46a99c561aa41ef4f3d8a2a11ea07fc0ff1e7907660ec85049fb70b647154f419e82029a7ecc03505aa38aa7ebc0891f5d3e4e06e8f929fab051c1fa4fd39b7604527e8c48f032614f426d4fcf88ea1362028c05107b93ce60a48f389f9b0bb41584fcb85ce0b127e4c32d014d3f1e0a485df05e60fc27e2c29b05c20ab27e1c32707093f0609381af022a09ac7dfc66f0c793ef626385150ac53eee04580d1014d1d763b0875d01013ee60788f9e9f6f004400c80809f6b003c00b80809f6701d403c83f4868f112c1a386208cf71b8435f848a8123011414c867a811f023c04885049f6307ec0554faf867a02b211bc519046d3eb601b80d901011a1e166829905760a9c33f86869f57164c2fa42038406081c2824fa980ea01f41c5851707093cee1768f3a9f4f11140b74fa58c46) (ReplayFast.packedGroup 6 0x12662d0870888b30bcc7a142478b32091a226c5170ac50eb62538ada875309042738e4a85f70bbc1c242778b8a1262121c379066a0cc47a482fb1f9a3dda0c4c3790acd041628b85611c5e159a006c00d020a10847b583d5001a10544ed414d88422ae2082c40903110036121800d1e2a165c2d885cb020a14e40a6818907d60f6c6d2841b0a2e36bc83c4105848604141c7800d1e2a165c0a6818907b610ac83c87030c2e10e44a083631235090e082838f1e2a05340c483db0cbe2762082cf150b62172c1208105029a06241f583db177e090a132c3790a72406a121c5970be2398c5394105820a3c542e5814d03120fac1ed8bbe820b165c2d882410be21b84377814d03120f6c082414d88420032082c5970b62174c13188d4801b3c5412686b5089a15342cb824d0b6209042f885f31346285477d90790dfe1be434d86b91cc63b6c6da824320760eb41d485d30b9e13ac22c82d904ca12d436387ad020a09dc0a6800c9347276c2f9c44d1e2a165c12685b1048217c41ea8ac7142a41e456086ff1e423b6c13d8ac50be6268a4edc24d0cbe27c2226c44d071e3daa226c5970b6209042f8844d1cc6276c539c6ff20f11136226818907b6172c78a83eb177d276e226818907b6165c12685b1048217c437086ef1dd9113678a824d089a1ad61c78946889b165c12685b1048217c47ae8e8314e61bfc37c869b1cc636d427589db07aa2f145df844d0d6a2d924edc597049a3d747418a730dfe198478a8acd13b53a0e78a824d158e0f547418f67978a11045df4f5d8b2e16c412085f108323d9c7ae90789ed73c5412689469ecf10645e28e839ece165c12685b1048217c437086ef1d0640827b3cf15049a2b1a7aec6ff1ea72f147314f1588523c521aec2a506b93cb625d847c9e4701d41c24f15849a10740c483db0cbe235a04ec52701390d761ae83169c7b38f4725465f8b2e16c41318acd0cbe174a787c52706c6154a716c5230aa536be1ed86ff0e061ae430b8daf1c5a10e277dc5b104c63c542e94eed8ba63a0e13189f09c9709047414a738bf6392c2858a729dcb07141394e218a1a38820e5c1cb03213b0629d835893d70d8c2ab49cb86ca14342ab49c786b610e2180c53b0601269e0948f528ccf1354708429f8a923baa126c29f049a24da312c40308a50a7e2d88593134109367728625031216c42cb83db04fa090483186b90b9e128c2bf838f049a40047958ec10b96269c4f789d90a4a0a7c33384ab0e1e277c4f5868d0d261b2c2a182bf1bc6272c204809d138d122629d84889dcb18940c485b10b2e0f6c13e824120c61ae42e784a31d82269c771c5191ce53b5e1b184388c4b165c3128ec18b622682754c5310c9d189620e859704fa16c4120857f071e1892566c59704822b324d3c5b104823cac12689769343090413e90010bea26844d34e178392084224dc5c90a86126a6fdc07700ea09c26e4c4a30ad12e861bc8568893b14dc24e464d88ae19340ff4625849a276222dc8f3057e23f2121c45b0486189204ec2f706be38842a9831b035a128c04f809d1b92087415b86531d520d0a55cc18911c5283635c859708aa385a4d3d0012025268637c84e91b6a37ea49dc597141906260c48ba1050609e42e5842907d6268447c85f112760f545df8ab8934326844d34e41838a2ad24d0c4151306410c4d04e298a1e2ad270bcf5d1cc52e865d08952908f117c4234dc98a863daa6c0c0b907f6319a5d0c9510b62062413c9072959b098c77c4ab9838a09042d88597071e372250cc01914312ade28c8562956b09cc71e85fa956714dc83d4a7f8a2e00f401b905f1e1d291e2cb902a948b151c7204a418a1617ea50cc0670219285622a8ed71d7d2836131823d1df127ee0a2816e93af041c64e48499df61bfa423c3951dc50936131827d048216ac2f890631e5a0932333d07d053d139e0c686750cce09721dcc025029d06260c488f911c6139c1dc89508d6b410435a43b992760e3c35986ff0d421ae4810825507711ace2cb90788be7145425d8e7289cf10a4471827d12a5137e112909089130dbc714439388be150c6f1418b9c9618545f541898b961acc0c5842907d628342149089085209042d885cb07d6391c5d085971b0606241ea8519046a14e42b189d7082a099c25182631ecd062e359818b211e42242e583eb0b2e360c2f983d509ce2ae455a8391882a3b0a0c5c6b30b2e062c50c8a1b082a17dc50a86f909be135414f8a168317062c35942759f7607b2133cdb10c263bb4139418b92a209042d8859720f21be426a8db5073a254a0c4c5f1048206245688ab713f62b320c4c2410b62165c20a907920863c8438086ff0df221244238ab515660e4c1c88e3f0d961ae46da850b0956148c24485550aa640e42e782750312062c133814d001a3ff24fdc4ab0dd917ce4fd82410b62165c20a9043200217cc5594a159432286c50a8e1720f1139e26f84e713f72ae44dfc4152085139e2d885cb09be0fac22f859709ce106c8348d8114820f542998531134241d453f44e7848216c426f845f0b2e1054520906509ce14cc791838f1341137e2cb84df143641e42d586f909aa193c298842713f5137e2cb85b112a609044df90691482137c83885fa9483193c389870b09ca3b024dfc53708be37840e184150e26137c77246b38b2e)))) (q (q (ReplayFast.packedGroup 6 0x38c2c385832122178c32f4ae7875a217a572c85f01c62b9457383ad0cbd2b9e27c84f30ac6062462b8ae104e92b962c384f90a0213cc2c185e318ae2b847ae8211083e3cc21d6c0e30b0e13cc2c184a31ce6178c1d6485f90be22f2570c45f08c606dc0ca47f78fee2d4a4c4c4270239217e42f845f08c607bc0cc8989170d217e42f824108be117477286770cf238fc38281ff15c22b624d8c59b13612b8674c8ae695bf06645c349b18a1e3b9a42fc45f08c607bc0cc8b870b0e160c07184a30bc607bc22f8adf001a217a4c4c8fd031a2622071c0e317922a9c5698287051e038c72989b113672e1c82e8ba29363117422f89b1136612944d64adf95ca28a40c689b495a713e4280828f16f12ac65588b5a875b2b7c22e845f12ce0eb45704acf959e0b7c16e8bb2959f3c645de482b88ba11844154ab196a612145b1477f8efe2f22553c45f08c6156254fc45f08c20b1421382c2952b2a7c54a841515a52a7e2078409156122465d2846716d9223e5b783a5162d217e22e845f154e2a7a3bfcb87090a2ec2202cb8b1721038e22f90a10bbe11742028e9f05e2038c14883cd0222114c1fd8b67165605445a74405880a2b3c84c4405a142133c07185df08be118c0e0819509f213cc2b38e89080a390c3bf845f00921f4444887811cae063442f8b81165e0ed45be477fa142390c26780e309f213cc2b3838108be118c0e081951bd637343e6888f0efe210c0c690491631390e27c845f08c607040ca850116f30a1c10740e3850e13e4071850108be118c0e081951c852b3e22e845f05e23e12071d0a10bbe117c23181c1032a1174143826f159e428c1788e9f16f2038c8528ba281c71dfc07150a588ba117c1788e9f0abe41760fa8b9696f3117c23181c1032a2e1a567c45f159e26a450d818d16f209ec52440df8382161c22e845f0b063a7c06f905ca14742842ef82911075038e3c080e31f01428622f845d09a6070483484f920353a46748909f82ba054c589509d838241a284dc1bf1bed426627c84f3051e159a729c4f909e6394a84bc07906ee029a82ec4f909e6159a5cecb9d16553a0e231846100da41722e8ce830ba142560db81929d233a4458a509385e637da5b5c1a703562daa848c4f909e6158a5bdc5870b0617925acc1ab01960882157c327055d2abe5b4846716f52a9e55384a7155d2d465ac8b508463089c11886cc97172c6c1d28b8aa11f2dcc5cf824b165542360db86cca113117422f901d80f201dc26b440588be11842024adf88be2b7c25784a515c92b7e22e845f203a2b7a841c551172d41f627f845d09e61184174907b866a0aca83cc4a70cbd41d62f282f31c3941ce17984d6a0e33ecc835c2ef0715417e82f894ea0d30bc46fb506389ee13f42b1505f95722a52829d05319be056c5f9505382aa05845f65043a08632040b08bdea087057c8214e5185de3942245ce371c1a122a823cab9129d410e0b18bf2a08334946d284371b4140e65808b2b02ba2d9a735c2d91cd540d621a84331b3d212642485faa057133c26880809533164c54c4ffd80ce01ac1f64fab982233cc0ab8ca893b714c44ed49a18a1226827bfc53f0b8a40fa7bbc4bf208d3dd676c8663049d3dae1528eba9ebb088c0f64f49854a104c2bf4e6f87a210fa6ffc0a70a32023a2b9c5330ae5328613e90428aff041c650457b85c60b122bcc217041915d62dc8dfe8adf0e3c2da857e875316ec1d444e18df217e218fc5790ade15d42bd84e086330c7c27183189bef117c22e84d89b6706bc79444eb89ce39bc27545739bee3d242b98db29e93193c2b68df69e8709f47bf4f218a1617d21cec5b7073937fe2968dfe9e2b16cc7bc4f058b4a041c1274efb882e144c76f4eed811a00aa321c2bf11c105f600688ec8007069410e86570c86187c001817c9dcf103c55a4edb894e1b9a202c2e705850d762888499080a0d72761c5f121193aa628b837914b70bf452d4e2f9c5e126273cc5191cf13a8e6b184671a610ede2d783b69d073a8c7d54e45894637ba717ce6f09cd38b61408ec2946f135470c4a03946e09345014e0f87b62ae2703c50f0b56129c71b870f0e1a1c2c35d86b90c26414c75f4def8a6e3dda6dfc24d11d9181e30a860686bb3d941ae4db787a63c1252dc419065d2616222840092fb25f413e89848c0b105420b8a5a8aef181c30284e90aed180e2f7853105ee1b6c33b870f0c0536be252896095bb142420882a515ba139a5e2c4151d7d17f6292860685eb0d8c2fe82f51b7d2d9620b8e0e95bb381c81a4acd8822126473785fa958f129471649a1894a3c3a383c5b7134117ce29981c504fe1c1c2f94ac5808a010c2454aa99d46139a550c5470c1d2a662d6850b09563dd2538ca991552129c5504a5994e22962560c4ab094a2b7223cc5a70a7216fc23c4a7f880e16741ed85ab1b6d29ce17282c488f314542638fbd0da211e42b08e450bc528562da8e2693e3131c11a856893b716ac3004649844e06c2005c6390c92002a4ecc0830155268e08e81190b8603e23d6cd69192e0e946b146339a2a348c1d28c80821318cc084470985f20dbc197446b88d61ad67378ebe84eb14f40e4822704ea08420c4c5170311197e22e90828be7167483c45d38b6a3aa22cccdef14fd13ae2d08ee6891716cc24544e78b3a41aa25ac51720bd) (q (ReplayFast.packedGroup 6 0x2a9c0ce405390b62e9c02980a908ba1184082810b1f1a050454b8afa821704145d3805308ba118459182b3065a26cc57d4105820a2e9c22e846102160acc5d38053105602a421b832d13662be2085c0a9020a10dc42d8ba700a620ac22e84611f0e3e340a08a1302a62be2082cba708ba11840828ba700a620ac0548a2500a62e9c4158acf10b626241708369150a02a4099826115120dac1578b0100c21a5c0a9810b163e222c5a2410b90560db40a0810b169d0db619d8b2116260db419e855116062c6c06a8e6686d70dac5d34a8980a62e9c22e846113663e345804369950a02a40998261174e20ac22e846110ea0acc03e832d1f1e0abc030869706d22be40a9815d14250abe019802f055d2a165538a84944b02ec5128f8f01163f22170c2e1174d2626544898915fd2a265d3836b00a5216e5d3805308ba118442d8a891f1a2bfa544cba700a6216c2c385830bce02a4415845d08c20acc1968afb15f22bd42e684370832253a42dc85b131302a45d3815d02a62c9c4c48b4c90b702a45d3885b02ba054c58e89891685216e42d80a90b0e160c2f38ba700a626cc5448b2310ea01f454bc10b02a62d22544cba70b9a253c22e846108320aca509cb2102162d1a42dc0a9174e014c415885b1f0e26ce0ae80a890b702a45d38053105621d403e810b02a62a6a029cba71426014a254cb7b1bed0abe57881b915e9014e5d3845d08c213cc02984ff20f5014e0548ba7055e014c06680cb03c22e3a029cba7152e21d4035845d00a626cc15780a9007a1254254885b16960544592485b82aa057c58944a9951a3e6c2c58acf18be161c22e845f0d7e0f3c5458ae515122f1c20a8abf1586216c25484a70d512b965468b1102be1a52546cbbb02be2c8a544c5870b062a242f08a8c952f2a5c0858e3290db117422f84af095621b254bcfe7174d26ce4d98ba6951f190410e4201876a0802542c04500862df234ac695175928ae0988b9a944b033454b4a01806200cc58b49e99522129c54749e7977a2dc45d746ef96ee1bbc5cc49df88be277c4f4820f095e279a4d3c0ed134d041618482b2815302a45b38ba714022e9c542844520162c3c7f384f909fe011c0698a251f7626cc04581050162088c37e8a2b15be259c1488dec95bf420c5e44a2589e613fc51249e988be27a44ef4a8594262e9a540cbb7067a2eba2afc45d08be157c70e4a25866a289234acbbb076a2ce21d7c38f075d02a65d384ff0b161a545428a8101510dae22e84611f1902a659f803f0152161c27c84ff08ba11842c18aef005e3a440ad80bd20162d845af882b05c21e7c68b8b5d06b22d6c1598fcd16ae179c19e830916c604d42e6836a950b1a545424adb9bda259c566cbc921062ee2543c58709f238ea542cba71c6621d403c807d1f4d2a06512832d080128ae1578bb8944f13e422e84f308be134c84d8566944b117423082b2855f117423082e9055d288609c8ef28d7f012407b86be8d2b2e9c34a8a1385d221d2505cb1516c2058c57746a7828e05ba34acba716ce1a54170c2e1153d1a5634a86a71403387c43a46a7888a21d4035907d0d7e03dc59e469589fe13e405483590b0e162c22e8461022621d4159900b00f201f41658e1f06120f3c7d3842f17622ee4061833d06d21a543538bc102520ed45e383dd082a2a024fcc0d902dd26ce22e84611f990dae22e845f150e2a1425284a906d52626078887500fa04324c0c5870b16012402683ce8f9f011c770421f83f2087a3e5c329083515ee22f84610af51b367658ddc8d7f118c23080371dd908c60d982050d99063e0d08257031d038e27c84f30462038c846856281c7038c2798e731c4a0eb60db906881c7161c2c18aa701c5083e25384a512cd038e57085e28057038c5cf86bf0056094c22f846315be00ac13c80e3075a2f2427c850108ba117c570820f045a217c26946ef84b62cca35fcadb005609e422f84630d7e06644d989808d7f038c01582790b0e13e428084f30b06083c57085e30ac62622015c02b15ca1bbc07185870b0617942f1845f144a1f343e8845d144213e42798a2b0a1e166c3e5856709a21ba450d8a0113f21f3c35f86131416101c2fd4a018b0e160c07185e308ba2884515859b0a1e128c5668a0a8f9f128c3e8836f06fa28047ac86e707ca284a3e5c45d005628842cd850f15ca1bbc2c3858301c6178c2f282f30946172c22f87cb0f9e13cc2308a2709ae066c5738b191656286c5058fcd159a296c4fc4b2b972e2e7c5b38bb9019604c41b38df09633117c512852308ba288428784a306b63dbc74c4ae785162e8a377c45f0056289422e8a211452129c32f8ba3051600ac5148ae509f213cc2a690910ace41a40cd86ef08ba28842ca845f144a129c3e587cf01c62e5c5cf8b671782032c0988a2b0a1e3a6438086bb08d20b5c6d646ef88be00ac51285ad08ba28842ca84a707a2173c37786131d3228aa572c02b15b7038c56d823510bd2b6e11a898988be289422e8a2120f228a2015c02b05122e8a42fc58708ba117c2c190750bc51fde22f846303660652382c7f716ad00ae46b89050a0213e442f86e308ba13cc231846115ca2b9c58c8c5715c23d7410880371f76022c798802b210a0f3408889710b3e262476986790e0a2a542fd850b0a1e2b6a4c4c58b0b1a052c4c481009633) (ReplayFast.packedGroup 6 0x38fc0ff87ba87bb1e4c2cf83dd1d7a15ea1eec5ab07b9174629b8f768ae7071c41943dd8a32018c41c41fd838a15ca0e3c1c707ba08740fe45998a2a09222bdc011006e00f477e864f0ed214c425a876a83fb00443b287c70a6616ac0fe864f04fe1ec20fec7c7006e00f438587110c26185c27387b50a2e3aa417e90471c1e07f44e3833287bb1f140e3c1c707ba259c12687e887bb00440e387791c321c2c30984e7178a1a92186c03b007a145423e8249094607fc44341c78022071c10e877b049a1d9a124c03b007a3cb20e3c21d038e3864385861309ce1c4430b8037007a1e343d182fd0a2e3aa41998599208e383c1ad84030871071e70c870b1b620a0437281c7043b146403141c78fd61c34330893a82e708f4202411b9c4e021e30a8a4080231d5c2e884150ba2004408387570ba2167408d808714821be426a80110f123d0c0838784810f00442e887bf0d09004604387570ba200dc01d81c90f7e3d74283851f002205cc42983dd100a1e8420a838f1ed505ce3ab857b07b617442ce811b0bde3c8437f86f909aa3d0c3c287c10f7a08fc1c7902f0f8607f41244011807600dc0e48f5d0a3e13d408d85ff0022003c20e84270836053c7f740878d0e00dc01d81c90f7e3d743f4851f0faa046c3ab85250ba216742f781ef007200dc01e84110a26290438086cb17be328c594830d06221b6c2ab808702e6071c0d280c70ca608721eec57b0bce169c1ee46a590de201434bc5a709d51a1e01c803b191913ae01d803d0a361202124c24907261ed2124cebf0dfe1a6c2e885a108aa046c2f782a509d638bc56e84a30f6e0afc3de85b5071e0ebc1248e628d0b041c3d0464d8a4a15521edc03b007a0f6a325c2411569179e01d803d1d8a0f722e8c5d10af600ec01e83db105117462e88e99107d174637c84d502361eec3df88331e861f622bdc57b023617443ec824d0f7517461b4857b0b2600dc01d85d103921efc11187e903da3c8428f851d0e021f5481987e28ba3046c1b4857b0b2616ac2f78037007609340e487bf04461f140f68f210f0a147438086ff047e1f0435d8a0c8b8f142c7bc457b86d2046c41c859d0f7e259c3f58f210df213547a187c686d320fc1b4889c8abf00dc01e8c191b260c446d144a986ca3dba231c4ab10d5113e2c9824b0ba1108e28a8480880b115473243dd8f7e21ba1b6c50b0bf1046e08d8dd306d90bd628582f487b7169c762436d908607243d58107007200dc01d803d0446328c0f6851d0a3e21fc152880a8237046c1ab414d8262326208dc73702360534210894e829b053408dc06f002a01cc21783f5023610ac1b683b30582101400687b707b63abc3e143db87b60f72202c073002a0ecc16083db0fae0a0c72387e507bb0ae46cc436d86da38e43ed436d801a10a43de411b8f8e01bc0368011002a01c403982831b9e391c2e38dd7110e0b1408d885907a610ac40f82b91a9e334412d8d7a86d70ae46fc43698f9200343f643578f9a210c450800d0fdd0a5655486ea851b2a3c0b44231805e00fc79b41b99b8e3bac0c840f58b76193202ecb3d046206e4225823101761a9c0dc8357052a08c402e81e505c615ec2c1858709fe03d43668e1f1d9612a414585e505190d5e0dc87cb00b90a5611881b9089602ec4fd41b980ba06e405d8053054213fc2c584f3065e3cd420041b98462017405d84ff0b1606e479a8985083506e602982a109e6296c11880bb037205ba146c36906da0f7437741b980ba06e4033858d006e162c0518e0b07f604020dcc2311eaa03c405d84ff027e162c4c2816e813f27b458380c3171d017e01b846308c21f3a02ecb01018e01741ab805f05c615ec0dc8b8d1662031c5c883b5055e2d5405d834d018e02f458380bb00a60a8458d840502ae027c5a086870676399a0dcc05f06ae0b8c2bd82af00a60a8422e845f05c20a343fb8295165a2d7c5b18ab116b60ed455d81b916a10a3602f8357055e0a343fb858705c2160c2f382e30af607746f6845d08be287c5118a1106d6279a146c7f70e0a0a3459e8257170d0a363fb828d0ddd0f7602982a108ba095c5be8b85155e0ed42e68abc85c7161c2c582e3079d0db65cd825717010da602985830b0e179c22e845f07ba223c1b68f1706d22ef21eec45d08be281450389b906d61e921b6c053074a383c5888a1080bf017c580436988ce28721abc05d01761a9c118c2af16cd0176580805d088e017e0648bb880bb2c0406485870b1601741e7842306d22ee202ecb01055e0d5c1b6805f046201742258b2c8463112c5af405f80a60a8427f84f3066e113c5b3405d885e031c05e82af00ba017c029845d08be112c5828b5516b60b841188299076a2ac415e8a6115761a1415286a507b90db61ab8b0101920abc02982a109fe13cc1998b5d166e2ea45d983b5088a2ecc0298bb5062a0e845294357960202f4064845f08c215ec164835716150b8e1718e56869b04fc0b742af86da031415780bf15d208c45798f8f05c22bfc1a68af7090a014c0ee8af108ce117422f895486db0784157434d869a0da21b5c053054222442428aae86d3117c2308f5085c30bc42af42b38c960452157c0cb172d06760af8155163611dc5a0410b85a638aa029cba720162e9c22e84611f9a014a082cb9503be0672054cdbb14dd014e029885b0372))) (q (ReplayFast.packedGroup 6 0x9d628c827486af10241ab419386be064a231c13902dd113e2cb8edc875309ec1d443d98b4a0f62212c0bf1f210f6e05e89d8870f0a0c1c341418282050c2f442438a2e090a1ecc23f1df10f2e2d28ef88763167c8024091806a02421d5c9e100a50e4620a8eba870f07245224385835604da1b4c94f157224b21abc5a51e0d0d262c08585079d0d0e0268049072a170c1e742f989120dc41b7851705f214ec230845f00a63f2c1508359096a3b3c1138f96861b0f0c76841198232383c4a783d312850466496892b07b224d207cc13b023204741e580f88577130c6fe417f801e373204ac349016e02cc1c58385012a14f443140ad9fc2001c0bf40098c5e1a24056800905750a8e096824b04d1086607b86c883e7121c3488340838f164c2cf89d0837b00c40178bd483270bdc2938340816b07e40fb8d4a80e7313c62281f518b101c64a988e304fa23e2037c0331ded01b60948116807b0ec42b883aa8077003c04081bd037e178a01cc515098e3fda01bc00f00923982016c25514dd00562608560802707fc72f8e4a802301b4634400f838e0a8c3928011007200ec0f980151c8e01bc0098037001e1df43b487750a1600b43bd85ad195e113c69b4013807600f423f900f08f9003e037801300e2004415180151c8e064c036800e80df0a8c00a8e4700de01c4039838709ad01b66c381fb1ab100de15180151c8e07cc0e3806f043201b40168887094a21ca016c015054600b4037803680db200425287fc801f0054007806d002200b405a8c5b002601c400882a3002a391c0c9800f00da00b405a8725007200ec6238c3f184a07d41258c51051e315200ac01506d21cb40f9850b061a1ca41248724802b004438e801508520a8a0f8c59f1c810056039802d05461ca413c81f30022004c00a82c1201207c2186c0110e3907c6392823d038e07c447e882f1002213c2f886e5071e1a5c2de8675080a21aa0f8c757031a16ec2948725047a00b42f6859f061a1f5c3ec87db071e19ea01bc06d006e00f4039901709e213ec19c833708860e2a0e3c02d03e201bc40d834306ca204c15181c706ae00b403782a3038e0e1e01d803d00e201cc1ed851d09b611f21abc02d03e2205c037881b00da01cc184838700e2135c40a84a50abd0d0e01681f11046144c392859f00de00443b5806d00e60c241c382a3001e02d4009807106861f5c11f81c5082e2ad413c81f903ea391c1ab434383e200b4411872506861b5c3098efa868707c401680110ed601bc40d85291046144c2ab41f1802201bc0f8877906be149c3be851305ee01b4039802d06120e1c1518725002600ec03883911df61c0434986cb0682154c15b84a3068609dc0c98775090a34a21c8c03d1b1d0d0e008803b007a128c233877283e307c40f9c06f0e9907c63ab850d0e4a17b42cf85f506be143429a82f700da01cc037802d06120e1c151800f002202d400980710e021be434986cb0aae154c25181f306862c2415b861904ee07c41abc193188507ce1af850d0022004c03881f303ee18640c88b7e8697167c790402d805a10ac451872500de225c285859f083e21a420789790dfe1a6c213884310ba41246db430d8a16092613d9010843b0d8c15c8d94838f0044009801500e6071a037c21d04921c94016806f007600f40388271061a1f043e487c70f9a1ec428a859908fa17b4214823f0f761f0c25187bd08ae1bb2186c23d061a098c2d8802d00de01cc1ab834b08420fd47078d76861b00443bd87eb10e6392c72f830c8697004401d803d10521f643b785150b3211f413d882f094619a2124c249054700b4037806d00e201cc3ae42498a7211940088013002a01c40398519203608d473d84d90b8a3aac1a584290581086610c8462843706342ba4219895e129c44141c78a7e171421282c11d55018e152857e805b071c3d4802d038e092429987ed04fe071411f84eb1e5e15b432e857b049d00b60e38063112a1c6c1248533007200b401e85e70432086c3f687a904fe07141c88713047e13ac797889d0ada19741ed887b107e041c77c8ca3193a0a8c14586f11901194e0ab8cea8bcf071c3d481c70492179c0e287ec8bcf071c03188950bce0f6c43d8509007200f434286530daa19342338ca304960a3c6b94685838e018c44a85e707b621ec28482490a6600ec01e8ea30aaa1fb436a827f1e5d179e0e3889d038e018c44a82490d0a21ec2f38f5a8d0b018c0e38895049200ec01e851d090211f43d4859109463c4c3e44653838e092451b87c88bcf0a043e4457b820e20fa275c23f1e55018e0e3851909d6018c44e44eb838e1fb41c8c5ab0492071c795823f0f5109260e380110ef9071e12484eb038e00442bd876f0ece1d9413e83908af7071c285857b03fa1ec22bdc24909d6071c2928281200d13ae2c8859d0b3613ac414457389463ca2124c1c7002215cc3b4876f0ece139c37c84d5049115ce0e385730fb23a6c3d8859d1c5915ce0e3850b03f90f760838a4683fb09fc0fe42499e861d920e3c573038e179c2bd853307ba092428990130b6e1eea2f3c59f0f2515ee1ee824900221d8c2cf85190a2600dc01d82350ece07b411f81c3082e2ad21eec1c707b909260e3857304920f76008876f04fe1f62124c519002200ec01e83dd0a1e1dbc414847d0492128c4178e150e1e) (q (ReplayFast.packedGroup 6 0xb4e38a8da305a6365238ac2dd059e3672377c6ef186e02f45f740c5818a1c5c38a471986ca0d8c48347178192030c5e5471597e202f461c40c5818a033405f8bce8cc71a943314713996a33546168fd719a51c26098812518d9034602380d101011c166838f1d18951bc62558ac88ddf031405f8bcc8ddb19ac327412f825604ba375c0c118711ba61678d968dbf00fc61546db8182031c5e5420180820802097c12f024632f236cc125026631ba085c04502151b560fa81f918391b3628b87088d8f14742d38dbc8d8713cc27f83328b93172436181ad033e3512361c5c91a72068c6ad45c9834206bc0d58d3c84d3351c0cf8d5c836706cc0c8402d824609540168fbf04d10c4e2e483ce800f07dc00343118d860c4460b830f18150c4618883131b211b0e6c78c11062a368235ecc53067a359235acbd3067a303a352cc27067a3292351c1a7035634c2331cc9b184e31e46388c91024e198a329c653180517462e888fc8d3f1b64787469d8a5a1a8a34bcd2502b23202348c1c90d1f117428e8504873b36d426a824104fa0e72007c047001d01b607682db134e383c0364689825e04cc09a8c7a86b313fc27c835885d303741748fc28d0f051c1f646858bda41ba131c8e904c6259a341c4570b720f4c1c782b90dc21a7c6fc45e78042179a33dc025021919ae2db85b30b6a283a334c43719e5198e12b8f1e8c5b320463c815317bd18966878d77086e35d22fec0d301aa0a5a2a0c54106b117d613f866a8bcf007c12245bb809606dc04040f5847a03d21c2c13107090e261c485fc8afb33ac679855119f115ee01a8033005e2fd22b8c5711492286c13d89a88ae315c44c1828113e515c613f827d12f515be13e88bc84bb16dc12e456b8b7e3a5c14385e48aa7009c01482448a2b0b346d644c980fe01ec1f644b98b3e1c1a248ccad1e1a3692245c27f076112260b6816b091216641f384510ad512260b6816b0af616641bf8f82890f169411f856e88df1b04526446da07e22221efc23f08090a76176829d05610ace0e481ca8157023c7a0406d82520f7c736806c801714747fb4007833e002c31680ab000a001c15943bb8b8212f42d385e2863b04d47d2424f892237620a0c02f006600d40188c8b17ae0cb4644405780ae00cc01881410eaa11b43c3859f063a3b7c37f86610776093a18ec745005e143c28587e1063a1f9a236c755006600c423687230b3e3dd218ed08513e21b042638325063911b611f82410f050dee1ab85a508d909662858f091429050624382590836050218cc59f0d090966433879709121f720a0c745090e0c640a0846f04b20dec35a8892828300bc01885a70a3a122c23d81e517ba0504088448b8066122c0f28d34891700bc019803517ee11d4604431d8a3a169c6de847b1b5637640f28c0d17fa121460a43198e8a00bc11a8519063211bc3608039098e3ef46ec81e50a762ff460a8dab090a303218cc02f006a14441bd86bd0d061a3c37f8319063a3afc1ad908b104111be24587e086f70dec288846f0f4d122e43c87990913167c77d86630d09121e019803110121e2c33487d288db0e3c36f43bb847a1eba12cc2591eca00bc01a867a86f700cc01a850f0b750c9e2df85e4855700cc018857c84b31424236405b8dce38345f540578eaa015c210875a80b334747cf40578e8a179c34380570e82107c2d9871700b21fc402d88191c4e1c2c309880f0457167420a8a4080b7169c2638ba10992130c1f485f480b31c5c02c853510310166713870b0c26139c40740578bce1d043a286870ae20ae45f580570f72169c29585b30e1e38fc24384a30e2a1c2c309870d0d421a6c2ce838f207637e4273822b08060f443d982ab06f5015e3a286870ae20ae429585b317d61c3c71f848709461c34349848b0aa6169c01780310912015c3a5819300b21fd438c851b05563c446de8c0f194a0c9c0a08d950aa23594114876c80b31a841c7825920a1015e3438745057214ac2d98beb0e1e38fc24384a30676179c000805700b60164017854d0d82145473984b90de61b1c607862b1f1202ac630425984b20eea244c281091115c639d855387c20d0c1f085c30da2169c2f285e109461d2c265852b0ae238dc2a9859d0b3e1e422a9c50b0e1e1c2c36586130aa617ec1ad86248d0f1a1c20e88568d0f226c01a8031106e167420f881d0842227c5f5870d0d361a1a2f3c7550e6a143c2cd85e70d7a1a7401a8031083a1cec343c415075d0dee137826d0ae20dec2294685806600c4840446d806600d4252846c8cf70d9418c446f806600d42d1846e8afb1a6c330903b0afa093a334c59f047e3dd218ec02f006a0c7229ac2350072131c0c185690a6a15fc2fac26f0bd1179e01980350b77166c23745ad824e095408a8fbf1bcd003e0078e5081bf003c06f4599801e40aa23cc00f08f115ae007856a8603003c180437b801e0dea2cbc00f1ba115fe00789f6854f003c153457b801e3e0224ac00f092908a600782288ae3003c750456d801e1b0a2afc00f0f3514fe0078e1a8a5f003c2974535801e1ba2294c00f1c91130e0078e4c8983003c7054081801e0202100c129040112260c68488896b25f4140827f13e912262ba8e0d0ba511fe0cb8ecd036e17a208ac127022902b60d280ac83e308fc0f8447d8b42381a233cab91405) (ReplayFast.packedGroup 6 0x2b143a341af835e3f8c5e3476380a60a847a6833707050bae1df8bb0835f0bac0d7876305e63f523b1c3c10ec606bc17982eb0a9a1eac3d780ff1f6640c479a847107fe3faa3d7c1af05d6393c0a186968f57109c7a647a187e2049a3b1c1af05d6393c0a1874a8db30364353405586a201520d7c2eb1f661a9c36c87550ec63c340d746d985d6153431bc42720e10c1e1ca8db885d70bac3d785d90f450bae36c87af0bbe0a5c2ec87a107ca170c1f183b31fc605bc06c80d31e1a0bac18383110f56305c31b8c668f5f1e847f187628f5732b436e8cd88db30a2c3d085c31e1a1b642ec869701fe1d2a36cc7630eaa06be0af876c813301547a68099070505362c381ae825704ac0a6456f84f615ba02bc5cb00ad0aae2d282aa8547142c78741a7834e0a8a07ec0fd0d91143609f89f8899b04ac36c4183899a060a04ec50d013914b60e48f5c800700cc00141f38a5a07ca3d4c59f10910bae1758023029d1e8621383e30a9a3d343d087a79e1a1d2a382c7051afd1e960aa815315f903fe07f86c8829f03fc0a74307860e40a23d1c3e513450ef61de8db88f430bbc3cdc0e107151e667d99071095d119e4a7846720bd1e366b08cc504aa357202ac0d720d5010e02a80428c6f18dc31390608ef3342c61e80c1000d16b66c987791ac503ae6568d791ad633646c28cf71a6a03ac12585ac8ecf161c3c247158f1a245420989368c831c5467d81a71a0912d625a8641149e09ec5144641896a26d2255c4ab0ecd05a632081688d9f12545b141838306002a2abc6cf0aad1e5e8298d25182e054c67b476793c629aa37bc2f30ded030e06180cf18a5049e3b381268f27249c4928a9912410ff61fe87548f232f940ae8c708ddf069c0d08d2a8db71b6c377478d882e1054484478b8256049463847458e8a054c0a88bd88f0f33dc6568157182d1d9e66a8d5304ae35d206dc42101b60faa1fec76f02ba1db206dc4210ece036a0d7c583079a178a06dc1af01b6153417983ed0b7e17641e680ff07fa3a4c2ea474ba086413217fc15d1805001e6858c3d0f0e32fc0038d02835f036c1fd874b05fa37140d785bf01b60bfc364878d0b4e03fa3a5cdc5035e3cd406d433183c20a5a0d7c0db07f606bc82a83310a361e2a0d7c0db07f63c2c0d782890eaa1dbc0b08762835f16fc2648dd3085606bc06d8df5032e183c27c87910bba1d2a3c8c3fd01fe3a4c2c7478d811a12bc3c5d02720451e26608815d19511d2e1f8874a8f0f343c65f82571a051c5e72387168ef315446c746978ef21a5c656815518f1036e21080da8983028c260878481b7036c3b3c54d1b8a10ac83540db9e16036c7e3814902220a3c05a40db8ece078478582970c1a13243b4876701b60bf43c2c51f03b614123c1c2870c1d1d9e78583979e1a18b2175cdb9066241541cb82eb1ca902d63aa857d016a05443b3477d8d4609a22afc5830b1a162c2af419d96aa06745c9477b978e2d9c0aa8b4e8db7032c36d47798d2e05440af8cf68d2f1a5c66f462d8c5a1de4745408b808e3d5c04584c08ef318b40a8815d17d91dd666d8cc50aa23352382c5511b0d1bae38286ea85670acc0d881ec824f359c6a98d7519aa049c63147739a5632446a68d471986092c01641278182049c003476584b6095c6b8438d999a330c1298cc881b7108420d8f0d085615346e2838d0dbe0fc406d46df88923c2a06dc6df0ec900ee06d803a8edf300c60c855118211db664b8caf0aa232a23b5c0a703d6023a3b1cda11ad615446d446df8ec61b7c63e438d85de0e323b4c54d08be11748398acc8ec71d8c3b244efa08613ba3b3cc970aa232ba3b2ccf1194e054468f476382be055463a475b9a4232a40a88cf28e331d5c68544ef89de349205ac57d0eaa05446544073816a01cc38c8d5e8eaf325c0a88cea8eab376c685474d824e0d9a17fd00b0e49008e198802305fe3fa23a5c7230e95026617f80988e97238c47688dd11c20bd446f47358de2103c39a43f387e61d2a392c4f309fe0cba19bc4f309fe0cda38cc1fb1a7513062c6858b09811b7e0ac8cdc87e31c64392835f12390d9e12b800684ef010436f41e380f201d41f841af9d62078c13b4043808606bc69681a91ab50d861b08367123913be2778c7702a62f723a5c14904e11d165f3815d18e50fce03f83f2867f1cd4378850b067e17e23a0ce9115de427c575815115d902d605a80728e13212c1ac41e3a05a0b04014819083ab07540f18504895f3fac05344ab895e12ac533418f8e12063a172c2e5058d079e0eb81e68e77147c19a40e581ca3ed20f4c45508ae2b620ecc1e903b1140e27a85028e6f142c7b7834a8e6b2b045718ad6805f00c401a802f17b51b7e02286de8e5b0b3c16a8cce8e5306ac0d28c84831f063c635812718f51c9638c890c8e3b066c0cb85c8808706bc02144b3806200cc0178bd689631c744ac84ab12a912b625884b3095a2b52391c7231ade332c12b8d488e471c8c663825319811c8e12a825b1a811c762578dae89830404260471b88c23a1201fc041007d1c1606587048e2f151c0e746eb8dd61c12384c12b0e111c560d281ab19f91bae06786ea835f06b40d281ab00aa34ca021c04300ab01542e44043834e06bc697403f808600fc614414d8d120532378c6f1129d063e096812b024632e20b8c171031d))))) (q (q (q (ReplayFast.packedGroup 6 0xdc401183e50bbe029403286a7052e09e439f8f270df2199c39941a9818e145c743802307ca1d6405285691dc60df41f1875902fe1a9c14b82791176057648188d50dca19e47408962804725c454a80c71e1a0f941f185191d0e008c20d8185098e07a40ae8a3f108a275452f85990a263bec18581d10df229f4761899e82bb0f440d4815c830b14642b490630ac638c429d82fb0c4201dc27781ed204e0ab43608185037700841dc41a98a323a1c25184c70bbe06ec0e881bd0352272471789e48353041c0d48c9483a3146429e82251c4906f64c88e2f135906a60d4827903f217f461141bb898e13442518599110238bc406415d9462270477d81070dfe1a6c01e82a1054a11ba011c3e307ca031c54a89710a3224140ae85691ce60df4718802311ae22f40d481830eb906a60f8850f12b9057606383e50ec2029628c84c70b320df4052901b067213f47d181ec821700147868933082a106c47f859d195a1c1c73440ed800a2aac568840908360f444f781070921031e063800507a203b408581a9139e057451d41a99fc605944a6843b1e4d042e06380ed000a23fc08589cf02bb167c3838a088217001406380ed11fe167408587071375042e00280c701da105447f823f02160a5c130815d142e041c1e5827d0f521974272900282bb08fc79386ff0cc20f2a085c005018e03b447f8279129a167411f82670e163c9c37c8db50aed03b60028968818f00144b5402384f2008c14b4045898e3fc42cc40238bbe05fc739872f0f0209ec3e84005800a008c0ee845d08be1534147829310be197c2568045018e1cd45e3404580a600d422e845f0a9a0ecc5b98b9f16ce197c5dc81a902620abc3788365008a0baa063c4030a9a117c42f86f707a20d6c177867d1f2a117422f83c90215026637d82028047109c002802303c20a4c20d87a680470014144828f01da17f401182f307c6399c37a83bd040e081424d8403018d008e002809901da011c6f986f51e62081c102822907ca008c20183c1077e1284063c3d1018e1e4a076c429000a0a4c07681e107f63ee43a540ed800a0f0c14983bf051e026410b83b3060e3c34201875b06c207840c78277018a0574746892712521cc448c874501da16742928db30c35057675687890d4a057435a41af8a1638141b640ff8a16380c1b640998a9a0014177842707890186292852312c9017e2b78281115101561778501071602647414005835e00142c38055159a0bbc786854d0cfa2b7c22e845f0b06100c1e88bc916020f1c19f806116cd01560d783fb035e106c78681af000a402c2a6879d08be116484482f3079a020435383c30b161634201810100aa1b0c02f870901fd0156179879d0b0e19f402a855e829f092c69840938ca207d40fc8c48800b06bc1fd8004805b35746628c97005a3582002c1af000a024c0a38f0d02ca0bcc201854d07a2053c71886a71d961b6480e828b08360d4c17e842708523a9423a8fab02e206dc2a7852d071215c421d85f8836f3274603815719dd05c63298c96829f06bc0498005028e393c2ec841b0bbe0eec17e88470d4e053c2a99022829f147c752409381260fec0d740ff809e1bac0c783b3033606ec0db8141024e1de41b0861b077e03b2049c1af0836024c07f81af0a9a00141798e4f00f6136c191867d1f2a04f404586eb029204841df87850eb6123c0b84117929e2ae452a40ff800a0bcc0498f950c5903b63c5862b0c6a1c4c08b86dd01da31e2068c299059a0af2049c093083606ba049c1af07f61534049800505e606bc33e8396812700142ec83e50b860bcc07f8093000a17641f289a301fe001417983e5072e03443758f0d0bbe063c1df875b029e05c600381250ead053e05285ba824b05c433140ff800a17643d180050b86176409280ff035e049419180051e1a177c0c78403037605040db84c50336022c3758127077e053c331417182a232d46768c3506ce339a0a7c127009e1bac003854d084e10a43c283610a96054430d81ef196a33b46738ce30c8e05c2049c14f011a024a092c1af1e1a03961fd862c8127053c04980e482170cfc69340058a9a042c0028636821706bc08586d91e1a0fec05a412382ae15f2085c1af0ede00147d986a70f55031e1e88fb306d21bec05b80b306c610e40e886b10a0a1b2c283851b09623c3a002c3e5000a38c400280c70db21dba004c6dd001218ea063c1af1e1a1db40ab83fb0af9018614885e2800b0f0c0024045808a1874030867f0d160a6415482bc80df32940ae8c0e800b06bc78683e30a9a0ecc0028755197e19f420d8325037a01045f98c811a4e342c68a81230dba06b40638e6a800b01bc0d7854d08360f8c33e8f0d02160014017c2ff192d00161f18f0d0766153433e800518320574657400581960494020854d0cfa0c940178309035a1dd45ef8ca305b2187430d86270c6a045c00280a08eeb049402086dd02ba18ec7ed8c0a82173c343c8406f9e1a1db43ba812500820ecc36e863b02161ebc6b38d6d019a0b7403783fd83ca34c2085c775076606bc786876d0dba18ec018812501960ff43ba80410216368c20d832d1b263f640d281e51a6d042e0d68551021638ac6ca82d90b5a0cb47e247af835e1dbc3d5c3fb0eaa054c2be475f81da2cd21c4c8ed124e25444b8890306c609f41c447478ebe) (ReplayFast.packedGroup 6 0x146e0498d611a7e07ec62944f787f61d2a00dc537029e006a159ce2505650aee15d8190829f13dc73f40899ad20224632402d805a053c64b42b38566159a0bbc51902ed0ace2b48537210d006e2b4851900363f3c0f6417782ee0acc15dc2bb033112d666c8d571af235ac1e48c66892732d40a98be485a30b4416b8d8c800f1bac0c78719000e1d6a0bbc17720b112462499094836b06d40dc40ab81ba02aa146c0cb0519087e12a85cd1f8105a62b8843d0d5a124425a84d50b2605a20eccce902a63002019cc5703b1000601880330002320c643821f18350b560cf81ab1a850b3e16a82cf1b1513361108dad0cae0b3c16a872d0c721b7464f412f899a04ba248c6af0d5a184c26a85f702d325fc24881691c32261a1bec1db03d61412096c1c9025a07b2097c12f06fa04a4635451585b60b54689412d9dd6377c106412b82561a24686812d026231fa288c2d105ae3622283c35d1e8a09c2036c43700d9140664d8ced02ae30120a4c14907d90dae2dc836a89c73804271869e89f736946558c1307f6055c67a43999e9e043c1cc8db889cb354c7fd8d5089a3128c15144cf881e11d208dc5ab0b26046a0a7c14f1ab913161c78390895b16f40b944a186f2145c19a443988ae10e2198c3311b09126e6038d8502c63272248ce5902d104ee2c985ce81f704ec07d43b785720eda23ac9db0c2a3bd221cc23f087111be04084c3057511ae2d385e088b31c2c3098f5e887f167420a85fa88773ae45234439820e1a62103c38f040d07ce15c81f28863167c342415d9bfe14640f0878502ba0612198cd1102aa057c0b08cef193a301c445833087cb16f41208e62824b14f41139018800f049400343e38bd6342a1efc57d0eaa054c3b743c981821d321e3c4f509f615821e2c3b108010f061778686877b1c146b043b98f0a1daa091c76d02461dba1d8c4f509f60e5e17e9024871302f478f42ff9a460bfc67a437d899a04bc63f436d834206ac69f436786da3bbc499436180a60a84361435d80fa01d41c541a9835222e21a9c66919bd0cfe5f9843718210c8e34881c90c7d0226044821e864307d40cf865a862b176c2eb858e85ff054c60942eb84aa0452042c089010a2f4216ccfdf14ca104c54942bd834a34aa05fc0bf1a1230ec6868cbd0e9a340215ac3b500110aa6122896a85030bf4181838284d71524348426781ba3cd2122c8e904fa23fa05fc245019602fc62642459a12030461d42258b3a166c2cf89cc82ff05fc4b64211978e2f042198b66840f17c41ef420591ea23ec15288f083a30744820420380fa3c8a0e8d0351a4610c46904045899e01120dec96f120a23bc0068938835322bc453800d1151061627a84fb0acd05fe6df890282d326dc72e8a5082bb076c31083210a09042e47488b711fe23444b4827b076104065ac80cb02d103b607681f503f230ba076cc3103ee3392075c6d5191e07dc60f40c780a60c541878af8817713e42798a270ac1025606b809480af14e480c405580a60b641668bae8037145c02b400f80aa170c00d85830176178c26880e309f2140427983e5085208d42b3800f042238c414282968177177c72940558852006c1f1887509fe13cc0158055084e1d8c197810b01d901561f1801b10ea13e427f858b0b1a001420d8f0d0786109c1fd810100aa1b0c3a784c0803702ec00d83e507c6031c39f84c2818f02ec002894c817710a405d8235003502ee00d83e507c6001407580c7017503ae3a78228818f00141f183e5003625a40758f270df213546da88ff018e15da075c8990a7d031e47f827f116d02ee41a853e814b103c76c40638a2e159202bc3390acd006e214801a80473f8c075401b8036008c0638f0d00ae24b405d83e30b86018c20d83e5014a106c25185df02ba103c6568d79030a06a44ba817f133106a613f81fd0762144c4e14185937a28e40bfc24b08d502ee1f185c300c61464743841b07ca297451e8841153a19c405285990a220574185899d14f609fc0e2860280af006c063841b1e1a015c052c3e507c60612031c5a70d823adc38d902880af031c28c8e870036106c0118f0d07ca0f8c00284a3098e0ad40ae806300ae3f7c05280bb061605fc4c68e2f134905fe2ce827f063e05fc5318b65150505fe2878e2f03e2271205dc4c709a2128c2cc88611c5e1fea052ca2d1c5e290a02bc59d0bbe146474385cb07a23c9c2048d6b1b2232b46bc87010e06015c09681ab1c7e185c052870704d619b432c822116b2033c21f40a589461cbc47e8599158a1b4c05d851480c7131c15a841b1e1a018c052415d8a323a1c29e81c90dc607442cc40a594ca27747a48aca80c7106c2638409056a3c34052898f12ee018c4d540a58946131c052827f02b902965178a4b084e0d7451a401b818e008c00d83e50b860f8c1e881a9014a15a4771835b06fa24b42078203037a178c0bf85f50f2a0ec43b841bd8b2206f2101c3d1137a167c0dec40f1c4617da052c5171d0e0dc426380a5102220b441885310a1e166c78a41a98a2e3a1c4e98a3d10822a9411f80a50b663b8c795899c803706a406380230b860f941f181bd0ad21134771837d0a42080c2ee826d02fe3edc00d82450d89080e2e185e30b4e1a9c14b8279040623e44598415119607c428789488407181c79341e9848238a20dec1a9018e)) (q (ReplayFast.packedGroup 6 0x1e3406785d71b5a00c4075401b87fe0004011801b01e20a5c306802d83ca15dc1be402383760fec1ff9027000210ac214854d0a720a5c62e82830172015c28c8e7900360aec17880f10d920df4019803f0582063c00c8053033a01748348a0107d6066c6d682cd05ae2eaa00dcf4f09ed000e26d84dd00061234347400386261504216400180c6032c000800300360a2c70f8ecb02ca049c03980d903ca076c0f584630aee0ec41be802308060fdc20d832d06d2025c016903d09b60e4c162848d0a9610b2016c5a909ba010c016876d0b5a05e408c83a5084e24dc49c893508ea246204bc967126625ac53f896880470a2c011407380c6032c00080030516006c0938e1f1d963eac2808171036e15b406781ab00e60c2417e851f1fc60ccc27d82db026a048c26d84dd1e760e4c23284b303da13f404b804f0cb6187c31181f90c5219145e980ad188101ce0018063083601ca091c12312ce173460c8cf902ae32ba039cfe30f0d006e70f8ecb1fda0a04153879b1c6201cc2138067028e3f8c26081808007032c00d89f90242036435383fb07fe000470f8063051607942bb8f5706fa01cc7f18da11b0a32b46338da51ad634d46bc82db018607e4125800280e70d3c3cd401b8196018c000801b00e5049e7d986a680e70a2c1ff83fb0e76409c70f8073055a3f8c1889067121101ce24d8e1f079e3d1a00dc3fb0196387c76582a71fe606ec765828b02ed0006039801b0196018c00040899bfe145c2944001843203640b7812108c6022c353854d1c3e0a2c0c280bb077213c415981e500021df467a80891b05000601f877d024e17d401680c3000206e210cce1f068e082e0ed87cb03af38cc1828fee83730b6c73b4181823213ea0b4cc3317a2055c610401b80e6032c7658063051615b40c0840307f20c8c00d816506b605a40db41818302075c182842d1fde0c1c0c282031c61060628c850303da13f40a7852900ce38c2039c0cb00e60364231808d03760fec765828b061641b40bbc1b9028101ce1ff902701963b2c2b6901502ee0fec28c83ff066a157470f8ecb051640640a785690a7614dc0f68fcf05ce13640c08fd11fc601cc1888da11b36360419e898a82ef032c1ff83fb1c3e3b2c153856d202a15740bb81419fc612d2065c0cb02820fec031874a8197018c065814104160fec181842703ca15dc1be834f07d609aa105c20b0a760c0c1be420b87f6014c15086cd1e6a099c7dd8079153e0d620a0c0630c5a05040658063052e07940ed81eb0aee18441424141819614ec0a0836f06e637fc2c582dc8283032c29d90188197018c0a083fb0e9605041fd83ff085a0e540318f310432063c10583bf07063d34174851f05960bbc6f482f103ca0d2413b854b0626010c23d8f1b03de15942a880cb0cb50efe105814107f610b423385bb03a1082e0a082971e620fc413382850a7a41940718e168283018c3168425085a0e540a0828107060ca4200414180c60a5c79886eb085a0ecc0f286970e321d6c13a840308360cb40a084b1078600141df818f041512c634b8403083605043ad804f0256119c142857103de145432d442580c61094316401b8836006c80d4425885a0e5416e829707e31464712828485a3061406e83b0859f1d6c16882ce879f001415443238a3214f4191852c878b06a40de8073081e05fa16ec0dd0f9638cc1e242758c8206ac39481a502a23382105c2770999076616e82db0dd103ce45388d9117e13ac47740639e9e018a05fc7a11299018e5518062811f04640ec80be80c7023c031841b0f2d028e61a815317a5023e04780630fbe2a8c0888f0d052e01f403d8075024215b41428de31dd20824105838b0a7d023e1b8842d0a461f7c551810f02223c3414b802701e601f41e78ab30b52211a031c1db03d6018c04780a3058a3c3413a43998042009477880a6858b117c1818efe84eb14341c1841b04d707441b440a381e214343ef8063011e3eec0f581db052e0a140f7859901460c0c308826b0962197a051c383085a0fc41d98cf31a423354631875f1b761092047c50d052e1f7c1cc810f02223c34194802500f604840518467032a20ec7ab853e80c714340f581db03ca0a5c03182851dc614f4712827515c2023c84b83050c41018e051811100f6018a078c0f10d91028e1c9828480c71f7c17e80a30732043c0888f0d1f260fdc013807d079e109c03182c51bee3d5c76043cf858610b41e782850b0e419230dc00501b5185660c8d2702a633e21d4c8b712be0ea447f46078246098c2804603992633a40ab8c0086c30d84171811916be2d240a98afa8beb024c016410b807e00b409387730216030c19083bc8bd703644fd453f8a7e0da2185c30b06e2029a2eccb1b16aa05445a0439783d60e5c1be45d78eee39da2e7c8f1049a236a2ddc0050b3112c6258859992ce23a44b5824d11fd098e13188d082f305e46cf40099a32320461e8cbf1d5a002468d458f84b6351a2c6cd0f19da054c60242e78ad2159c1738537058515de32f908f13bd15462a88e8f12cd15463198a591a4d0d4e0f0862c867f0cfc0a9835282f315446d3412d82f204b22b8c43720fe33d22b7c197033201ec33d4565992e153e685815f1ad5152e1e783130a961d9a29fc6250ef2049c21b8c651ad2335c1e48d548a4716142c4858b206d) (q (ReplayFast.packedGroup 6 0xf0427c803b09e60a4c2b3803b00e200cc2c3845d08be160c765829120e6178a01dc0710076050c04582ef0066023600783ec807701c4019808b05de003c01d8149004207947fe808f033a014c22f846114e6023416683ed027a2a2c02e812100a600d40a6854d01c6027c6d6408d96b62c7c0af8bac807700ec01987cb011702c40388033001e40e42c38583015a178c038803300a60a8427f808b011a0fec6e284ae8117022c38480b881173dc404540b98b0e13e43c1842c815b01c4019800f00e202b40a182f300660fb2058cf0d00e102b60388033001e01c401984f908ba13cc22f84c920e6159c047858709f2106c17c842d0512183a04fc0b1013d01c65bd879f0b0e160c2f28071015a01e403280e101be1bf2056c0330b0e160c4fd85e480e302b403880211c661afc1718267096e014c150845d0b0e160c2f0845f0bca3a7c366856b006610b2056c071004238cc02982a1011a13fc257858709f2160c2f08237211101c601980710f9600ea038c3fb1076160c2c385e50bc200cc20d80ad08520a1c03840ad8e82161c27c878308be11847e58033085a0d6417c808b079a0472051c13502662d5a04fcb6b171102165468b5e80770fec3a040338b0602b42c384410bca1e7c2c180ad0b0e11042f2828f0b0602b42c384410bca11742f0845f09f2110c27985671d3e125c54282cb014600ec2ec8085154e315c1438ad31f32027c0588b6700a600d47cd80330cb502c60d2819f16d102b601d80a30ef500ee042845f07f61b2400c805305420234051858709f213fc2c180ad07d20f9c223803b095e406403b90890ed2178c1308aa711d22b4c1d440ad8b0e13e422e845f0b06178422985e505e20b8413381891d3d021605180ad010a11043a085830b0e1e7c2f24085810a2bbc5b0815b167d02b605183fb0042161c2c18fb911161792051c4490b06161c14885e48143253c55c89e8812f1214428408f83c20082044c06b00d237da042c7a516960584576407180e22e8a03fcd7f086e360a03dc38d04aa163a039c2db0a21008e011877880af0db4134403f96022d9c0a98b4e806f00dc12a825317c232c40a98cb6806f00dc12b8bf919fe054c672403799762f8c0a98cb2805b00b42d885b712dd00b647585ab11dd008e24980a30792339c0a98bfe80431a04505401b8042005c00f81cd060100266a687651999000e75380088003008c000801b03c20a4c78680030852046417f40038002006c144829303c2008c11182351e1a074c119822f051e1f7c3cb858d05fe0fe41fb8111021e0da403e8025003e039c0588119084e0e2c0c881a9067e32fc0018011043e3442011cf4f0037006c1498000803700040f084f70c590006000801b0bd61e7c000802d003610ac798838700ae37ec0118261050e391c01b85071d3a02d41d488e8806f14e473e8587072d00b600080571bf6008c00d828703b600b434b804307f20fdc01f82a9016a070479c8df7006e3d5c001402d803607ac0008287004600b41fc820b20320acc7128ff90352024c38c405780fa01fc13840439a2232740a88cee807f0fdc16e403381da0544075402d9c66076c16881d68047006c04681bb07f60ffc0008023085210ac798802d1bf60fcc28384af03a20e1c75a90090ab20a1c2b28093116500b629c8dfb1e6a113402b909d06f9008e1fd8001005a0a1c19880710552008c0e8800507e5008e0dd83fb0a0e3fcc14f81b5004500b600d808d03760fec000828706163cc40da8de51e62008e1e284668037000476480010f3e18b400082910002222c27b4001805a010c06c816f0242118c000842b1e62143470f80330f3610a47a38ecb00360e1c01f8e4703ca136c163871d032e008c3b6857d00620564169810a80870004215802d0066006c1458e1f1c8e3b2c26d879b1546181a01fc28b005900ce0168e1f003600042158539006603640b78067007e018c02b403f9c660ec40444033800214e40168e1f1d96006c215803307f200fc7238e7d150e015c2c08e311f52080c2b1832509b2079c211403f8002006c01684291c3e00cc29c842b0506182c01f814f0176378420d403f9e020fe47818e1f1e8e3b2c7188067027e3ea4101855f0a0a072c184854d03520464301816905aa03041108f6d007d00ce215828b1cfa015c2c48e311b72080a016c297000210ac019804300e601ec1fc84290c1a0a0c0168f0d093e0df422f845d107615bc26982c90efe252a016c0010c1a00cc021807307f200b203dc329070501ce02183f90066006c000842b052e182c039862d1e1a1f7c20d83610a3e0ccc81b85a906d211c431283df04c501ce1ae81110c59010e00d8e33006600042158429052e183414187971e62010c03982fd076201dc03a8215023a074434b8399032202fa039ce3306f9010e140837c8067000429c8ab70002015c14b860b050614e400d842b08520bc401983f90086018e194862080670bc4719803301ba0572021c54d0ab60fac316804300f60442021c2f11bee14140e58e350c5a1f7c36d81e70836023c184877d044219543138119035200fe01f808501422f440fb8bfa807f30cc8308be8806713bc01982fd030a080c08840339c6610042c2903680370004214842b00363f945108ecb03760fec14587171c8e06640a040238b9209dc474872303b2) (ReplayFast.packedGroup 6 0xec1768f631e4a0ab40c1829b004e00a42a98195023e0c5431683531f76001a01bc245006d015648b8971128e24e446b8513098900b6016896a80670b6c1c24025821e0444013807d0559000e210841d002e00940018403083e0fe480d90150a6e00cc01fc5ef006a015401f8901117213ac4694033806625ba015c02b12dd00fe23a8919115a17cc47940339272251c4b8891711ae041c21d8e12805724e41ea8946804b107400b80030d82100c015841f07f2405428c8f7d046a15a42518971122a00cc012402b802e000c20183f9202a00fc48b88ab118623c4484890b04fe00aa01fc5130d8208942fd86ff0df21a6c26a803f004b14647be901b0a4219ac01286ec807f235c49c895d128e041c15283ae80471bd400b80d50131000e011805f000600fc038c42112d500fe0818403083a107c4b38969126624444a0807109cd000e02f8023000600fa039c8f5049a237a038c6f909aa1bfc34d8a4717d62462029c94317d6249201fc3fb0842107420f8053122e25bc4a38929007e24e2029c52508060444087879f00ea007c05383df05fe163430a82170b9a25b402980fe80bf008c001805d8f3e17a201fc3d506be367a011c023007e10844b38403083e25ac4b48475124500fe001803e80ab25b44a288d5126e240c21c8962808706b432d403f87f600ea011c0030842008a01dc3530169008e1fd85e9050e0a3c02180b50551000e001841d0842128c201803f007600d40288e268007000c217841d07f6107c3ef8111021e1e7c03e80750242009c00f82c10166029c0114037928223a44b48933137e23fa012c05f01e5008e13b80c5004a172c2c682ff00e6008c144822303ba06cc2bd80370dde37c2011c0170b1a031413b83e300aa11cc127802280ab15ec2c682ff07c61a8c03986a9070a3a9a029c91306be2492028c70d0e161a6c309836711aa25144b683dd126d00fe4b7891712e2251c14a89388077259c4a0896912660a5448840358b5616d44a1402d922e0d7c4944003800610842cc81bd005a14940bf81c70b8d000e00180e4805708fc6e540038006005c27884f506f9000e2178421083a0fe401083f707f6078400181e51f7604ac14b871904ea00d414281ef04120a343bc4003802e3eec14385db062a00ac0f285e70902029c80e848d091e09dc78d812f0dd6000c1678719008604dc19082bc806b047472d811e80671c3c38586bb1c7e184c0198499127a2554373891e806724bc75f89368057005c2ed80f88043005c1be401983de027200bc0c11fc6006400b802b00a60a84392845106f202b200cc0c1002e014c27c84f30042114400c85610162027a010c017089602e200cc03308be1174269801708a20bcc05d4017805600cc22f80170032012c026808900422d845588865081e2232010c01914320064033806b002e00ac01983f5012e022c0428433104d00665b380190042005c01a803300560fac02982a10e4a128c19b84f909fe0cac21381e1156e1e6201ac017003200ac0198ed5006a1252010c017018200ec019845d08be028420680208077030400c801700660fac7d98ed5006a2d8c01d8bb7084e0bea01dc03300a60c3c21a8116806b00cc8494021881202fa00cc02b002e00cc22f845d003208440504019803200ac36740198056005c01980530542117422f846109a60064184872506ee1b34170909d075a0b0c108803b011e253c55c8a9114ee2ec414c809105720abc0288b5e803300ac00b821105b2030200bc021018e111c0198089009a0124217805308ba260404b803506f2037c03889e7002e1044152887c802f006400b803308ba165c41e84a7105900d604b802b00660224026804b0092014c150858709f2033c0658337020a00d401f886d07423c5c236403580aa01740298035177a2cec0518bae812f26040198089009a012c024802b08be2f0c5c18bad0d2a025a063c0210056014c1508725018203740708f8b018d0386019845d08be201c40184a70ffd037e0268049006602244c0807113ce012c22f8807100602fc1ea8f1681bb011c02683590056014c1508725006602245db8b0d061e2a043f9409f8066037432f40218042111c04f40dd8066117c22e84ab14d2083c5364021813e00ac02982a10e4a00cc719841d03c63ee401040bf8066117422f8a56815b014c06080ad006602fa060c02b178d027e015809f01823d3c71940c18056114c1bc8381005638cc010cf350041027e060809f005603744458e3281bb00ac019845d08be134c5e38ded01b9027e01584ff08ba13cc230809f06e903763028a7508262ab2067c049009a00cc044898100e2279c22e80cb10da0eac43b40cb930200cc044804d0092117422f885510e2221410789e6805700ac0198000811f023c5ba81ab16ed00ae221844100550306019805305422e7405fc65f007f00cc22e845f14b200fa015c02b01730a4414980b8807f00cc22e845f14e100ae1fd802b007d02e601984f908ba13cc22f856709a62b6a015c03309f21174279845f03c2159c21084d300562b34019896708ba117c4af8969126611f44ab40b1861e2ee2056c3a11781028e1d082008117022c029409f88ee38ca007c3e1001d023e0d0819f1711022e1d083a7164501c6029845d0ff22094152884c8077028c5158b5e806701c401d8033001e)))) (q (q (ReplayFast.packedGroup 6 0x19403b8068802b14dc1bf801480d7018c2b48453047608e4020403d882a041c01e40258842004a002c005004901a6002809c80cf001404c4065800a11ba031c00509110176002853480af001423c404d800a15fa025c0051f59011e00282288083001429740398102001602380130eb2012c7bf874900ba001439e80390e9e0104026821c809700140238013081e1cf401c874f00ce0194034806b04b21d72023c06700ca01a4035804708421d72023c0050e7a00e43a787390eb228540318086800b107401c874f000200141a1404180da1084036841d00ea1c84020804b008e024c02b40758082012c023820d042e01b4210841d00af019c034806500d61d7439e85b500ea1d64285835b00ad01b6036807580721d3a036c03900ca01ac1c5842b00820d6c033804b008e01a43ac875d0e5e018c285852503fa03fc2bc872080831c9c39780390e9e09e4033806500d201ac3ac80630b3e142c0f8872105061d74383872a807300e4033806500d201ac3ae87590e560104031c4150e7101063ac80410e42386438586131db21c9a01cc03900bf10840004039884214e43ac8e9704f200e4144872100261cac3978fbd038a09044d8874280bb10ac39940578a4a155a02accc31aa20ed46aa404f942a027a022c509158d01060e482270a7a1b8a01cc5391efe011c034822d0506073a018c52713d500be71e85f6804f1694827401f8a4e0bdc1af8344802f01fc688401386d2238c00989510a16005c6e988b311f20924465401792a2238c00989530a4a16dc300870b0c260d2c4654013929a005c4a985390a3208d42b188e311f2004c1208e7d1b9e09e4459801f0cee3b9200fc4a31c7e07fc4a584bf06d1004e00b8953129a17144a585390a3208d42b184a311c623e405180131165005e4a683691196146447c82351d0e252c05185b309d622ca001c0171a1600bc662801f1ad204a40018031192e04fc286834d1c62300c0698d6718a60b6c148828b1aba35843c6900d021a33ac01380e70712045410f833b0d7a18ec6b68ff500ae08c2018c0171a1600bc66280e905220a2c6ae8d610f1a0bac31e866f034e34c40f280171a16000c148828b005e1e3466280e91aba3584175863d0cde069c6988e1f180600c46b380410072314a020c0171a1600bc66280e91aba3584175863b0c5e020c05e80a907b634fc0f781b08063005c6858291005e0a2c3c68d5d198a03a46b082eb0c7a19bc0d38d310c7618bc00f8d69043e35b4018812900820b6c0648e2b00ae05d40228c5302ae33ac7f2855d0a920c0c02f404581063ebc1ed8d6503de124200fc0171a16000c0a3801f1ad605bc06c8f0d07f605c200fc0171a16051c001816f01b2300c0ad8163008a33aa00bc01f002e35a40a58f0d0ead007e0278cea802f059403e801707f60f8a00bc07d07a2000c0278ceb0eae1f7c6628001002e359c03683b3076a35941e8805d07f2007c04480750221007e24683551e95005e7c98017003e0bc474a85e8809f0fec03e4049811a0fd2022cfb9192d00e61a88054805f000c231802f007203640b8402f81de3d52001c02f198a018c0018d6b02b233ac022802f00723312022c54f0007013c0178cc500920f442228002807303dc763402f807202c401784431acd00be022802f007202c450c8002808b00e422080b0805f00e4685802f007202c4022804f888235a2022cc970072342c06680b107a20b6c016800318a601340274039888a00e45518c96807300e467581591ad500e601c900d192d00e62228d6b0896359c0228113007101160168c03201a325c0b184451ad500e60b18c03008a00e2058cd0b00fb35ac0b2856502aa058467580f11805018e3ef8c96802f3e4c33e80630a32005a022c0450896359a022c07d027233140a38d69027e325c0a2812118a6030c16d8045009f359435e82b4808b35a464b804507461eb46b5832d1e65011616d80c31aba33141fe80e91e7e092c0844039a01a325c01880d90186013c0b784491ad20b6c1488d5d03ca0a2c69886a30f1a092c18e402582da05ac040401d8832145c1bc802514b600e422980d9003a05ac02240258072007426383790a2e0bf452d8419053a100407e80248073007426384190485007601c848917420de41e384190942145c197806b003a077c7fb82b080732e841bc83c70832128428b832f08a602c400e902303be00e2058cba106f2106422983e907ce130a054c25b01523ec2056c42901b502ae2f285e90b2215ca053c3d10275028e29e85191cf2049401a80510606137a050d001073a138204fce3712bd02762bf84c30acd021e2ce80868133110400140218042231204bc1c50c9502561c784ac8123240c4b6817d126d006e2dc81f28007110c0014017802e006a047c0170155022e00b80fa8113005c1dc4085802e075202fc01703cd016600b805880ab005c04a4051802e419201fc0171bc500ee00b8ee8806f005c6f04035802e4052016c0171ead009600b85d48007106400140219192233c45f821b1149003647989251232003446e40078a4a06ba001c4210006100c1fd80070042107420f81250542406c29b803f00a9008600183fb000e14d411a8f630ad1001e00383f9083e107420180250eb618b40168021006a01442908600800f10741fb80171f8a0a840128055006e) (q (ReplayFast.packedGroup 6 0x1be46da88ef044624147258086808f011c024c5cb0001011e1118235002602041448e47051e0a4c80b80470c360c346ea807e808f16fc19380970bd207442d381bf09ae0bb40f083390835010647688ef04b2238201bc8bd116201b445d402b80ca10bc2a6823500c6000c0338d25009a01ec6bc4015883a00ac00a8041083e003401b841f001a107400a802b0082139c37c84d5008e10844ed8946808f139c37f84110b2617b42d783d5071e062c7b382470842235a01bc92b0b260c2438a818b084224e2015c0150082107c20e802b128a02844b8800d17d61c3c34982f7006e256c05089710bde11545f5870b0b2a1c3435c86a10b5623b449b838f20b6408412886e0806f02844b885311ed22acc25d835b06820adc7ee849d0b02192479e402b928a02844b8800d17d61c343508036802b010400a80a112e2245428b837905fa107482b841f128a00345f5870d0d4200ac4ad8f69006f24dc1db8962805702844b88beb0e1e38fc76d89630a6e02140c440158082005401b841f001a10741328947005624e41c7823503122e8429b84a30d3a259201bc0150842245a00ac41f0b9e003429885ab06f2145c20e8a5b0c021c3c71f86bb0542106402380490a6216ac300870d0d721a6c00a8037082a113a01bc93f08fa24f200ac3790a2e00546f7816b0946029c01b40498b2624ac497850f1db611a47228930808f003429885ab06f2145c82b841d0c021c2c3098f690d6624ac49881e11b92016a020c54d12da1d4c3a880411226145c1328379083a415c52d841f12de250c7988eb5001a014c387870d0e1638fc35086131d3225647b48961126a016c2ba836b0572068c16f83d718c21aac6ca4041884225bc4b68901082e01aa01dc8d5008209e401d80a112e2003c4a28903090e24da020c0411176235448188ed014225c42db84ea8083012446a826f04da098448188ed048202844b8827d0b6e00ec02583e107ce01044a28937008e0e3c2d28f9d0cca1c2c12e85d3030e02bc006404b809200ec2ef8903014225c4476827d051e003c7718969077a0bbc13783ec8093240c476803b00a222ec0248223052e1a9c0a38e1f1d96012c2fe812c8093240c476803b00a222ec1f483e700920262028c2410142024c4b8403b814225c401d88ed04fa240a01dc8ed11aa02a401d8945014225c42f7823d0146258c0568e14807717a42518fd3014225c405189630a5616cc2e186090bca235449b81130b4e08f412f895b1176193c38786bb0d96126448a841d00760144009800d134225a2056c70d004e24da054c8d5126e0a1c3cf89d6814702844b888d5014617a413088ed126e16dc481827d01520e3c4a282bf001a14c4327870d0cc20f62054c5c1014617842d3895b08aa2354476823d014225c42db85e904c216442f781731ffe1c340c386731cea25a2051c8d5120608fc25e895b0b4612fc4b48509094602844b885ef11da16dc13e86730e1e1c3438886bb080a185c2348937071e0e6c1cf8945083a109c0098ed7001902864768903048217c42108013014225a421480ad128a16f449b83d3177e0dec46a40a180420242037c2b900dd007e1af82f70e021be434686930d96135418b831b003e064c7108e111c6e07e41ed863101a10076207805c801b23cc00e8013124e24642ce840711ba003405089291ba600bc45640a191ba249c48c859d0e0e23ca02fc2830a8e017a00ec92711ba007437c84d50142248c21083ef1251028600e86ff1232167446e85ed11e600341208065083a018c48d8067071e16f47a9401d9232139c48380a11246007400640a18456246204fce370e16184c052407d88aa01f204ec4a908150206040896680bf183c2df805e8133011c14b40978bd21794178878e811f14f428c81c9024a023c03a40938b6e3caa046ce1911b1022647a88df118e24dc25c8938810f22a445e88a7114a12e445d407d871e168403e4083881e17e2037c06f1a3501ce0de80830102105403940838236020600088d312da10844b7834b0df2135420f841d00a501fe00488e880d701744754065803a1c52026c063083a09bc136806b009a3f1c032406b84de0134035405d84fa09042db80a080af16fc235403783a2114c009402180423a5c13c8dd30e2a00dc47688a711b6236446f85ed063e071428984e70df2186421588dc806f14e411a8dd300ae3a5c13c80210e2a00dc2518ab6806f00dc457892f11ea24dc0e2859b03d100de01b895b122a240c45d84990d6e392a01bc59d006e243c45a88fb0a26025a01bc59d1c5e143c455809711e1008674b82790a72015c6e9823506e2145c00e844d1d0e128c21480370386004c02e85f1004222fc47688df11c2239c46e823f044a1a0a010c24104e619dc33a8e3f0d36008403f8357127e07fc458407f926207fc457405d9206017447a407d8be20f9203dc1310201002603d800880d30f9c26585e880bb23042ce85ed0a3208d474388fd00ba14e46e98e7911b222a425180f5071e10a447b405d8a3208d474388fd0b3a241429585b300ba23dc2e1800f0da223ec2878f7880bb24141c7805d11f201a4793405d803a017447882050a260e4203bc5c3001e1792024c1470892012203ac227039241da036c459142901a62da86ff0df21a8426a8dc31c6e0adc2e8406580ce114a00ac0150a6e) (ReplayFast.packedGroup 5 0x5a01acf7b002d00860108016805301d400b4025806a005a011c53d002d006e28c8017926623fc4b4801b002e101c4b5805d11d1006e4748969002e101c2ce805f116e00bc47f4017802e10544b44017802623a447f8017083a250200bc969194201c2008c5b5040d003e03e870c80073a5c2148003001e036c4a0400f9d2e003c21480031281003e2df8aa11c8e00dc23f80030852183c2a284210026003449f88b111c20d8c0c6851b1c6a354a001c0290b7e183c2a2800305720032001c0390b7e2a84723847f008e00a4012800f0852183c2a284f1003600446be8d5103ea07ec001802318c1004601c85bf1542391c23f80470052009400784290c1e15147fd8fa10de63d2c28d86c700220a4c252801713fa09ec519401b86c6006c25184a500ae23940c684e4808f00e40148025001e10a42df860f0a8a2a8474b8e4708fe011c1e98d831aaa06340fd89ff18ca0ae47d08d98808f00e42df8aa11c8e11fc014800f0c1e151474b8049008e0ae453c4049807216fc5508e4708fe009400784290c1e151474b8ffb1f42146c1498a09002e09ec51d40479aa206344744039885200a400785bf1542391c21086df007217741368197006e146c7cc860f0a8a1b7c72382e50c1e151402c806f001900e60048296805310a40148e471d2e036c4af40298052003c21485bf0c1e15145508e47007200dc001847f0a363c0414b85db0092022c0fa80468093176c045847f00a900e62f485bf1c8e0094007860f0a8a2a84137826d08fe00dc001851b009200e406980d7002e07d46aa8d53086e340a024c079016d00de21080088053003c21485bf0c1e15145508e4708423e841648f4b005217a480f80090a35003e21080130852003c06d85bf1542391c01b80490036128c252805713560bd44cc4049935e0bd44cd401b86c6006c27186e6806f16fc55088a9001e183c2a28e47132a00dc4b940479ce235f201bc5b908ae265c2858431071e264a007c5bf15423a5c45b4009846a011c0098049010200ec01b804b0a16013400486d70c26020a004c04712ca018401d850b00260a3c14482170aaa272c25184a5122e17a44ae800f208a3b446ec800911dd013602480810076011c00980370096142c1478217009a1c0437c86cb09aa19340278e37094624fc00785e8809b00ec28580830025012e4af896b1c6e1c2c3098f27126500de024808100760a3c1dd80370a16143c4ab40378096012404085c10076011c009828f042e088c2078083009a07f445b8525006e003c055404d91fe1c0437c86cb09aa00c432683ef142a0034251864280970124040804700760a3c1dd895d1d32))) (q (ReplayFast.packedGroup 4 0x29437f8661001205ec7828938801300e400d88d70026029438086cb0d1a23bc482859f081e00bc45e800909e2008c2a485430a5a142c039800d12ca026c1b182a3008a3704251904b12b9002600d88ef0072241446b859f0026103c01788bd0392029438186170e021a34004823d007e245c2898019042609e41438eb3156a00dc27484ed00e60d9404e831b0946054c73785e88033006c48b88ef0072241446b859f0026103c01788bd0392029438086cb0d261a3437f8009005a00a40f683650a3a257402289650032251c03e893880330064015401b807200742cf8fe3002617dc38186170dfe198438086cb008e17fc01284b909160c6400d850b04b20104213801f001a0e4c76b82a306c600c438f82df087a059c0998042803f00e42858427001a007c46d401b8036011c01a8000804b00e400e859f1fc6004c2fb86f909aa011c241804911e2012c00d80351202133c0068303084e009447b88a90a663822025c0390a261c0436582591ec223dc251801f08b5012601c801d0b3e3f8c2fb86f909aa011c1c9808d1151011e0238039003a027c00940478072007447e84b911cd00760098039117e0074460403b8072167c2ce88c6804f00e42f68965128e009c49c403980760242015c4270019005e0158016802b005400b4037811e) (q (ReplayFast.packedGroup 3 0xaac00383cb000a09841dd8746800f08f411f88d8800b00e420a8001002e14940c185a7085e0f2c782826102f601a40058ec5000a128c15080671a4a001c39b80330079002601c8001002e00ec79086ff0cc2000c2d3893911ae241411f83d904c20eec03b80268007000420e80390002005c28585ed000624e44ae894711de167421f8455071e1be47b988d68007000401c80170bda00ec0448f2100061bfc00488d911f6025447b4009807212e4472801111c1000e45f88c1119a23240078f42800300040098039001200842858003085210ac06d800d01061c0414386cb09a217a2004c01b11ae23bc11e80390026) (ReplayFast.packedGroup 1 0x421080390002000c0398014800700e40048003118e230420a805d117d000e00480390002005c01d8f210e0238fc37f80030112198434d8039082a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20849 : (runProg 6 (evenMask 217) (s20849,get4 s20849 0) p20849).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h64 h78 h79 h86 h91 h94 h96 h106 h109 h111 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u86 Z1528 86) 94) 96)
  have u90 := (R u96 (R u94 (R u86 Z1537 86) 94) 96)
  have u126 := (R u96 (R u94 (R u86 Z1541 86) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s20849 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4494,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1156,(R Z5463 u91 91),Z1156,Z1156⟩,⟨(R (R u109 Z2346 109) u125 125),Z6824,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u68 Z174 68),Z4692,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1571,(R Z5723 u126 126),Z1571,Z1571⟩,⟨Z2611,(R (R Z7081 u64 64) u128 128),Z2611,Z2611⟩,Z3637⟩,⟨⟨Z436,(R (R (R Z4976 u15 15) u79 79) u93 93),Z436,Z436⟩,⟨(R u117 Z1909 117),(R (R Z6026 u64 64) u128 128),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2748 117),Z7418,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3877⟩,⟨⟨(R u86 Z897 86),(R Z5221 u91 91),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z2076,Z6430,Z2076,Z2076⟩,⟨(R u121 Z2930 121),Z7787,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z4252⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4545 u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z5498 u91 91),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R u111 (R u109 Z2430 109) 111),Z6896,(R u111 (R u109 Z2430 109) 111),(R u111 (R u109 Z2430 109) 111)⟩,Z3355⟩,⟨⟨(R Z251 u22 22),Z4726,(R Z251 u22 22),(R Z251 u22 22)⟩,⟨Z1712,(R Z5779 u106 106),Z1712,Z1712⟩,⟨Z2665,Z7148,Z2665,Z2665⟩,Z3719⟩,⟨⟨Z546,(R (R Z5007 u15 15) u79 79),Z546,Z546⟩,⟨Z1954,Z6146,Z1954,Z1954⟩,⟨Z2806,(R (R Z7478 u64 64) u128 128),Z2806,Z2806⟩,(R (R Z4056 u15 15) u79 79)⟩,⟨⟨(R u4 Z978 4),Z5278,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2147,Z6581,Z2147,Z2147⟩,⟨(R u57 Z2954 57),(R (R Z7839 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R Z4298 u90 90)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4584 u106 106) u126 126),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u57 Z1248 57),(R Z5552 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u111 Z2481 111),(R (R Z6958 u64 64) u128 128),(R u111 Z2481 111),(R u111 Z2481 111)⟩,Z3472⟩,⟨⟨(R u4 Z340 4),(R (R (R (R Z4938 u15 15) u79 79) u90 90) u93 93),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1813,Z5806,Z1813,Z1813⟩,⟨Z2698,Z7221,Z2698,Z2698⟩,Z3787⟩,⟨⟨(R u68 Z586 68),(R (R Z5025 u15 15) u79 79),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1998 u47 47),Z6246,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2844 117),Z7582,(R u117 Z2844 117),(R u117 Z2844 117)⟩,(R (R Z4097 u15 15) u79 79)⟩,⟨⟨(R u68 Z1016 68),(R (R Z5339 u90 90) u93 93),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u111 Z2221 111),(R (R Z6686 u64 64) u128 128),(R u111 Z2221 111),(R u111 Z2221 111)⟩,(R u121 Z3027 121),(R Z4346 u91 91)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4650,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1394,Z5675,Z1394,Z1394⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7021 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3566⟩,⟨⟨(R u68 Z378 68),(R (R (R Z4957 u15 15) u79 79) u91 91),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u68 Z1848 68),Z5865,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2722 53),Z7309,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3835⟩,⟨⟨(R u14 Z667 14),(R (R Z5048 u15 15) u79 79),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z2036,Z6334,Z2036,Z2036⟩,⟨(R Z2906 u128 128),(R (R Z7659 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩,(R (R Z4120 u15 15) u79 79)⟩,⟨⟨(R u94 (R u86 Z1116 86) 94),(R Z5404 u90 90),(R u94 (R u86 Z1116 86) 94),(R u94 (R u86 Z1116 86) 94)⟩,⟨Z2274,Z6751,Z2274,Z2274⟩,(R Z3099 u128 128),(R Z4397 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4505 u126 126),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1173,(R (R Z5469 u91 91) u106 106),Z1173,Z1173⟩,⟨(R u14 Z2361 14),Z6859,(R u14 Z2361 14),(R u14 Z2361 14)⟩,(R Z3237 u47 47)⟩,⟨⟨(R u1 Z186 1),Z4700,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R Z5755 u106 106),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨Z2635,Z7087,Z2635,Z2635⟩,Z3647⟩,⟨⟨Z464,(R (R (R Z4992 u15 15) u79 79) u106 106),Z464,Z464⟩,⟨Z1924,Z6077,Z1924,Z1924⟩,⟨(R u53 Z2754 53),Z7429,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3881⟩,⟨⟨Z926,(R Z5234 u93 93),Z926,Z926⟩,⟨Z2080,Z6450,Z2080,Z2080⟩,⟨(R u121 Z2937 121),Z7797,(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R (R Z4258 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4566 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u96 Z1213 96),(R Z5507 u91 91),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u111 (R u109 Z2439 109) 111),Z6904,(R u111 (R u109 Z2439 109) 111),(R u111 (R u109 Z2439 109) 111)⟩,Z3375⟩,⟨⟨Z281,(R (R (R Z4923 u15 15) u79 79) u93 93),Z281,Z281⟩,⟨Z1735,(R Z5783 u106 106),Z1735,Z1735⟩,⟨Z2670,(R (R Z7162 u64 64) u128 128),Z2670,Z2670⟩,Z3729⟩,⟨⟨(R u4 Z555 4),(R (R Z5011 u15 15) u79 79),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1965,(R (R Z6165 u64 64) u128 128),Z1965,Z1965⟩,⟨(R u53 Z2810 53),Z7495,(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R (R (R Z4062 u15 15) u79 79) u91 91)⟩,⟨⟨(R u4 Z986 4),Z5297,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2157,Z6630,Z2157,Z2157⟩,⟨(R (R (R Z2998 u90 90) u106 106) u126 126),(R (R Z7851 u64 64) u128 128),(R (R (R Z2998 u90 90) u106 106) u126 126),(R (R (R Z2998 u90 90) u106 106) u126 126)⟩,(R (R Z4306 u90 90) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4595,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1296,(R Z5571 u93 93),Z1296,Z1296⟩,⟨(R u111 Z2487 111),(R (R Z6970 u64 64) u128 128),(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3501⟩,⟨⟨(R u4 Z347 4),(R (R (R Z4943 u15 15) u79 79) u90 90),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1817,Z5838,Z1817,Z1817⟩,⟨Z2704,(R (R Z7247 u64 64) u128 128),Z2704,Z2704⟩,Z3795⟩,⟨⟨(R u68 Z592 68),(R (R Z5036 u15 15) u79 79),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z2007,Z6274,Z2007,Z2007⟩,⟨(R u117 Z2848 117),Z7599,(R u117 Z2848 117),(R u117 Z2848 117)⟩,(R (R Z4104 u15 15) u79 79)⟩,⟨⟨(R u117 (R u86 Z1053 86) 117),(R Z5362 u90 90),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u111 Z2233 111),(R (R Z6710 u64 64) u128 128),(R u111 Z2233 111),(R u111 Z2233 111)⟩,(R u121 Z3039 121),(R (R Z4362 u91 91) u126 126)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4670,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1415 u32 32),Z5694,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2581,(R (R Z7036 u64 64) u128 128),Z2581,Z2581⟩,Z3577⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4962 u15 15) u79 79) u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u68 Z1857 68),Z5954,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2729 53),Z7338,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3841⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R (R Z5052 u15 15) u79 79) u126 126),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z2052,Z6350,Z2052,Z2052⟩,⟨(R Z2910 u128 128),(R (R Z7681 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩,Z4206⟩,⟨⟨(R u86 Z1121 86),(R Z5409 u90 90),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2287,Z6774,Z2287,Z2287⟩,(R Z3103 u128 128),(R Z4406 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4516 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1178,(R Z5478 u91 91),Z1178,Z1178⟩,⟨Z2365,(R (R Z6873 u64 64) u128 128),Z2365,Z2365⟩,Z3317⟩,⟨⟨(R u65 Z208 65),Z4708,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R Z5769 u106 106),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨Z2648,(R (R Z7106 u64 64) u128 128),Z2648,Z2648⟩,Z3683⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R (R Z4998 u15 15) u79 79),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1937,Z6102,Z1937,Z1937⟩,⟨(R u53 Z2759 53),(R (R Z7460 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3885⟩,⟨⟨(R Z964 u91 91),Z5257,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u57 Z2091 57),Z6474,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2946,(R (R Z7814 u64 64) u128 128),Z2946,Z2946⟩,(R (R Z4273 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4572 u106 106),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z1221 86),(R Z5531 u93 93),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2465,Z6923,Z2465,Z2465⟩,Z3390⟩,⟨⟨(R Z328 u79 79),(R (R Z4928 u15 15) u79 79),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R Z1762 u106 106),(R (R Z5788 u106 106) u126 126),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2678,Z7175,Z2678,Z2678⟩,Z3761⟩,⟨⟨(R u4 Z563 4),(R (R (R Z5016 u15 15) u79 79) u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1972,Z6186,Z1972,Z1972⟩,⟨(R u53 Z2820 53),(R (R Z7511 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R (R Z4077 u15 15) u79 79)⟩,⟨⟨(R u68 Z999 68),Z5306,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2162,(R (R Z6650 u64 64) u128 128),Z2162,Z2162⟩,(R u57 Z3003 57),(R (R Z4314 u91 91) u93 93)⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4604,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1344,(R (R Z5586 u93 93) u126 126),Z1344,Z1344⟩,⟨Z2498,Z6980,Z2498,Z2498⟩,Z3540⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4948 u15 15) u79 79) u90 90),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u4 Z1827 4),(R Z5848 u126 126),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2710,Z7273,Z2710,Z2710⟩,Z3806⟩,⟨⟨(R u14 Z653 14),(R (R (R Z5040 u15 15) u79 79) u126 126),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u111 Z2012 111),Z6294,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨Z2878,(R (R Z7617 u64 64) u128 128),Z2878,Z2878⟩,(R (R Z4109 u15 15) u79 79)⟩,⟨⟨(R u117 Z1065 117),(R (R Z5379 u90 90) u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2242,Z6726,Z2242,Z2242⟩,(R Z3074 u64 64),(R Z4368 u91 91)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4680,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R (R Z1444 u90 90) u91 91),Z5702,(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨Z2600,(R (R Z7052 u64 64) u128 128),Z2600,Z2600⟩,Z3589⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4967 u15 15) u79 79) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u68 Z1863 68),Z5974,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2737 117),Z7384,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3860⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5056 u15 15) u79 79) u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2064,Z6394,Z2064,Z2064⟩,⟨(R u57 Z2917 57),(R (R Z7704 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4216 u106 106)⟩,⟨⟨Z1130,(R (R Z5417 u90 90) u126 126),Z1130,Z1130⟩,⟨(R Z2292 u106 106),Z6787,(R Z2292 u106 106),(R Z2292 u106 106)⟩,(R u57 (R u53 Z3123 53) 57),Z4469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4537,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1189,(R (R Z5492 u91 91) u126 126),Z1189,Z1189⟩,⟨(R u109 Z2376 109),(R (R Z6883 u64 64) u128 128),(R u109 Z2376 109),(R u109 Z2376 109)⟩,Z3341⟩,⟨⟨Z225,Z4720,Z225,Z225⟩,⟨(R u1 Z1663 1),(R Z5775 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2660,Z7123,Z2660,Z2660⟩,Z3707⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R (R Z5002 u15 15) u79 79) u106 106),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1946,Z6118,Z1946,Z1946⟩,⟨(R u117 (R u86 Z2783 86) 117),Z7469,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩,(R Z3934 u106 106)⟩,⟨⟨(R Z969 u91 91),(R Z5271 u106 106),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6498,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z2950 57),(R (R Z7826 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R Z4289 u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4578 u106 106),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u96 Z1226 96),(R (R Z5545 u93 93) u106 106),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R (R Z2475 u47 47) u64 64),Z6940,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,Z3425⟩,⟨⟨(R Z333 u79 79),(R (R Z4934 u15 15) u79 79),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1782,Z5801,Z1782,Z1782⟩,⟨Z2692,Z7191,Z2692,Z2692⟩,Z3778⟩,⟨⟨(R u68 Z577 68),(R (R (R Z5020 u15 15) u79 79) u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1976,Z6218,Z1976,Z1976⟩,⟨(R u117 Z2834 117),Z7567,(R u117 Z2834 117),(R u117 Z2834 117)⟩,(R (R (R Z4084 u15 15) u79 79) u106 106)⟩,⟨⟨(R u68 Z1010 68),(R (R (R Z5317 u90 90) u91 91) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2212 u47 47),(R (R Z6670 u64 64) u128 128),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u57 Z3013 57),(R (R Z4329 u91 91) u106 106)⟩⟩,⟨⟨⟨(R u4 Z150 4),Z4610,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1355,(R Z5667 u106 106),Z1355,Z1355⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7005,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3548⟩,⟨⟨(R u68 Z371 68),(R (R (R (R Z4952 u15 15) u79 79) u91 91) u93 93),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u4 Z1834 4),Z5856,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2716,(R (R Z7289 u64 64) u128 128),Z2716,Z2716⟩,Z3828⟩,⟨⟨(R u14 Z659 14),(R (R Z5044 u15 15) u79 79),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z2026,Z6318,Z2026,Z2026⟩,⟨Z2895,(R (R Z7632 u64 64) u128 128),Z2895,Z2895⟩,(R (R (R Z4116 u15 15) u79 79) u126 126)⟩,⟨⟨(R u86 Z1108 86),(R (R Z5388 u90 90) u126 126),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2248,Z6737,Z2248,Z2248⟩,Z3092,(R (R Z4382 u93 93) u106 106)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4685 u126 126),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1553,(R Z5713 u106 106),Z1553,Z1553⟩,⟨Z2607,(R (R Z7067 u64 64) u128 128),Z2607,Z2607⟩,Z3596⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4972 u15 15) u79 79) u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u117 Z1900 117),Z6006,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2742 117),(R (R Z7397 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3873⟩,⟨⟨(R u65 Z851 65),(R (R Z5212 u91 91) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2070,Z6414,Z2070,Z2070⟩,⟨(R u57 Z2926 57),(R (R Z7729 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z4238⟩,⟨⟨Z1137,(R Z5453 u91 91),Z1137,Z1137⟩,⟨(R u111 (R u109 Z2323 109) 111),Z6809,(R u111 (R u109 Z2323 109) 111),(R u111 (R u109 Z2323 109) 111)⟩,(R (R Z3182 u30 30) u64 64),Z4480⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4496,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1158,(R (R Z5466 u91 91) u106 106),Z1158,Z1158⟩,⟨Z2348,(R (R Z6828 u64 64) u128 128),Z2348,Z2348⟩,(R Z3233 u64 64)⟩,⟨⟨(R u1 Z176 1),Z4694,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 Z1588 96),Z5732,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2613,Z7083,Z2613,Z2613⟩,Z3641⟩,⟨⟨Z440,(R (R (R (R Z4977 u15 15) u79 79) u93 93) u126 126),Z440,Z440⟩,⟨(R u117 (R u109 Z1911 109) 117),Z6030,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u117 Z2751 117),(R (R Z7422 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3878⟩,⟨⟨(R u86 Z903 86),(R Z5228 u93 93),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z2077,Z6434,Z2077,Z2077⟩,⟨(R u121 Z2932 121),(R (R Z7790 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R (R Z4253 u90 90) u91 91)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4546 u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 (R u86 Z1210 86) 96),(R Z5500 u91 91),(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨(R u111 Z2432 111),Z6897,(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3357⟩,⟨⟨(R u86 Z264 86),(R Z4730 u126 126),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨Z1726,(R Z5780 u106 106),Z1726,Z1726⟩,⟨Z2666,(R (R Z7151 u64 64) u128 128),Z2666,Z2666⟩,Z3721⟩,⟨⟨(R u4 Z548 4),(R (R Z5008 u15 15) u79 79),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1959,Z6150,Z1959,Z1959⟩,⟨(R u53 Z2807 53),(R (R Z7482 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R (R (R Z4057 u15 15) u79 79) u90 90)⟩,⟨⟨(R u4 Z980 4),Z5284,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2149,(R (R Z6598 u64 64) u128 128),Z2149,Z2149⟩,⟨(R u57 Z2955 57),(R (R Z7842 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R Z4302 u90 90)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4586 u106 106),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u57 Z1250 57),(R Z5566 u93 93),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u111 Z2482 111),Z6965,(R u111 Z2482 111),(R u111 Z2482 111)⟩,Z3491⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4940 u15 15) u79 79) u90 90),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1814,(R Z5809 u126 126),Z1814,Z1814⟩,⟨Z2699,(R (R Z7226 u64 64) u128 128),Z2699,Z2699⟩,Z3789⟩,⟨⟨(R u68 Z587 68),(R (R Z5026 u15 15) u79 79),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z2000,Z6250,Z2000,Z2000⟩,⟨(R u117 Z2845 117),Z7583,(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R (R Z4100 u15 15) u79 79)⟩,⟨⟨Z1023,(R (R Z5353 u90 90) u106 106),Z1023,Z1023⟩,⟨(R u111 Z2222 111),Z6694,(R u111 Z2222 111),(R u111 Z2222 111)⟩,(R u121 Z3028 121),(R Z4350 u91 91)⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4652,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1398,Z5687,Z1398,Z1398⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7026 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3570⟩,⟨⟨(R u68 Z379 68),(R (R (R Z4959 u15 15) u79 79) u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u68 Z1851 68),(R Z5866 u126 126),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2724 53),(R (R Z7319 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3837⟩,⟨⟨(R u14 Z670 14),(R (R (R Z5049 u15 15) u79 79) u126 126),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z2038,Z6342,Z2038,Z2038⟩,⟨(R Z2907 u128 128),(R (R Z7666 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩,(R Z4190 u90 90)⟩,⟨⟨(R u86 Z1118 86),(R Z5405 u90 90),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2276,Z6755,Z2276,Z2276⟩,(R Z3100 u128 128),(R Z4398 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4510,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1175,(R (R Z5472 u91 91) u106 106),Z1175,Z1175⟩,⟨Z2362,(R (R Z6862 u64 64) u128 128),Z2362,Z2362⟩,(R u111 Z3256 111)⟩,⟨⟨(R u65 Z202 65),(R Z4702 u126 126),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u96 (R u94 Z1635 94) 96),(R Z5756 u106 106),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨Z2639,Z7091,Z2639,Z2639⟩,Z3651⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4993 u15 15) u79 79),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1929,Z6078,Z1929,Z1929⟩,⟨(R u53 Z2755 53),(R (R Z7433 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3882⟩,⟨⟨Z932,Z5247,Z932,Z932⟩,⟨Z2081,Z6462,Z2081,Z2081⟩,⟨(R u121 Z2942 121),Z7798,(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4265 u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4567 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u96 Z1216 96),(R (R Z5508 u91 91) u126 126),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u111 (R u109 Z2441 109) 111),Z6910,(R u111 (R u109 Z2441 109) 111),(R u111 (R u109 Z2441 109) 111)⟩,Z3382⟩,⟨⟨(R Z302 u15 15),(R (R Z4925 u15 15) u79 79),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1750,(R (R Z5784 u106 106) u126 126),Z1750,Z1750⟩,⟨Z2671,(R (R Z7166 u64 64) u128 128),Z2671,Z2671⟩,Z3756⟩,⟨⟨(R u4 Z557 4),(R (R (R Z5012 u15 15) u79 79) u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1966,(R (R Z6166 u64 64) u128 128),Z1966,Z1966⟩,⟨(R u53 Z2817 53),(R (R Z7500 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R (R (R Z4064 u15 15) u79 79) u91 91)⟩,⟨⟨(R u4 Z987 4),(R Z5301 u126 126),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2158,Z6634,Z2158,Z2158⟩,(R u57 Z3000 57),(R Z4310 u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4599,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1302,(R (R Z5575 u93 93) u126 126),Z1302,Z1302⟩,⟨(R u111 Z2489 111),Z6976,(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3503⟩,⟨⟨(R u4 Z351 4),(R (R (R Z4945 u15 15) u79 79) u90 90),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1818,(R Z5841 u126 126),Z1818,Z1818⟩,⟨Z2706,Z7259,Z2706,Z2706⟩,Z3799⟩,⟨⟨Z599,(R (R Z5037 u15 15) u79 79),Z599,Z599⟩,⟨(R u111 Z2008 111),Z6278,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨Z2857,Z7601,Z2857,Z2857⟩,(R (R Z4105 u15 15) u79 79)⟩,⟨⟨(R u117 (R u86 Z1056 86) 117),(R (R Z5371 u90 90) u126 126),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u111 Z2234 111),Z6716,(R u111 Z2234 111),(R u111 Z2234 111)⟩,Z3052,(R Z4365 u91 91)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4674,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1419 u32 32),Z5695,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2582,Z7038,Z2582,Z2582⟩,Z3579⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4963 u15 15) u79 79) u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u68 Z1859 68),Z5958,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2732 53),(R (R Z7342 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3854⟩,⟨⟨(R u96 Z803 96),(R (R Z5053 u15 15) u79 79),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z2053,Z6354,Z2053,Z2053⟩,⟨(R Z2911 u128 128),(R (R Z7684 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩,Z4210⟩,⟨⟨(R u94 (R u86 Z1122 86) 94),(R (R Z5410 u90 90) u126 126),(R u94 (R u86 Z1122 86) 94),(R u94 (R u86 Z1122 86) 94)⟩,⟨(R Z2289 u106 106),Z6775,(R Z2289 u106 106),(R Z2289 u106 106)⟩,(R Z3104 u128 128),(R Z4410 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4526,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1179,(R Z5480 u91 91),Z1179,Z1179⟩,⟨(R u14 Z2366 14),(R (R Z6877 u64 64) u128 128),(R u14 Z2366 14),(R u14 Z2366 14)⟩,Z3331⟩,⟨⟨(R u65 Z212 65),(R Z4713 u126 126),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R (R Z5772 u106 106) u126 126),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨Z2649,Z7113,Z2649,Z2649⟩,Z3684⟩,⟨⟨Z493,(R (R Z4999 u15 15) u79 79),Z493,Z493⟩,⟨Z1939,Z6106,Z1939,Z1939⟩,⟨(R u53 Z2761 53),Z7463,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3886⟩,⟨⟨Z966,(R Z5258 u106 106),Z966,Z966⟩,⟨(R u57 Z2093 57),Z6478,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2947 57),(R (R Z7817 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4274 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4574 u106 106),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u96 (R u86 Z1222 86) 96),(R Z5536 u93 93),(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨Z2467,Z6927,Z2467,Z2467⟩,Z3417⟩,⟨⟨(R Z329 u79 79),(R (R Z4930 u15 15) u79 79),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R Z1763 u106 106),Z5797,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2683,Z7179,Z2683,Z2683⟩,Z3762⟩,⟨⟨(R u4 Z564 4),(R (R (R Z5017 u15 15) u79 79) u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1973,Z6190,Z1973,Z1973⟩,⟨(R u53 Z2821 53),Z7520,(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R (R Z4080 u15 15) u79 79)⟩,⟨⟨(R u68 Z1002 68),Z5309,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2189,Z6654,Z2189,Z2189⟩,(R u57 Z3010 57),(R Z4321 u91 91)⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4606,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1346,(R Z5663 u106 106),Z1346,Z1346⟩,⟨(R Z2506 u128 128),(R (R Z6981 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3545⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4949 u15 15) u79 79) u90 90),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u4 Z1828 4),(R Z5852 u126 126),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2713,(R (R Z7277 u64 64) u128 128),Z2713,Z2713⟩,Z3823⟩,⟨⟨(R u14 Z654 14),(R (R Z5041 u15 15) u79 79),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u111 Z2014 111),Z6298,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R Z2880 u64 64),(R (R Z7622 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R (R Z4111 u15 15) u79 79)⟩,⟨⟨(R u94 (R u86 Z1104 86) 94),(R (R (R Z5380 u90 90) u106 106) u126 126),(R u94 (R u86 Z1104 86) 94),(R u94 (R u86 Z1104 86) 94)⟩,⟨Z2243,(R (R Z6730 u64 64) u128 128),Z2243,Z2243⟩,(R Z3075 u64 64),(R Z4373 u93 93)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4682,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1469 u30 30),Z5704,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2601,Z7057,Z2601,Z2601⟩,Z3591⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4968 u15 15) u79 79) u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u68 Z1864 68),Z5978,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2738 117),(R (R Z7387 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3861⟩,⟨⟨(R u1 Z817 1),(R Z5197 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2066,(R (R Z6398 u64 64) u128 128),Z2066,Z2066⟩,⟨(R u57 Z2918 57),(R (R Z7711 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z4230⟩,⟨⟨Z1132,(R (R Z5424 u91 91) u93 93),Z1132,Z1132⟩,⟨Z2293,(R (R Z6792 u64 64) u128 128),Z2293,Z2293⟩,(R Z3179 u64 64),Z4472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4538,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1192,(R Z5493 u91 91),Z1192,Z1192⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),Z6887,(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,Z3351⟩,⟨⟨Z228,(R Z4721 u126 126),Z228,Z228⟩,⟨(R u65 Z1689 65),(R Z5776 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2661,(R (R Z7127 u64 64) u128 128),Z2661,Z2661⟩,Z3710⟩,⟨⟨(R Z543 u91 91),(R (R Z5003 u15 15) u79 79),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1948,Z6122,Z1948,Z1948⟩,⟨(R u117 Z2785 117),(R (R Z7473 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩,(R Z3967 u126 126)⟩,⟨⟨Z970,(R Z5272 u106 106),Z970,Z970⟩,⟨Z2138,Z6514,Z2138,Z2138⟩,⟨(R u57 Z2951 57),(R (R Z7829 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4290 u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4579 u106 106),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u96 Z1228 96),(R (R Z5547 u93 93) u106 106),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R (R Z2477 u47 47) u64 64),Z6941,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,Z3427⟩,⟨⟨Z334,(R (R (R Z4935 u15 15) u79 79) u126 126),Z334,Z334⟩,⟨Z1787,Z5802,Z1787,Z1787⟩,⟨Z2693,Z7193,Z2693,Z2693⟩,Z3780⟩,⟨⟨(R u68 Z580 68),(R (R Z5022 u15 15) u79 79),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1977,Z6226,Z1977,Z1977⟩,⟨(R u117 Z2835 117),Z7574,(R u117 Z2835 117),(R u117 Z2835 117)⟩,(R (R Z4085 u15 15) u79 79)⟩,⟨⟨(R u68 Z1012 68),(R (R Z5323 u90 90) u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2215 u47 47),Z6674,(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u57 Z3014 57),(R (R Z4330 u91 91) u106 106)⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z4613 u126 126),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1358,(R Z5669 u106 106),Z1358,Z1358⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7007,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3550⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4954 u15 15) u79 79) u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u4 Z1836 4),Z5859,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2717,(R (R Z7292 u64 64) u128 128),Z2717,Z2717⟩,Z3829⟩,⟨⟨(R u14 Z661 14),(R (R (R Z5045 u15 15) u79 79) u126 126),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z2030,Z6322,Z2030,Z2030⟩,⟨Z2897,Z7641,Z2897,Z2897⟩,(R (R Z4117 u15 15) u79 79)⟩,⟨⟨(R u94 (R u86 Z1110 86) 94),(R Z5389 u90 90),(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,⟨Z2254,Z6740,Z2254,Z2254⟩,Z3093,(R Z4386 u93 93)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4686 u126 126),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1564,(R (R Z5715 u106 106) u126 126),Z1564,Z1564⟩,⟨Z2608,Z7071,Z2608,Z2608⟩,Z3613⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4973 u15 15) u79 79) u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u117 Z1903 117),Z6010,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2744 117),Z7399,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3874⟩,⟨⟨Z864,(R Z5215 u91 91),Z864,Z864⟩,⟨Z2071,Z6418,Z2071,Z2071⟩,⟨(R u57 Z2927 57),Z7777,(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z4242⟩,⟨⟨Z1146,(R Z5457 u91 91),Z1146,Z1146⟩,⟨(R u111 (R u109 Z2325 109) 111),Z6813,(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩,(R Z3183 u30 30),Z4488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4498,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1161,(R (R Z5467 u91 91) u106 106),Z1161,Z1161⟩,⟨Z2359,(R (R Z6838 u64 64) u128 128),Z2359,Z2359⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u1 Z180 1),Z4696,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R (R (R Z1605 u79 79) u91 91) u93 93),Z5740,(R (R (R Z1605 u79 79) u91 91) u93 93),(R (R (R Z1605 u79 79) u91 91) u93 93)⟩,⟨Z2623,Z7084,Z2623,Z2623⟩,Z3642⟩,⟨⟨(R u14 Z447 14),(R (R (R Z4978 u15 15) u79 79) u93 93),(R u14 Z447 14),(R u14 Z447 14)⟩,⟨(R u117 Z1913 117),Z6042,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R (R u117 Z2752 117) u125 125),Z7423,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,Z3879⟩,⟨⟨(R Z914 u90 90),(R Z5232 u93 93),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z2078,Z6442,Z2078,Z2078⟩,⟨(R u121 Z2933 121),(R (R Z7793 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R (R Z4254 u90 90) u91 91)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4556 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1211 86),(R Z5502 u91 91),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R u111 Z2433 111),Z6899,(R u111 Z2433 111),(R u111 Z2433 111)⟩,Z3359⟩,⟨⟨(R u86 Z270 86),(R (R (R Z4921 u15 15) u79 79) u90 90),(R u86 Z270 86),(R u86 Z270 86)⟩,⟨Z1729,(R (R Z5781 u106 106) u126 126),Z1729,Z1729⟩,⟨Z2667,(R (R Z7157 u64 64) u128 128),Z2667,Z2667⟩,Z3725⟩,⟨⟨(R u4 Z551 4),(R (R Z5009 u15 15) u79 79),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1961,Z6154,Z1961,Z1961⟩,⟨(R u53 Z2808 53),(R (R Z7485 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩,(R (R (R Z4058 u15 15) u79 79) u90 90)⟩,⟨⟨(R u4 Z982 4),Z5292,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2151,Z6602,Z2151,Z2151⟩,⟨(R u57 Z2956 57),(R (R Z7845 u64 64) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩,(R Z4303 u90 90)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4588 u106 106),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R (R (R Z1282 u90 90) u91 91) u93 93),(R Z5567 u93 93),(R (R (R Z1282 u90 90) u91 91) u93 93),(R (R (R Z1282 u90 90) u91 91) u93 93)⟩,⟨(R u111 Z2484 111),Z6967,(R u111 Z2484 111),(R u111 Z2484 111)⟩,Z3495⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4941 u15 15) u79 79) u90 90),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1815,Z5810,Z1815,Z1815⟩,⟨Z2701,(R (R Z7237 u64 64) u128 128),Z2701,Z2701⟩,Z3792⟩,⟨⟨(R u68 Z589 68),(R (R (R Z5027 u15 15) u79 79) u126 126),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z2001 u47 47),Z6266,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2846 117),Z7586,(R u117 Z2846 117),(R u117 Z2846 117)⟩,(R (R Z4101 u15 15) u79 79)⟩,⟨⟨(R u53 Z1038 53),(R Z5356 u90 90),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2224,(R (R Z6697 u64 64) u128 128),Z2224,Z2224⟩,(R u121 Z3036 121),(R Z4354 u91 91)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4656,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1403,(R Z5691 u126 126),Z1403,Z1403⟩,⟨Z2560,(R (R Z7030 u64 64) u128 128),Z2560,Z2560⟩,Z3574⟩,⟨⟨Z384,(R (R (R Z4960 u15 15) u79 79) u91 91),Z384,Z384⟩,⟨(R u68 Z1853 68),Z5867,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2725 53),Z7323,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3839⟩,⟨⟨Z758,(R (R Z5050 u15 15) u79 79),Z758,Z758⟩,⟨Z2044,(R (R Z6345 u64 64) u128 128),Z2044,Z2044⟩,⟨Z2908,(R (R Z7672 u64 64) u128 128),Z2908,Z2908⟩,(R Z4194 u91 91)⟩,⟨⟨(R u94 (R u86 Z1119 86) 94),(R Z5407 u90 90),(R u94 (R u86 Z1119 86) 94),(R u94 (R u86 Z1119 86) 94)⟩,⟨Z2278,(R (R Z6763 u64 64) u128 128),Z2278,Z2278⟩,(R Z3101 u128 128),(R Z4402 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4512,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1176,(R Z5474 u91 91),Z1176,Z1176⟩,⟨(R u14 Z2363 14),Z6865,(R u14 Z2363 14),(R u14 Z2363 14)⟩,(R u111 Z3257 111)⟩,⟨⟨(R u65 Z206 65),(R Z4704 u126 126),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 Z1640 96),(R Z5758 u106 106),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2645,(R (R Z7094 u64 64) u128 128),Z2645,Z2645⟩,Z3675⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z4995 u15 15) u79 79),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1931,Z6094,Z1931,Z1931⟩,⟨(R u53 Z2756 53),Z7439,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3883⟩,⟨⟨Z935,Z5251,Z935,Z935⟩,⟨Z2082,Z6466,Z2082,Z2082⟩,⟨(R u121 Z2943 121),(R (R Z7802 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4266 u90 90)⟩⟩,⟨⟨⟨Z35,(R Z4568 u106 106),Z35,Z35⟩,⟨(R u96 Z1217 96),(R Z5525 u93 93),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u111 (R Z2452 u79 79) 111),(R (R Z6916 u64 64) u128 128),(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,Z3385⟩,⟨⟨(R Z303 u15 15),(R (R Z4926 u15 15) u79 79),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R Z1760 u106 106),(R (R Z5786 u106 106) u126 126),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2672,(R (R Z7169 u64 64) u128 128),Z2672,Z2672⟩,Z3758⟩,⟨⟨(R u4 Z560 4),(R (R (R Z5014 u15 15) u79 79) u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1968,Z6174,Z1968,Z1968⟩,⟨(R u53 Z2818 53),Z7501,(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R (R (R Z4066 u15 15) u79 79) u93 93)⟩,⟨⟨(R u4 Z989 4),Z5302,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2159,Z6638,Z2159,Z2159⟩,(R u57 Z3001 57),(R Z4311 u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4600,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1311 u30 30),(R Z5576 u93 93),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2493,Z6977,Z2493,Z2493⟩,Z3517⟩,⟨⟨(R u4 Z352 4),(R (R (R Z4946 u15 15) u79 79) u90 90),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u4 Z1822 4),(R Z5845 u126 126),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2707,(R (R Z7264 u64 64) u128 128),Z2707,Z2707⟩,Z3801⟩,⟨⟨(R u14 Z607 14),(R (R Z5038 u15 15) u79 79),(R u14 Z607 14),(R u14 Z607 14)⟩,⟨Z2010,Z6286,Z2010,Z2010⟩,⟨Z2859,(R (R Z7604 u64 64) u128 128),Z2859,Z2859⟩,(R (R Z4106 u15 15) u79 79)⟩,⟨⟨(R u117 (R u86 Z1059 86) 117),(R (R Z5376 u90 90) u106 106),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2235,Z6719,Z2235,Z2235⟩,Z3072,(R Z4366 u91 91)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4676,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u96 Z1438 96),Z5698,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2583,Z7042,Z2583,Z2583⟩,Z3585⟩,⟨⟨(R u1 Z398 1),(R (R (R (R Z4964 u15 15) u79 79) u91 91) u126 126),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u68 Z1860 68),Z5966,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2735 53),(R (R Z7352 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3858⟩,⟨⟨(R u96 Z804 96),(R (R (R Z5054 u15 15) u79 79) u126 126),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z2056,Z6374,Z2056,Z2056⟩,⟨(R u57 Z2914 57),(R (R Z7687 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R Z4213 u106 106)⟩,⟨⟨(R u86 Z1125 86),(R Z5412 u90 90),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R Z2290 u106 106),(R (R Z6778 u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R u57 (R u53 Z3110 53) 57),(R (R Z4414 u93 93) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4530,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1180,(R Z5489 u91 91),Z1180,Z1180⟩,⟨(R u14 Z2367 14),Z6879,(R u14 Z2367 14),(R u14 Z2367 14)⟩,Z3335⟩,⟨⟨(R u65 Z213 65),(R Z4714 u126 126),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 Z1649 96),(R Z5773 u106 106),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2658,Z7114,Z2658,Z2658⟩,Z3691⟩,⟨⟨(R Z514 u15 15),(R (R (R Z5000 u15 15) u79 79) u126 126),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1942,Z6110,Z1942,Z1942⟩,⟨(R u117 Z2780 117),(R (R Z7467 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩,(R Z3914 u91 91)⟩,⟨⟨(R Z967 u91 91),Z5263,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6486,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u57 Z2948 57),(R (R Z7822 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4276 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4576 u106 106),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u96 (R u86 Z1223 86) 96),(R (R Z5540 u93 93) u126 126),(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨Z2469,(R (R Z6931 u64 64) u128 128),Z2469,Z2469⟩,Z3422⟩,⟨⟨Z330,(R (R Z4931 u15 15) u79 79),Z330,Z330⟩,⟨(R Z1764 u106 106),Z5798,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2689,(R (R Z7187 u64 64) u128 128),Z2689,Z2689⟩,Z3763⟩,⟨⟨(R u4 Z566 4),(R (R (R Z5018 u15 15) u79 79) u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1974,Z6206,Z1974,Z1974⟩,⟨(R u53 Z2822 53),(R (R Z7563 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R (R (R Z4081 u15 15) u79 79) u106 106)⟩,⟨⟨(R u68 Z1004 68),Z5311,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2198,Z6658,Z2198,Z2198⟩,(R u57 Z3011 57),(R Z4322 u91 91)⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4608,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1347,(R Z5665 u106 106),Z1347,Z1347⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6990,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3546⟩,⟨⟨(R u68 Z366 68),(R (R (R (R Z4950 u15 15) u79 79) u90 90) u126 126),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u4 Z1831 4),Z5854,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2714,(R (R Z7282 u64 64) u128 128),Z2714,Z2714⟩,Z3826⟩,⟨⟨(R u14 Z656 14),(R (R Z5042 u15 15) u79 79),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R u111 Z2020 111),Z6302,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R Z2881 u64 64),(R (R Z7626 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R (R (R Z4113 u15 15) u79 79) u126 126)⟩,⟨⟨(R u86 Z1105 86),(R (R Z5381 u90 90) u106 106),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2245,Z6733,Z2245,Z2245⟩,Z3086,(R Z4374 u93 93)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4683,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1470 u30 30),(R Z5705 u126 126),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2602,Z7062,Z2602,Z2602⟩,Z3593⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z4969 u15 15) u79 79) u93 93) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1871,Z5986,Z1871,Z1871⟩,⟨(R u117 Z2740 117),(R (R Z7391 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3866⟩,⟨⟨(R u65 Z840 65),(R (R Z5198 u90 90) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2067,Z6402,Z2067,Z2067⟩,⟨(R u57 Z2920 57),(R (R Z7722 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z4234⟩,⟨⟨Z1134,(R (R Z5428 u91 91) u93 93),Z1134,Z1134⟩,⟨(R Z2294 u106 106),Z6798,(R Z2294 u106 106),(R Z2294 u106 106)⟩,(R (R Z3180 u30 30) u64 64),(R Z4473 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4541,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z5494 u91 91),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u111 (R u109 Z2428 109) 111),Z6888,(R u111 (R u109 Z2428 109) 111),(R u111 (R u109 Z2428 109) 111)⟩,Z3352⟩,⟨⟨(R u14 Z237 14),(R Z4722 u126 126),(R u14 Z237 14),(R u14 Z237 14)⟩,⟨(R u65 Z1694 65),(R (R Z5777 u106 106) u126 126),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2662,(R (R Z7144 u64 64) u128 128),Z2662,Z2662⟩,Z3713⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z5005 u15 15) u79 79),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1949,Z6126,Z1949,Z1949⟩,⟨(R u117 (R u86 Z2786 86) 117),Z7474,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,(R (R Z4054 u15 15) u79 79)⟩,⟨⟨(R u4 Z973 4),(R (R Z5275 u106 106) u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2140,Z6526,Z2140,Z2140⟩,⟨(R u57 Z2952 57),(R (R Z7832 u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩,(R Z4291 u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4580 u106 106),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u57 Z1239 57),(R (R (R Z5549 u93 93) u106 106) u126 126),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2478 u47 47) u64 64),(R (R Z6945 u64 64) u128 128),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,Z3428⟩,⟨⟨(R u4 Z335 4),(R (R Z4936 u15 15) u79 79),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1789,Z5804,Z1789,Z1789⟩,⟨Z2694,Z7197,Z2694,Z2694⟩,Z3782⟩,⟨⟨(R u68 Z581 68),(R (R Z5023 u15 15) u79 79),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1984,(R (R Z6230 u64 64) u128 128),Z1984,Z1984⟩,⟨(R u117 Z2836 117),Z7576,(R u117 Z2836 117),(R u117 Z2836 117)⟩,(R (R Z4088 u15 15) u79 79)⟩,⟨⟨(R u68 Z1013 68),(R (R (R Z5330 u90 90) u93 93) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u111 Z2216 111),Z6682,(R u111 Z2216 111),(R u111 Z2216 111)⟩,(R u57 Z3015 57),(R Z4334 u91 91)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4618,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1363,(R (R Z5670 u106 106) u126 126),Z1363,Z1363⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7008 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3563⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4955 u15 15) u79 79) u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u4 Z1837 4),(R Z5860 u126 126),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2718,Z7301,Z2718,Z2718⟩,Z3830⟩,⟨⟨(R u14 Z663 14),(R (R Z5046 u15 15) u79 79),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z2032,Z6326,Z2032,Z2032⟩,⟨Z2901,(R (R Z7642 u64 64) u128 128),Z2901,Z2901⟩,(R (R Z4118 u15 15) u79 79)⟩,⟨⟨(R u94 (R u86 Z1113 86) 94),(R (R Z5401 u90 90) u126 126),(R u94 (R u86 Z1113 86) 94),(R u94 (R u86 Z1113 86) 94)⟩,⟨Z2264,Z6744,Z2264,Z2264⟩,Z3094,(R Z4393 u93 93)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4688 u126 126),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1566,(R Z5716 u106 106),Z1566,Z1566⟩,⟨Z2609,Z7076,Z2609,Z2609⟩,Z3620⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4974 u15 15) u79 79) u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u117 (R u109 Z1905 109) 117),Z6014,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u117 Z2745 117),Z7400,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3875⟩,⟨⟨(R Z885 u22 22),(R Z5219 u91 91),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z2072,Z6422,Z2072,Z2072⟩,⟨(R u57 Z2928 57),(R (R Z7781 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4246 u126 126)⟩,⟨⟨Z1151,(R Z5458 u91 91),Z1151,Z1151⟩,⟨(R u111 (R u109 Z2334 109) 111),Z6814,(R u111 (R u109 Z2334 109) 111),(R u111 (R u109 Z2334 109) 111)⟩,(R (R Z3184 u30 30) u64 64),Z4490⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4504,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1165,(R (R Z5468 u91 91) u106 106),Z1165,Z1165⟩,⟨Z2360,(R (R Z6855 u64 64) u128 128),Z2360,Z2360⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u1 Z181 1),Z4698,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u96 (R u94 Z1633 94) 96),Z5744,(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨Z2634,Z7086,Z2634,Z2634⟩,Z3644⟩,⟨⟨(R u14 Z459 14),(R (R Z4991 u15 15) u79 79),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z6054,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨Z2753,Z7428,Z2753,Z2753⟩,Z3880⟩,⟨⟨Z917,(R (R Z5233 u93 93) u126 126),Z917,Z917⟩,⟨Z2079,(R (R Z6446 u64 64) u128 128),Z2079,Z2079⟩,⟨(R u121 Z2936 121),(R (R Z7796 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R (R Z4257 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4564 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1212 86),(R Z5505 u91 91),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u111 (R u109 Z2438 109) 111),(R (R Z6900 u64 64) u128 128),(R u111 (R u109 Z2438 109) 111),(R u111 (R u109 Z2438 109) 111)⟩,Z3373⟩,⟨⟨(R Z276 u78 78),(R (R (R Z4922 u15 15) u79 79) u91 91),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1734,(R Z5782 u106 106),Z1734,Z1734⟩,⟨Z2668,Z7159,Z2668,Z2668⟩,Z3727⟩,⟨⟨(R u4 Z554 4),(R (R (R Z5010 u15 15) u79 79) u126 126),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1963,Z6162,Z1963,Z1963⟩,⟨(R u53 Z2809 53),(R (R Z7488 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R (R (R Z4060 u15 15) u79 79) u90 90)⟩,⟨⟨(R u4 Z984 4),(R Z5296 u126 126),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2154,(R (R Z6626 u64 64) u128 128),Z2154,Z2154⟩,⟨(R u121 Z2974 121),(R (R Z7848 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩,(R (R Z4305 u90 90) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4593,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1291,(R (R Z5570 u93 93) u126 126),Z1291,Z1291⟩,⟨(R u111 Z2485 111),Z6969,(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3498⟩,⟨⟨(R u4 Z346 4),(R (R (R (R Z4942 u15 15) u79 79) u90 90) u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1816,(R Z5816 u126 126),Z1816,Z1816⟩,⟨Z2703,Z7242,Z2703,Z2703⟩,Z3793⟩,⟨⟨(R u68 Z590 68),(R (R Z5028 u15 15) u79 79),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u111 Z2005 111),Z6270,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u117 Z2847 117),(R (R Z7587 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩,(R (R Z4103 u15 15) u79 79)⟩,⟨⟨(R Z1044 u22 22),(R (R Z5361 u90 90) u126 126),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2230,(R (R Z6698 u64 64) u128 128),Z2230,Z2230⟩,(R u121 Z3037 121),(R Z4358 u91 91)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4665 u126 126),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1404,Z5693,Z1404,Z1404⟩,⟨Z2576,(R (R Z7033 u64 64) u128 128),Z2576,Z2576⟩,Z3575⟩,⟨⟨Z387,(R (R (R Z4961 u15 15) u79 79) u91 91),Z387,Z387⟩,⟨(R u68 Z1854 68),(R Z5868 u126 126),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2726 53),(R (R Z7331 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3840⟩,⟨⟨(R u14 Z773 14),(R (R Z5051 u15 15) u79 79),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z2047,(R (R Z6346 u64 64) u128 128),Z2047,Z2047⟩,⟨(R Z2909 u128 128),(R (R Z7677 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩,(R Z4198 u93 93)⟩,⟨⟨(R u94 (R u86 Z1120 86) 94),(R Z5408 u90 90),(R u94 (R u86 Z1120 86) 94),(R u94 (R u86 Z1120 86) 94)⟩,⟨Z2285,Z6768,Z2285,Z2285⟩,Z3102,(R Z4405 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4513 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1177,(R Z5476 u91 91),Z1177,Z1177⟩,⟨(R u14 Z2364 14),(R (R Z6868 u64 64) u128 128),(R u14 Z2364 14),(R u14 Z2364 14)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u65 Z207 65),Z4706,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u96 (R u94 Z1643 94) 96),(R Z5768 u106 106),(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨Z2646,Z7098,Z2646,Z2646⟩,Z3677⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R (R Z4996 u15 15) u79 79),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1935,(R (R Z6098 u64 64) u128 128),Z1935,Z1935⟩,⟨(R u53 Z2758 53),(R (R Z7443 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3884⟩,⟨⟨Z938,(R Z5256 u126 126),Z938,Z938⟩,⟨(R u57 Z2086 57),Z6470,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u121 Z2945 121) u125 125),(R (R Z7807 u64 64) u128 128),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩,(R Z4270 u90 90)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4570 u106 106),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u96 (R u86 Z1219 86) 96),(R (R Z5530 u93 93) u126 126),(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨Z2454,Z6919,Z2454,Z2454⟩,Z3386⟩,⟨⟨Z317,(R (R (R Z4927 u15 15) u79 79) u106 106),Z317,Z317⟩,⟨Z1761,(R Z5787 u106 106),Z1761,Z1761⟩,⟨Z2677,(R (R Z7172 u64 64) u128 128),Z2677,Z2677⟩,Z3759⟩,⟨⟨(R u4 Z561 4),(R (R (R Z5015 u15 15) u79 79) u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1971,Z6182,Z1971,Z1971⟩,⟨(R u53 Z2819 53),Z7510,(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R (R (R Z4068 u15 15) u79 79) u93 93)⟩,⟨⟨(R u4 Z990 4),(R Z5305 u126 126),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2161,Z6646,Z2161,Z2161⟩,(R u57 Z3002 57),(R (R Z4313 u91 91) u93 93)⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4602,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R Z1313 u30 30),(R Z5585 u93 93),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2495,Z6978,Z2495,Z2495⟩,Z3538⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4947 u15 15) u79 79) u90 90),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u4 Z1825 4),Z5846,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2709,Z7265,Z2709,Z2709⟩,Z3803⟩,⟨⟨(R (R (R Z646 u78 78) u79 79) u93 93),(R (R Z5039 u15 15) u79 79),(R (R (R Z646 u78 78) u79 79) u93 93),(R (R (R Z646 u78 78) u79 79) u93 93)⟩,⟨(R u111 Z2011 111),(R (R Z6290 u64 64) u128 128),(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨Z2875,Z7613,Z2875,Z2875⟩,(R (R Z4108 u15 15) u79 79)⟩,⟨⟨(R u117 Z1062 117),(R (R Z5378 u90 90) u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2239,Z6725,Z2239,Z2239⟩,(R Z3073 u64 64),(R Z4367 u91 91)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4678,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u96 Z1439 96),Z5699,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2585,Z7048,Z2585,Z2585⟩,Z3586⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4965 u15 15) u79 79) u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u68 Z1862 68),Z5970,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2736 53),(R (R Z7369 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3859⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z5055 u15 15) u79 79),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z2059,Z6382,Z2059,Z2059⟩,⟨(R u57 Z2916 57),Z7699,(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R Z4214 u106 106)⟩,⟨⟨Z1129,(R (R Z5413 u90 90) u126 126),Z1129,Z1129⟩,⟨(R Z2291 u106 106),Z6781,(R Z2291 u106 106),(R Z2291 u106 106)⟩,(R u57 (R u53 Z3116 53) 57),(R Z4418 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4534,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1182,(R Z5490 u91 91),Z1182,Z1182⟩,⟨(R u14 Z2368 14),(R (R Z6880 u64 64) u128 128),(R u14 Z2368 14),(R u14 Z2368 14)⟩,Z3337⟩,⟨⟨(R u65 Z214 65),Z4718,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5774 u106 106),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2659,(R (R Z7117 u64 64) u128 128),Z2659,Z2659⟩,Z3696⟩,⟨⟨(R Z515 u15 15),(R (R Z5001 u15 15) u79 79),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1945,Z6114,Z1945,Z1945⟩,⟨(R u117 Z2782 117),Z7468,(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3930⟩,⟨⟨(R Z968 u91 91),(R Z5266 u126 126),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R Z6490 u64 64) u128 128),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z2949 57),Z7825,(R u57 Z2949 57),(R u57 Z2949 57)⟩,(R Z4285 u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4577 u106 106),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1224 86),(R (R Z5544 u93 93) u106 106),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2472,Z6934,Z2472,Z2472⟩,Z3424⟩,⟨⟨(R Z332 u79 79),(R (R Z4933 u15 15) u79 79),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1765,(R Z5800 u126 126),Z1765,Z1765⟩,⟨Z2690,Z7189,Z2690,Z2690⟩,Z3775⟩,⟨⟨(R u68 Z574 68),(R (R (R (R Z5019 u15 15) u79 79) u106 106) u126 126),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1975,Z6210,Z1975,Z1975⟩,⟨(R u117 Z2833 117),(R (R Z7566 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩,(R (R (R Z4082 u15 15) u79 79) u106 106)⟩,⟨⟨(R u68 Z1006 68),(R Z5312 u126 126),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z2210 u47 47),Z6666,(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u57 Z3012 57),(R Z4326 u91 91)⟩⟩,⟨⟨⟨(R u4 Z148 4),Z4609,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1349,(R Z5666 u106 106),Z1349,Z1349⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6991 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3547⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4951 u15 15) u79 79) u90 90),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u4 Z1833 4),(R Z5855 u126 126),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2715,(R (R Z7286 u64 64) u128 128),Z2715,Z2715⟩,Z3827⟩,⟨⟨(R u14 Z657 14),(R (R Z5043 u15 15) u79 79),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u111 Z2021 111),Z6306,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R Z2883 u64 64),(R (R Z7629 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R (R (R Z4114 u15 15) u79 79) u126 126)⟩,⟨⟨(R u94 (R u86 Z1107 86) 94),(R Z5383 u90 90),(R u94 (R u86 Z1107 86) 94),(R u94 (R u86 Z1107 86) 94)⟩,⟨Z2246,Z6734,Z2246,Z2246⟩,Z3087,(R Z4378 u93 93)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4684,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1472 u30 30),(R Z5710 u106 106),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2606,Z7064,Z2606,Z2606⟩,Z3594⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4970 u15 15) u79 79) u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u53 Z1874 53),Z6002,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2741 117),(R (R Z7394 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3868⟩,⟨⟨(R u65 Z849 65),(R (R Z5206 u90 90) u126 126),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2068,Z6406,Z2068,Z2068⟩,⟨(R u57 Z2922 57),(R (R Z7726 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z4237⟩,⟨⟨Z1135,(R (R (R Z5429 u91 91) u93 93) u126 126),Z1135,Z1135⟩,⟨(R u111 (R u109 Z2322 109) 111),Z6802,(R u111 (R u109 Z2322 109) 111),(R u111 (R u109 Z2322 109) 111)⟩,(R (R Z3181 u30 30) u64 64),(R Z4474 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4542,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1207 u32 32),(R Z5496 u91 91),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u111 (R u109 Z2429 109) 111),Z6892,(R u111 (R u109 Z2429 109) 111),(R u111 (R u109 Z2429 109) 111)⟩,Z3353⟩,⟨⟨(R u14 Z243 14),Z4725,(R u14 Z243 14),(R u14 Z243 14)⟩,⟨(R u65 Z1698 65),(R Z5778 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2663,Z7145,Z2663,Z2663⟩,Z3718⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z5006 u15 15) u79 79),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1950,Z6142,Z1950,Z1950⟩,⟨(R u117 (R u86 Z2789 86) 117),Z7475,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,(R (R Z4055 u15 15) u79 79)⟩,⟨⟨(R u4 Z976 4),(R Z5276 u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2141,(R (R Z6530 u64 64) u128 128),Z2141,Z2141⟩,⟨(R u57 Z2953 57),(R (R Z7836 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R Z4294 u90 90)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4582 u106 106) u126 126),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u57 Z1242 57),(R (R Z5550 u93 93) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2480 u64 64),Z6957,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3471⟩,⟨⟨(R u4 Z339 4),(R (R (R (R Z4937 u15 15) u79 79) u90 90) u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1808,(R Z5805 u126 126),Z1808,Z1808⟩,⟨Z2697,(R (R Z7201 u64 64) u128 128),Z2697,Z2697⟩,Z3786⟩,⟨⟨(R u68 Z583 68),(R (R Z5024 u15 15) u79 79),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1990,Z6234,Z1990,Z1990⟩,⟨(R u117 Z2843 117),(R (R Z7577 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R (R Z4096 u15 15) u79 79)⟩,⟨⟨(R u68 Z1015 68),(R (R Z5333 u90 90) u93 93),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u111 Z2220 111),(R (R Z6685 u64 64) u128 128),(R u111 Z2220 111),(R u111 Z2220 111)⟩,(R u121 Z3026 121),(R Z4342 u91 91)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4620,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1367,(R Z5671 u106 106),Z1367,Z1367⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7015 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3564⟩,⟨⟨(R u68 Z377 68),(R (R (R (R Z4956 u15 15) u79 79) u91 91) u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u4 Z1838 4),Z5861,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2721 53),(R (R Z7306 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3833⟩,⟨⟨(R u14 Z665 14),(R (R Z5047 u15 15) u79 79),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z2033,Z6330,Z2033,Z2033⟩,⟨Z2904,Z7656,Z2904,Z2904⟩,(R (R Z4119 u15 15) u79 79)⟩,⟨⟨(R u86 Z1114 86),(R Z5403 u90 90),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2267,(R (R Z6747 u64 64) u128 128),Z2267,Z2267⟩,Z3098,(R Z4394 u93 93)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4690,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1568,Z5718,Z1568,Z1568⟩,⟨Z2610,Z7077,Z2610,Z2610⟩,Z3633⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4975 u15 15) u79 79) u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u117 Z1907 117),Z6022,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2747 117),Z7414,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3876⟩,⟨⟨(R Z887 u22 22),(R (R Z5220 u91 91) u126 126),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2073,Z6425,Z2073,Z2073⟩,⟨(R u57 Z2929 57),(R (R Z7786 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z4250⟩,⟨⟨Z1155,(R Z5460 u91 91),Z1155,Z1155⟩,⟨(R u111 (R u109 Z2336 109) 111),(R (R Z6817 u64 64) u128 128),(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩,Z3211,Z4492⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20849 ok20849)
