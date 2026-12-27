import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s26729 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3219847) (lf 90119) (lf 90119)) (node (lf 10994520700901422022666) (lf 8043618180232095678508) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8781650092566125297862) (lf 1022405086678351898) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194319) (lf 990910678028714046) (lf 16175194319) (lf 16175194319))) (node (node (lf 1812062219) (lf 1135001673023848492) (lf 1812062219) (lf 1812062219)) (node (lf 12148170899) (lf 9371954894725486215220) (lf 12148170899) (lf 12148170899)) (node (lf 122609976631495) (lf 140754334285892) (lf 122609976631495) (lf 122609976631495)) (lf 2023655)) (node (node (lf 7748434236364146507923) (lf 1035945571099918422) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959840795) (lf 9298194943326812946490) (lf 3959840795) (lf 3959840795)) (node (lf 140202833862863) (lf 8191327224318187470862) (lf 140202833862863) (lf 140202833862863)) (lf 1157564759124345056)) (node (node (lf 87971266199692) (lf 131953610063926) (lf 87971266199692) (lf 87971266199692)) (node (lf 98531217785703672605851654) (lf 9371981937213971415130) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805189808295) (lf 990906277968871456) (lf 135805189808295) (lf 135805189808295)) (lf 3211591))) (node (node (node (lf 1204363) (lf 100064618266629) (lf 1204363) (lf 1204363)) (node (lf 97318390292645) (lf 9371909854331165917228) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085573321) (lf 140754333990944) (lf 123709085573321) (lf 123709085573321)) (node (lf 16175177937) (lf 999920076843630662) (lf 16175177937) (lf 16175177937))) (node (node (lf 9887797121270329483268) (lf 1135006071204577332) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 101716973625493) (lf 1008906378532192310) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709622509769) (lf 120960775381080) (lf 123709622509769) (lf 123709622509769)) (lf 2007257)) (node (node (lf 963853893275631750) (lf 1144037459580928096) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 434221) (lf 1135030259721961548) (lf 434221) (lf 434221)) (node (lf 1585320401457315920) (lf 1153030366190682132) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3244301)) (node (node (lf 12013838499) (lf 15033172044) (lf 12013838499) (lf 12013838499)) (node (lf 14027399367) (lf 1022405085738827788) (lf 14027399367) (lf 14027399367)) (node (lf 909411) (lf 8191291207615796346916) (lf 909411) (lf 909411)) (lf 3342673))) (node (node (node (lf 122887) (lf 15033491552) (lf 122887) (lf 122887)) (node (lf 12819243151) (lf 837768491838160948) (lf 12819243151) (lf 12819243151)) (node (lf 6107619411) (lf 140754334040102) (lf 6107619411) (lf 6107619411)) (lf 2007219)) (node (node (lf 2214731789) (lf 963872583764852794) (lf 2214731789) (lf 2214731789)) (node (lf 101717107957927) (lf 9372080996614564446262) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610379350171) (lf 1153011673955860492) (lf 122610379350171) (lf 122610379350171)) (lf 2072701)) (node (node (lf 10805780631) (lf 98967589650476) (lf 10805780631) (lf 10805780631)) (node (lf 516129) (lf 9298140911126400680014) (lf 516129) (lf 516129)) (node (lf 123709890896033) (lf 8191246163922941165590) (lf 123709890896033) (lf 123709890896033)) (lf 3227927)) (node (node (lf 8412490009117514285188) (lf 131955757547606) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14698537163) (lf 1022425976594284558) (lf 14698537163) (lf 14698537163)) (node (lf 1958059) (lf 7674728336952530599984) (lf 1958059) (lf 1958059)) (lf 3318163))) (node (node (node (lf 1384583) (lf 810742499986800684) (lf 1384583) (lf 1384583)) (node (lf 11879686289) (lf 8265069185507607035956) (lf 11879686289) (lf 11879686289)) (node (lf 52232775720983) (lf 140752723574840) (lf 52232775720983) (lf 52232775720983)) (lf 7852564533)) (node (node (lf 7674638256168252850316) (lf 126452897726540) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9076626847213796245654) (lf 8486466146488078221370) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690034775) (lf 8191029986742780477454) (lf 53332690034775) (lf 53332690034775)) (lf 140204310257855)) (node (node (lf 12550627467) (lf 117659824472116) (lf 12550627467) (lf 12550627467)) (node (lf 14161633475) (lf 8855446079352376918102) (lf 14161633475) (lf 14161633475)) (node (lf 1876195) (lf 140752253567002) (lf 1876195) (lf 1876195)) (lf 3260709)) (node (node (lf 3825541157) (lf 138553766936676) (lf 3825541157) (lf 3825541157)) (node (lf 61029271347279) (lf 124809334915092) (lf 61029271347279) (lf 61029271347279)) (node (lf 8389500973) (lf 990899682509619256) (lf 8389500973) (lf 8389500973)) (lf 3457387)))) (node (node (node (node (lf 286731) (lf 3441021) (lf 286731) (lf 286731)) (node (lf 11611234443) (lf 981879282807177260) (lf 11611234443) (lf 11611234443)) (node (lf 8781650092566125265038) (lf 140752723329050) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1958119) (lf 140752253861950) (lf 1958119) (lf 1958119))) (node (node (lf 10403029131) (lf 98964972601396) (lf 10403029131) (lf 10403029131)) (node (lf 12550824099) (lf 9298194940028278063156) (lf 12550824099) (lf 12550824099)) (node (lf 122609976533143) (lf 1022439174492110918) (lf 122609976533143) (lf 122609976533143)) (lf 17114783959)) (node (node (lf 12147925139) (lf 1008926172358901850) (lf 12147925139) (lf 12147925139)) (node (lf 105015911211163) (lf 1008919572671742028) (lf 105015911211163) (lf 105015911211163)) (node (lf 140202699579599) (lf 1153043559927758862) (lf 140202699579599) (lf 140202699579599)) (lf 3416479)) (node (node (lf 120956615032972) (lf 113262180548666) (lf 120956615032972) (lf 120956615032972)) (node (lf 7896134315035445444742) (lf 9371972933313251541088) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1974503) (lf 8191327234213792120864) (lf 1974503) (lf 1974503)) (lf 3375437))) (node (node (node (lf 1597587) (lf 12214919222) (lf 1597587) (lf 1597587)) (node (lf 130304007577741) (lf 8855446056262632734764) (lf 130304007577741) (lf 130304007577741)) (node (lf 132505178595473) (lf 1130511269615927332) (lf 132505178595473) (lf 132505178595473)) (node (lf 17248952497) (lf 8191327260602071187536) (lf 17248952497) (lf 17248952497))) (node (node (lf 774698310208405636) (lf 100064618446902) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1098979476296319124) (lf 8265105215404137693238) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14564384921) (lf 140754334449752) (lf 14564384921) (lf 14564384921)) (lf 17248755897)) (node (node (lf 1253401) (lf 1135032459349426276) (lf 1253401) (lf 1253401)) (node (lf 1423205655862738988) (lf 1144040757645852748) (lf 1423205655862738988) (lf 1423205655862738988)) (node (lf 123710025212113) (lf 1153040261795479572) (lf 123710025212113) (lf 123710025212113)) (lf 3162383)) (node (node (lf 1351717) (lf 17046683724) (lf 1351717) (lf 1351717)) (node (lf 14564270277) (lf 1130511268005314572) (lf 14564270277) (lf 14564270277)) (node (lf 811051) (lf 1153025969352065062) (lf 811051) (lf 811051)) (lf 3490133))) (node (node (node (lf 1171591) (lf 15435874311) (lf 1171591) (lf 1171591)) (node (lf 12819193999) (lf 8412553066105004310580) (lf 12819193999) (lf 12819193999)) (node (lf 14430134419) (lf 1022435874480783408) (lf 14430134419) (lf 14430134419)) (lf 2023603)) (node (node (lf 5436088337) (lf 1035930177802911802) (lf 5436088337) (lf 5436088337)) (node (lf 135802505339063) (lf 1026922976333365306) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610245001371) (lf 1153018271025725452) (lf 122610245001371) (lf 122610245001371)) (lf 1153060609606975724)) (node (node (lf 12416393365) (lf 113261241024556) (lf 12416393365) (lf 12416393365)) (node (lf 466993) (lf 9371954909019137376334) (lf 466993) (lf 466993)) (node (lf 141302345441441) (lf 1153035863883120662) (lf 141302345441441) (lf 141302345441441)) (lf 3162395)) (node (node (lf 56628540137507) (lf 125358956118106) (lf 56628540137507) (lf 56628540137507)) (node (lf 981897982089117834) (lf 1022439170734014478) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2056363) (lf 1153030368069730352) (lf 2056363) (lf 2056363)) (lf 3490145))) (node (node (node (lf 1384581) (lf 94566926090284) (lf 1384581) (lf 1384581)) (node (lf 132503030833321) (lf 8265105214304626065460) (lf 132503030833321) (lf 132503030833321)) (node (lf 65427317907479) (lf 1022435875420307518) (lf 65427317907479) (lf 65427317907479)) (lf 2007221)) (node (node (lf 1812127763) (lf 139647037456460) (lf 1812127763) (lf 1812127763)) (node (lf 3825655861) (lf 8265123232001670463546) (lf 3825655861) (lf 3825655861)) (node (lf 69825498701911) (lf 1153012773601722382) (lf 69825498701911) (lf 69825498701911)) (lf 9445881521099733975230)) (node (node (lf 120409073868939) (lf 126455917625396) (lf 120409073868939) (lf 120409073868939)) (node (lf 6778626117) (lf 8855464093750886432854) (lf 6778626117) (lf 6778626117)) (node (lf 1876069) (lf 990888685782564896) (lf 1876069) (lf 1876069)) (lf 3309863)) (node (node (lf 12416524455) (lf 139653412798566) (lf 12416524455) (lf 12416524455)) (node (lf 100949364644900102929465414) (lf 1022407285433204758) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175177901) (lf 1153035866164822072) (lf 16175177901) (lf 16175177901)) (lf 3408241)))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 1138821) (lf 1138821)) (node (lf 12550758563) (lf 1135001672419475500) (lf 12550758563) (lf 12550758563)) (node (lf 62127843434573) (lf 1022418281220735008) (lf 62127843434573) (lf 62127843434573)) (node (lf 1974385) (lf 1153035866970128452) (lf 1974385) (lf 1974385))) (node (node (lf 13624270987) (lf 1008905281503756340) (lf 13624270987) (lf 13624270987)) (node (lf 3557187605) (lf 837769591349788726) (lf 3557187605) (lf 3557187605)) (node (lf 8191327264458147414166) (lf 1022435876628267088) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16577650871)) (node (node (lf 10256632912558071889926) (lf 1080983766396960858) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1126002723126591642) (lf 1144027563506122828) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1144037465621479630) (lf 7231862348601457147924) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3178761)) (node (node (lf 1297089471455625232) (lf 125356808634426) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1646665) (lf 9372081019704308629600) (lf 1646665) (lf 1646665)) (node (lf 1876169) (lf 1153043561135718432) (lf 1876169) (lf 1876169)) (lf 3408207))) (node (node (node (lf 172037) (lf 1105996) (lf 172037) (lf 172037)) (node (lf 8707655931444491223180) (lf 9371981911925203976236) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1008921229322158224) (lf 140752723410980) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 974965) (lf 1153043564356943952) (lf 974965) (lf 974965))) (node (node (lf 13892722831) (lf 1080963975187660854) (lf 13892722831) (lf 13892722831)) (node (lf 1499191) (lf 8265123229802647207990) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 140752723886174) (lf 1794139) (lf 1794139)) (lf 1024123)) (node (node (lf 5972893719) (lf 1135033558995271782) (lf 5972893719) (lf 5972893719)) (node (lf 8523341879) (lf 8043744299713359953998) (lf 8523341879) (lf 8523341879)) (node (lf 123710025179297) (lf 1153009475603660822) (lf 123710025179297) (lf 123710025179297)) (lf 3178773)) (node (node (lf 88255274414891845003001860) (lf 125358150811726) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1777865) (lf 124809334849548) (lf 1777865) (lf 1777865)) (node (lf 1958125) (lf 999920074696146982) (lf 1958125) (lf 1958125)) (lf 3277145))) (node (node (node (lf 335879) (lf 16912449541) (lf 335879) (lf 335879)) (node (lf 1071961176731369638) (lf 981883680853688372) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 7852466245) (lf 140749300523056) (lf 7852466245) (lf 7852466245)) (lf 1859795)) (node (node (lf 11879456911) (lf 1135009369739460666) (lf 11879456911) (lf 11879456911)) (node (lf 105015642841239) (lf 8043708259921224646714) (lf 105015642841239) (lf 105015642841239)) (node (lf 9224362949183415074970) (lf 1153025967607234572) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 2089087)) (node (node (lf 14564139161) (lf 125355869110316) (lf 14564139161) (lf 14564139161)) (node (lf 1441185969377509408) (lf 9372026966613175435342) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 9445746397716005191840) (lf 140752253534230) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3178785)) (node (node (lf 15503515811) (lf 139652607492186) (lf 15503515811) (lf 15503515811)) (node (lf 12249124497688531386436) (lf 1022407285298987028) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7584194661) (lf 1153040263674527792) (lf 7584194661) (lf 7584194661)) (lf 3424613))) (node (node (node (lf 1646737) (lf 963864887317676076) (lf 1646737) (lf 1646737)) (node (lf 3691421747) (lf 8265123228703135580212) (lf 3691421747) (lf 3691421747)) (node (lf 119311441748167) (lf 140752723623998) (lf 119311441748167) (lf 119311441748167)) (lf 2023543)) (node (node (lf 10403094675) (lf 1026933973798649934) (lf 10403094675) (lf 10403094675)) (node (lf 12416639157) (lf 9371927876426256826426) (lf 12416639157) (lf 12416639157)) (node (lf 69825364451407) (lf 1153022669206519822) (lf 69825364451407) (lf 69825364451407)) (lf 141304359002353)) (node (node (lf 14832378011) (lf 102266795671606) (lf 14832378011) (lf 14832378011)) (node (lf 1026930679425286276) (lf 9372081014206750490710) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906676901) (lf 990893083829141536) (lf 15906676901) (lf 15906676901)) (lf 3309881)) (node (node (lf 1384613) (lf 6862999537914772619308) (lf 1384613) (lf 1384613)) (node (lf 114912858300559) (lf 1022421579084578838) (lf 114912858300559) (lf 114912858300559)) (node (lf 1957999) (lf 140752253812792) (lf 1957999) (lf 1957999)) (lf 3506545)))) (node (node (node (node (lf 1138823) (lf 3506559) (lf 1138823) (lf 1138823)) (node (lf 3288703013) (lf 9298086849239174463532) (lf 3288703013) (lf 3288703013)) (node (lf 101553310987325458780586000) (lf 1022431475360464928) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1657386792661942320) (lf 8191291226307494019142) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1155085) (lf 1035926879402246196) (lf 1155085) (lf 1155085)) (node (lf 3557072917) (lf 8412553067204515938358) (lf 3557072917) (lf 3557072917)) (node (lf 9076798001593970114710) (lf 1022439175163199568) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2023609)) (node (node (lf 118207768879251) (lf 1026943869403299936) (lf 118207768879251) (lf 118207768879251)) (node (lf 1024059) (lf 1080983764853276748) (lf 1024059) (lf 1024059)) (node (lf 53332690018385) (lf 7674674278363839266836) (lf 53332690018385) (lf 53332690018385)) (lf 3293449)) (node (node (lf 2617548835) (lf 139650460008506) (lf 2617548835) (lf 2617548835)) (node (lf 5436416069) (lf 9372081028500401651824) (lf 5436416069) (lf 5436416069)) (node (lf 1080990369708572840) (lf 7674674287159932289060) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3178833))) (node (node (node (lf 1220741) (lf 14362402902) (lf 1220741) (lf 1220741)) (node (lf 12819243179) (lf 8264961099116549947444) (lf 12819243179) (lf 12819243179)) (node (lf 1080987069898621072) (lf 1022425978204897318) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2023669) (lf 140752388325470) (lf 2023669) (lf 2023669))) (node (node (lf 1140973581) (lf 102259682131973) (lf 1140973581) (lf 1140973581)) (node (lf 34638307581975) (lf 9298167919530025418806) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765696388194831515674) (lf 6051252709085342334988) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 2072827)) (node (node (lf 3825475609) (lf 1144046255808168048) (lf 3825475609) (lf 3825475609)) (node (lf 17114325175) (lf 8265123242996786741326) (lf 17114325175) (lf 17114325175)) (node (lf 123709890961617) (lf 8191210135125922136086) (lf 123709890961617) (lf 123709890961617)) (lf 3293461)) (node (node (lf 125906229436579) (lf 139651802185806) (lf 125906229436579) (lf 125906229436579)) (node (lf 6107553867) (lf 1022398488803180558) (lf 6107553867) (lf 6107553867)) (node (lf 1941675) (lf 8191183127821809025072) (lf 1941675) (lf 1941675)) (lf 3440987))) (node (node (node (lf 598057) (lf 17046741118) (lf 598057) (lf 598057)) (node (lf 1071961176328683662) (lf 1135006070465986612) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1531287650483863572) (lf 1022425979412856888) (lf 1531287650483863572) (lf 1531287650483863572)) (lf 8389566565)) (node (node (lf 14026940557) (lf 117656804573260) (lf 14026940557) (lf 14026940557)) (node (lf 135801968320663) (lf 9371873833230728282170) (lf 135801968320663) (lf 135801968320663)) (node (lf 16980353243) (lf 1153040261258608652) (lf 16980353243) (lf 16980353243)) (lf 14093884496544365527102)) (node (node (lf 1270046982567772170) (lf 139649520484396) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 13624713411) (lf 8855419057754612645974) (lf 13624713411) (lf 13624713411)) (node (lf 1859683) (lf 1153025968546758682) (lf 1859683) (lf 1859683)) (lf 3326241)) (node (node (lf 1384489) (lf 138553498501216) (lf 1384489) (lf 1384489)) (node (lf 12249124497688531337228) (lf 1022424877485293588) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8389501029) (lf 7674701319752812838968) (lf 8389501029) (lf 8389501029)) (lf 3424615))) (node (node (node (lf 7379454317793767374980) (lf 1008900883591462956) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3959873587) (lf 8412724202890844700724) (lf 3959873587) (lf 3959873587)) (node (lf 122610110881943) (lf 1022435875822960708) (lf 122610110881943) (lf 122610110881943)) (lf 7986798679)) (node (node (lf 12013723795) (lf 1144027564110495822) (lf 12013723795) (lf 12013723795)) (node (lf 12416622745) (lf 9371954898024021098554) (lf 12416622745) (lf 12416622745)) (node (lf 123710025195727) (lf 1153030365788028942) (lf 123710025195727) (lf 123710025195727)) (lf 17249050865)) (node (node (lf 10805747853) (lf 119858981978166) (lf 10805747853) (lf 10805747853)) (node (lf 1630279) (lf 9371954915616207143002) (lf 1630279) (lf 1630279)) (node (lf 13208400242012121219142) (lf 990896382364074016) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3522881)) (node (node (lf 1400875) (lf 9371756731943835041836) (lf 1400875) (lf 1400875)) (node (lf 122609439695047) (lf 1022435872735952918) (lf 122609439695047) (lf 122609439695047)) (node (lf 8523735143) (lf 990900782423916606) (lf 8523735143) (lf 8523735143)) (lf 3506547))))) (node (node (node (node (node (lf 155655) (lf 3375485) (lf 155655) (lf 155655)) (node (lf 1417387) (lf 8412553061706957799468) (lf 1417387) (lf 1417387)) (node (lf 8191291231262545068174) (lf 1022424877887946778) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1974511) (lf 8191327250706466537534) (lf 1974511) (lf 1974511))) (node (node (lf 2885804043) (lf 1135001673158066220) (lf 2885804043) (lf 2885804043)) (node (lf 12550856883) (lf 8855464075059188760628) (lf 12550856883) (lf 12550856883)) (node (lf 122609976631447) (lf 1022431477910601798) (lf 122609976631447) (lf 122609976631447)) (lf 2023639)) (node (node (lf 1220629) (lf 1080981567373705302) (lf 1220629) (lf 1220629)) (node (lf 32439015923739) (lf 9372026955618059157562) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610245099727) (lf 1153040261392826382) (lf 122610245099727) (lf 122610245099727)) (lf 3195139)) (node (node (lf 990879889287708812) (lf 138550679928886) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 118211393167559) (lf 9372026973210245202010) (lf 118211393167559) (lf 118211393167559)) (node (lf 9076870067985174806694) (lf 8191291205416773091360) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3227975))) (node (node (node (lf 1335435) (lf 11543830572) (lf 1335435) (lf 1335435)) (node (lf 95119232770189) (lf 8265123224305089069100) (lf 95119232770189) (lf 95119232770189)) (node (lf 132505178595529) (lf 1022413883442593828) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175177905) (lf 140752253927494) (lf 16175177905) (lf 16175177905))) (node (node (lf 95117487743115) (lf 1144013270325116980) (lf 95117487743115) (lf 95117487743115)) (node (lf 134702591025301) (lf 1026920777310109750) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101272279) (lf 124809335472216) (lf 15101272279) (lf 15101272279)) (lf 2007225)) (node (node (lf 7896026202252887867526) (lf 1144037459110920199) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1024053) (lf 1144037459110920268) (lf 1024053) (lf 1024053)) (node (lf 1585320401457315872) (lf 990906277163565076) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3260685)) (node (node (lf 12013854883) (lf 15301640268) (lf 12013854883) (lf 12013854883)) (node (lf 14564270279) (lf 1022413881831981068) (lf 14564270279) (lf 14564270279)) (node (lf 1007727) (lf 1153035864822644772) (lf 1007727) (lf 1007727)) (lf 3375445))) (node (node (node (lf 188423) (lf 15301910628) (lf 188423) (lf 188423)) (node (lf 16040583345) (lf 7896044232040197341236) (lf 16040583345) (lf 16040583345)) (node (lf 6107586627) (lf 1022418282294476848) (lf 6107586627) (lf 6107586627)) (lf 2056439)) (node (node (lf 3288473613) (lf 981886982274367546) (lf 3288473613) (lf 3288473613)) (node (lf 101717107957911) (lf 927843783054819386) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733439131) (lf 7010555458514021908492) (lf 121510733439131) (lf 121510733439131)) (lf 1711436586065756268)) (node (node (lf 12416393367) (lf 100067101294636) (lf 12416393367) (lf 12416393367)) (node (lf 4228325425) (lf 9371927887421373104206) (lf 4228325425) (lf 4228325425)) (node (lf 141302345474209) (lf 1153030366324899862) (lf 141302345474209) (lf 141302345474209)) (lf 3277079)) (node (node (lf 8412526037914533249156) (lf 138552827412566) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13893197963) (lf 1022431474152505358) (lf 13893197963) (lf 13893197963)) (node (lf 1859787) (lf 990899681972748336) (lf 1859787) (lf 1859787)) (lf 3375457))) (node (node (node (lf 1646727) (lf 819749699107340332) (lf 1646727) (lf 1646727)) (node (lf 16174686381) (lf 8855364995867386429492) (lf 16174686381) (lf 16174686381)) (node (lf 48934106488855) (lf 140754334187576) (lf 48934106488855) (lf 48934106488855)) (lf 958517)) (node (node (lf 1204243) (lf 131950455947340) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651826838) (lf 8855401027962940342330) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332690034767) (lf 1153003977508569102) (lf 53332690034767) (lf 53332690034767)) (lf 140203773386943)) (node (node (lf 14698111115) (lf 119858847760436) (lf 14698111115) (lf 14698111115)) (node (lf 8338874188302428700867) (lf 9298167937122211463254) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892579) (lf 990883188224344096) (lf 1892579) (lf 1892579)) (lf 3309861)) (node (node (lf 3825606697) (lf 139653278580836) (lf 3825606697) (lf 3825606697)) (node (lf 52232238784527) (lf 140752723279892) (lf 52232238784527) (lf 52232238784527)) (node (lf 7315497005) (lf 1153030368606601272) (lf 7315497005) (lf 7315497005)) (lf 3506539)))) (node (node (node (node (lf 548875) (lf 3473789) (lf 548875) (lf 548875)) (node (lf 1400995) (lf 1008900880974053420) (lf 1400995) (lf 1400995)) (node (lf 8781650092016033906830) (lf 1022407286104293408) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114718415) (lf 1153043563148984382) (lf 17114718415) (lf 17114718415))) (node (node (lf 11476770955) (lf 98965106819124) (lf 11476770955) (lf 11476770955)) (node (lf 12550824083) (lf 9371981916323250487348) (lf 12550824083) (lf 12550824083)) (node (lf 135804653068439) (lf 140752723689542) (lf 135804653068439) (lf 135804653068439)) (lf 17114783927)) (node (node (lf 12147957909) (lf 1026940570734198874) (lf 12147957909) (lf 12147957909)) (node (lf 1126004372998078634) (lf 1026933971449659468) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9371954918371161194702) (lf 990879888884105236) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3514795)) (node (node (lf 120957017686156) (lf 117660227125306) (lf 120957017686156) (lf 120957017686156)) (node (lf 8486430125394151096454) (lf 9298194964217533874272) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892553) (lf 1153040262600785952) (lf 1892553) (lf 1892553)) (lf 3391821))) (node (node (node (lf 1597603) (lf 12483338298) (lf 1597603) (lf 1597603)) (node (lf 130303739076749) (lf 9371954890327439704108) (lf 130303739076749) (lf 130303739076749)) (node (lf 132506252353737) (lf 1022431475628900388) (lf 132506252353737) (lf 132506252353737)) (node (lf 16174948529) (lf 1153040265822011472) (lf 16174948529) (lf 16174948529))) (node (node (lf 1171471) (lf 927841587856785462) (lf 1171471) (lf 1171471)) (node (lf 9002839869819446395028) (lf 8412679167994082541622) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101272265) (lf 124809469722718) (lf 15101272265) (lf 15101272265)) (lf 1777849)) (node (node (lf 1677910037) (lf 1135032459483644004) (lf 1677910037) (lf 1677910037)) (node (lf 1564735) (lf 1135039055815114828) (lf 1564735) (lf 1564735)) (node (lf 141302345490653) (lf 999920073488187412) (lf 141302345490653) (lf 141302345490653)) (lf 3211535)) (node (node (lf 55528894308389) (lf 117661569302606) (lf 55528894308389) (lf 55528894308389)) (node (lf 1646789) (lf 1022425976460066828) (lf 1646789) (lf 1646789)) (node (lf 1007659) (lf 1153030367398641702) (lf 1007659) (lf 1007659)) (lf 3424599))) (node (node (node (lf 1237127) (lf 15436144742) (lf 1237127) (lf 1237127)) (node (lf 12819161231) (lf 9297996781644673400884) (lf 12819161231) (lf 12819161231)) (node (lf 14698569923) (lf 124809335144496) (lf 14698569923) (lf 14698569923)) (lf 2056419)) (node (node (lf 5436219409) (lf 1080966174076698682) (lf 5436219409) (lf 5436219409)) (node (lf 101717107859607) (lf 1080966172667117626) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029675210) (lf 990893082486964236) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1153060609606975708)) (node (node (lf 14563877013) (lf 117659287601196) (lf 14563877013) (lf 14563877013)) (node (lf 466977) (lf 9371972923417646891086) (lf 466977) (lf 466977)) (node (lf 141302345375905) (lf 990910675344359446) (lf 141302345375905) (lf 141302345375905)) (lf 3195163)) (node (node (lf 10846928731713944436742) (lf 126458467762266) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 44535388921925) (lf 140752723230734) (lf 44535388921925) (lf 44535388921925)) (node (lf 1663147) (lf 8191291214212866113584) (lf 1663147) (lf 1663147)) (lf 3514795))) (node (node (node (lf 1646725) (lf 927836090164428844) (lf 1646725) (lf 1646725)) (node (lf 132503030833297) (lf 8855401024664405458996) (lf 132503030833297) (lf 132503030833297)) (node (lf 103367511432038939215151174) (lf 138003474792510) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16980549861)) (node (node (lf 3422773267) (lf 963883579015348302) (lf 3422773267) (lf 3422773267)) (node (lf 31339772813353) (lf 8412697184591615311930) (lf 31339772813353) (lf 31339772813353)) (node (lf 69825498701903) (lf 8191147080333092323342) (lf 69825498701903) (lf 69825498701903)) (lf 9445881521099197104318)) (node (node (lf 981886983751221386) (lf 131953475846196) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 97926681079912863791333380) (lf 9371972927815693402198) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13134604257418382426180) (lf 8191147090228696973344) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3244331)) (node (node (lf 1384615) (lf 138554572243056) (lf 1384615) (lf 1384615)) (node (lf 100949364644900102929465358) (lf 1022408384944848918) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980484325) (lf 990910677626060856) (lf 16980484325) (lf 16980484325)) (lf 3441009)))) (node (node (node (node (lf 1204357) (lf 3408255) (lf 1204357) (lf 1204357)) (node (lf 12550758539) (lf 1144008871808434220) (lf 12550758539) (lf 12550758539)) (node (lf 62128917192783) (lf 1022421579755667488) (lf 62128917192783) (lf 62128917192783)) (node (lf 1657386792662171728) (lf 1153040265016705092) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 11476885643) (lf 1008905281637974068) (lf 11476885643) (lf 11476885643)) (node (lf 3825639461) (lf 7600896327959819272246) (lf 3825639461) (lf 3825639461)) (node (lf 9076798002144061571222) (lf 972891876976427088) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2105591)) (node (node (lf 10256777027746147745798) (lf 1135026961925505114) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9224227823600260169882) (lf 1135024762163740748) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1144037465621446862) (lf 7674584206371291693076) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3211529)) (node (node (lf 15100813465) (lf 126456320278586) (lf 15100813465) (lf 15100813465)) (node (lf 4899528773) (lf 9298194966416557129828) (lf 4899528773) (lf 4899528773)) (node (lf 1876137) (lf 7010555471708161441828) (lf 1876137) (lf 1876137)) (lf 3440975))) (node (node (node (lf 303109) (lf 13825515598) (lf 303109) (lf 303109)) (node (lf 1062946280693907596) (lf 9372080991117006307372) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1080978823360086160) (lf 1022418281623388198) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 958547) (lf 999920078051590232) (lf 958547) (lf 958547))) (node (node (lf 13892706443) (lf 1135007170581987382) (lf 13892706443) (lf 13892706443)) (node (lf 34638441930803) (lf 8412697182392592056374) (lf 34638441930803) (lf 34638441930803)) (node (lf 12765696389844703002698) (lf 140754334498910) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 1040507)) (node (node (lf 2214797333) (lf 1144040758250029158) (lf 2214797333) (lf 2214797333)) (node (lf 69823216705591) (lf 8265105228598277226574) (lf 69823216705591) (lf 69823216705591)) (node (lf 141302345490641) (lf 1153018271696814102) (lf 141302345490641) (lf 141302345490641)) (lf 3195157)) (node (node (lf 99517145063587) (lf 126457662455886) (lf 99517145063587) (lf 99517145063587)) (node (lf 1663051) (lf 1022439170599796748) (lf 1663051) (lf 1663051)) (node (lf 1941731) (lf 140752253665318) (lf 1941731) (lf 1941731)) (lf 3342681))) (node (node (node (lf 204817) (lf 16912523388) (lf 204817) (lf 204817)) (node (lf 1071953479747289230) (lf 1008905279020564532) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 5973254165) (lf 140754334122032) (lf 5973254165) (lf 5973254165)) (lf 1859763)) (node (node (lf 14026940559) (lf 1144016568860000314) (lf 14026940559) (lf 14026940559)) (node (lf 100617327796375) (lf 8265069188806141919290) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956382669815962) (lf 1153030365653811212) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 14093884496544902529118)) (node (node (lf 1269787) (lf 126455380754476) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 9372081009808703979598) (lf 4765294659) (lf 4765294659)) (node (lf 9445746397716005126304) (lf 1153043560464629782) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3211553)) (node (node (lf 127005875298467) (lf 125359358771296) (lf 127005875298467) (lf 127005875298467)) (node (lf 12248998395249496195084) (lf 1022413882368851988) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8389533805) (lf 999920075367235632) (lf 8389533805) (lf 8389533805)) (lf 3457381))) (node (node (node (lf 1384601) (lf 981879285692973100) (lf 1384601) (lf 1384601)) (node (lf 3959857203) (lf 8412697181293080428596) (lf 3959857203) (lf 3959857203)) (node (lf 119311441748119) (lf 140754334236734) (lf 119311441748119) (lf 119311441748119)) (lf 8523800679)) (node (node (lf 12013707411) (lf 1035941173053407310) (lf 12013707411) (lf 12013707411)) (node (lf 12416639145) (lf 8412724206189379584058) (lf 12416639145) (lf 12416639145)) (node (lf 69825364418639) (lf 990896381156114446) (lf 69825364418639) (lf 69825364418639)) (lf 17249067249)) (node (node (lf 10403094669) (lf 12214435894) (lf 10403094669) (lf 10403094669)) (node (lf 1026930679425286276) (lf 8412724223781565628506) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15369543845) (lf 8191183119025716002848) (lf 15369543845) (lf 15369543845)) (lf 3391803)) (node (node (lf 12416589993) (lf 810742496027377708) (lf 12416589993) (lf 12416589993)) (node (lf 122609573945543) (lf 1022424877619511318) (lf 122609573945543) (lf 122609573945543)) (node (lf 7584211047) (lf 1153043562746331192) (lf 7584211047) (lf 7584211047)) (lf 3359091)))) (node (node (node (node (lf 1204359) (lf 3539327) (lf 1204359) (lf 1204359)) (node (lf 26941055082509) (lf 9371873825534146887724) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553901283135817486237712) (lf 1022435873407041568) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1657386792527724592) (lf 1153035867104346182) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 9887652990688889487364) (lf 1080962875541815348) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 101716973740197) (lf 8855274924974350483510) (lf 101716973740197) (lf 101716973740197)) (node (lf 1777753) (lf 140751447810128) (lf 1777753) (lf 1777753)) (lf 16577667257)) (node (node (lf 118209782161559) (lf 1035951068658057312) (lf 118209782161559) (lf 118209782161559)) (node (lf 3959857197) (lf 1144034160575987788) (lf 3959857197) (lf 3959857197)) (node (lf 53332690018337) (lf 990893083023835156) (lf 53332690018337) (lf 53332690018337)) (lf 3326217)) (node (node (lf 2886000675) (lf 13825065036) (lf 2886000675) (lf 2886000675)) (node (lf 5973286981) (lf 1022395190134030348) (lf 5973286981) (lf 5973286981)) (node (lf 909421) (lf 1153025969217847332) (lf 909421) (lf 909421)) (lf 3211601))) (node (node (node (lf 1351813) (lf 14630821978) (lf 1351813) (lf 1351813)) (node (lf 11879669903) (lf 8412535051706494795828) (lf 11879669903) (lf 11879669903)) (node (lf 1728595) (lf 1022435873809694758) (lf 1728595) (lf 1728595)) (lf 2056437)) (node (node (lf 2214731791) (lf 102263507484730) (lf 2214731791) (lf 2214731791)) (node (lf 93696104730989123407855654) (lf 9371972910223507357750) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825607806998102042) (lf 990879888347234316) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 2089211)) (node (node (lf 5972959257) (lf 1144052852743716988) (lf 5972959257) (lf 5972959257)) (node (lf 139650796044470) (lf 8412697195586731589710) (lf 139650796044470) (lf 139650796044470)) (node (lf 141302345474265) (lf 1153025968278323222) (lf 141302345474265) (lf 141302345474265)) (lf 3326229)) (node (node (lf 99517413531813) (lf 119861129461846) (lf 99517413531813) (lf 99517413531813)) (node (lf 6107521091) (lf 1022405085873045518) (lf 6107521091) (lf 6107521091)) (node (lf 1958115) (lf 1153022671488221232) (lf 1958115) (lf 1958115)) (lf 3473755))) (node (node (node (lf 79791760605869320014184452) (lf 17046683655) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1450033) (lf 1144013269854945332) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 1022431476971077688) (lf 1761367) (lf 1761367)) (lf 1024117)) (node (node (lf 11879587985) (lf 123154362794060) (lf 11879587985) (lf 11879587985)) (node (lf 7010591510958326464662) (lf 8043744288718243676218) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980386013) (lf 999920072951316492) (lf 16980386013) (lf 16980386013)) (lf 115457101795695841518534718)) (node (node (lf 10404369013426299748362) (lf 100067638165556) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 14161584323) (lf 9298140915524447191126) (lf 14161584323) (lf 14161584323)) (node (lf 827491) (lf 1153029267081691162) (lf 827491) (lf 827491)) (lf 3178789)) (node (node (lf 2751782949) (lf 139653010145376) (lf 2751782949) (lf 2751782949)) (node (lf 1695823) (lf 1130511268542185492) (lf 1695823) (lf 1695823)) (node (lf 7315693645) (lf 990896383974686776) (lf 7315693645) (lf 7315693645)) (lf 3457383))) (node (node (node (lf 1138699) (lf 1026915281966759980) (lf 1138699) (lf 1138699)) (node (lf 12282405043) (lf 8486511179185817124916) (lf 12282405043) (lf 12282405043)) (node (lf 135804250415303) (lf 124809335308356) (lf 135804250415303) (lf 135804250415303)) (lf 7986798647)) (node (node (lf 14161207443) (lf 981902375571374166) (lf 14161207443) (lf 14161207443)) (node (lf 833265998702641304) (lf 8855464078357723643962) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 140202833862875) (lf 990906276760911886) (lf 140202833862875) (lf 140202833862875)) (lf 17249050849)) (node (node (lf 14832378005) (lf 123157516910646) (lf 14832378005) (lf 14832378005)) (node (lf 56630151012419) (lf 8486529214475047567450) (lf 56630151012419) (lf 56630151012419)) (node (lf 13208400242012121219110) (lf 1153025968949411872) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3490115)) (node (node (lf 3020251171) (lf 819749695282135084) (lf 3020251171) (lf 3020251171)) (node (lf 122609439694991) (lf 124809334931478) (lf 122609439694991) (lf 122609439694991)) (node (lf 7449927759) (lf 1153030369009254462) (lf 7449927759) (lf 7449927759)) (lf 3252619))))) (node (node (node (node (node (lf 286727) (lf 3391869) (lf 286727) (lf 286727)) (node (lf 11611234467) (lf 9371783753541599313964) (lf 11611234467) (lf 11611234467)) (node (lf 8781587041621250719886) (lf 1022431474957811738) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 17114718439) (lf 1153040264614051902) (lf 17114718439) (lf 17114718439))) (node (node (lf 2885902347) (lf 1144008872278605868) (lf 2885902347) (lf 2885902347)) (node (lf 12282388643) (lf 9298185932829023305780) (lf 12282388643) (lf 12282388643)) (node (lf 118211661586583) (lf 1022435875957178438) (lf 118211661586583) (lf 118211661586583)) (lf 2023607)) (node (node (lf 3556941843) (lf 1135024762902249558) (lf 3556941843) (lf 3556941843)) (node (lf 94905178124557991190806554) (lf 9372080998813587701818) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 140202699612375) (lf 999920073085534222) (lf 140202699612375) (lf 140202699612375)) (lf 3227907)) (node (node (lf 120957017735316) (lf 139650191573046) (lf 120957017735316) (lf 120957017735316)) (node (lf 118211393151171) (lf 9372081016405773746266) (lf 118211393151171) (lf 118211393151171)) (node (lf 16175128805) (lf 1153035864554209312) (lf 16175128805) (lf 16175128805)) (lf 3260743))) (node (node (node (lf 1597579) (lf 12080685108) (lf 1597579) (lf 1597579)) (node (lf 97318390243469) (lf 8855419034664868462636) (lf 97318390243469) (lf 97318390243469)) (node (lf 132506252353743) (lf 1022418281489170468) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507057660081) (lf 1153043563685855302) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 11610988683) (lf 1144013270459334708) (lf 11610988683) (lf 11610988683)) (node (lf 828761849185206420) (lf 1144014369366573110) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 123709622509721) (lf 1022439175700070488) (lf 123709622509721) (lf 123709622509721)) (lf 2105561)) (node (node (lf 963870386017198214) (lf 1144037459715145824) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1024045) (lf 1135032458745249868) (lf 1024045) (lf 1024045)) (node (lf 1585320401457250336) (lf 8191291198819703324692) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3293453)) (node (node (lf 12013887651) (lf 16107044940) (lf 12013887651) (lf 12013887651)) (node (lf 1646791) (lf 1022418279878557708) (lf 1646791) (lf 1646791)) (node (lf 909387) (lf 140752253648932) (lf 909387) (lf 909387)) (lf 3424597))) (node (node (node (lf 319495) (lf 15301927012) (lf 319495) (lf 319495)) (node (lf 16040468623) (lf 8043618184630142189620) (lf 16040468623) (lf 16040468623)) (node (lf 14698602707) (lf 1022424879364341808) (lf 14698602707) (lf 14698602707)) (lf 2023651)) (node (node (lf 5435957261) (lf 1026922978548154426) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091751) (lf 981886979388571706) (lf 105015777091751) (lf 105015777091751)) (node (lf 121510733373595) (lf 7231916387398939181068) (lf 121510733373595) (lf 121510733373595)) (lf 141304224719069)) (node (node (lf 14563877015) (lf 102266124582956) (lf 14563877015) (lf 14563877015)) (node (lf 4228325409) (lf 8412724217184495861838) (lf 4228325409) (lf 4228325409)) (node (lf 141302345441489) (lf 990906277297782806) (lf 141302345441489) (lf 141302345441489)) (lf 3293463)) (node (node (lf 8412526040113757855876) (lf 139652339056726) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14698504387) (lf 1022435872199081998) (lf 14698504387) (lf 14698504387)) (node (lf 1859755) (lf 1153029268558086192) (lf 1859755) (lf 1859755)) (lf 3408225))) (node (node (node (lf 1187973) (lf 837764097616855084) (lf 1187973) (lf 1187973)) (node (lf 16174686377) (lf 9371873829932193398836) (lf 16174686377) (lf 16174686377)) (node (lf 52232641470487) (lf 1022424880303865918) (lf 52232641470487) (lf 52232641470487)) (lf 2072821)) (node (node (lf 1543675923) (lf 138547391594572) (lf 1543675923) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 9298122885732774887482) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825498701915) (lf 1153009475066789902) (lf 69825498701915) (lf 69825498701915)) (lf 9445881521099734106334)) (node (node (lf 14698373275) (lf 123157382692916) (lf 14698373275) (lf 14698373275)) (node (lf 1613893) (lf 9371954913417183887446) (lf 1613893) (lf 1613893)) (node (lf 1859779) (lf 6789194540624220913696) (lf 1859779) (lf 1859779)) (lf 3162407)) (node (node (lf 11342766245) (lf 131956831289446) (lf 11342766245) (lf 11342766245)) (node (lf 43435743043599) (lf 140754333892628) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175177957) (lf 990906279579484216) (lf 16175177957) (lf 16175177957)) (lf 3285391)))) (node (node (node (node (lf 286739) (lf 3506557) (lf 286739) (lf 286739)) (node (lf 1532075) (lf 1035922479140929580) (lf 1532075) (lf 1532075)) (node (lf 1712209) (lf 1022408385615937568) (lf 1712209) (lf 1712209)) (node (lf 2089199) (lf 990900782826569796) (lf 2089199) (lf 2089199))) (node (node (lf 13624254603) (lf 927840488345157684) (lf 13624254603) (lf 13624254603)) (node (lf 6863008549520194945170) (lf 9372026952319524274228) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804116066455) (lf 140754334302278) (lf 135804116066455) (lf 135804116066455)) (lf 16577781975)) (node (node (lf 810731505810817156) (lf 1026940570868416602) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1126004372998078618) (lf 1080977167783411788) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1008928926708973774) (lf 8191075026037589147668) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3547567)) (node (node (lf 1318945) (lf 119859250413626) (lf 1318945) (lf 1318945)) (node (lf 8486466154191170060422) (lf 9371981940512506298464) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892521) (lf 999920074293493792) (lf 1892521) (lf 1892521)) (lf 3457357))) (node (node (node (lf 7158066364012550996100) (lf 12483354682) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 792728653582860428) (lf 9298185928430976794668) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 132506252353681) (lf 1022435873675477028) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419117745) (lf 999920077514719312) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1215980696489771014) (lf 981884783385329718) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 1098977826827436180) (lf 8486466144289054965814) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101272217) (lf 17181728988) (lf 15101272217) (lf 15101272217)) (lf 1153056760913395896)) (node (node (lf 2214797335) (lf 1144039658738401380) (lf 2214797335) (lf 2214797335)) (node (lf 4228341815) (lf 1144046255204073548) (lf 4228341815) (lf 4228341815)) (node (lf 123710025212065) (lf 140752253517844) (lf 123710025212065) (lf 123710025212065)) (lf 3244303)) (node (node (lf 55528894341157) (lf 119860592590926) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564335817) (lf 1022431474018287628) (lf 14564335817) (lf 14564335817)) (node (lf 614443) (lf 990906278371524646) (lf 614443) (lf 614443)) (lf 3178841))) (node (node (node (lf 1368199) (lf 16107217008) (lf 1368199) (lf 1368199)) (node (lf 16040583335) (lf 9371783757939645825076) (lf 16040583335) (lf 16040583335)) (node (lf 14698569875) (lf 140749300326448) (lf 14698569875) (lf 14698569875)) (lf 2056403)) (node (node (lf 9731956877) (lf 1080966174210916410) (lf 9731956877) (lf 9731956877)) (node (lf 135802102669463) (lf 1135009369000869946) (lf 135802102669463) (lf 135802102669463)) (node (lf 9224371956933029675162) (lf 1153022669072302092) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1153060609606910172)) (node (node (lf 12416458905) (lf 119858310889516) (lf 12416458905) (lf 12416458905)) (node (lf 401441) (lf 9298194954321929224270) (lf 401441) (lf 401441)) (node (lf 9445746397716005191888) (lf 1153040261929697302) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3244315)) (node (node (lf 10847144912192639614982) (lf 131956025983066) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 59928820162629) (lf 140754333843470) (lf 59928820162629) (lf 59928820162629)) (node (lf 9224444023323630321834) (lf 1153035865627951152) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3375461))) (node (node (node (lf 1253521) (lf 927836090298646572) (lf 1253521) (lf 1253521)) (node (lf 1080961228892078224) (lf 9298122882434240004148) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 103367511432038939215151126) (lf 1022439173955239998) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16980549813)) (node (node (lf 5570256915) (lf 981897977524863054) (lf 5570256915) (lf 5570256915)) (node (lf 11511025036863824265240) (lf 8855419042361449857082) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 52232909938767) (lf 1153018271159943182) (lf 52232909938767) (lf 52232909938767)) (lf 9408965512754617893054)) (node (node (lf 10805797013) (lf 138550545711156) (lf 10805797013) (lf 10805797013)) (node (lf 125907571876035) (lf 8855473100950141190230) (lf 125907571876035) (lf 125907571876035)) (node (lf 13134604257418382426148) (lf 1153018272367902752) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3424567)) (node (node (lf 11879653541) (lf 139654083887216) (lf 11879653541) (lf 11879653541)) (node (lf 114912858300615) (lf 1022413882503069718) (lf 114912858300615) (lf 114912858300615)) (node (lf 15906676909) (lf 8191327247407931654200) (lf 15906676909) (lf 15906676909)) (lf 3457393)))) (node (node (node (node (lf 1335429) (lf 3441023) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 8265069181109560524844) (lf 1417261) (lf 1417261)) (node (lf 62128917192781) (lf 1022424878290599968) (lf 62128917192781) (lf 62128917192781)) (node (lf 1657386792662171696) (lf 140752253911108) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 13624369291) (lf 1026919680013271092) (lf 13624369291) (lf 13624369291)) (node (lf 3825639445) (lf 8043618185729653817398) (lf 3825639445) (lf 3825639445)) (node (lf 9076770979996205891734) (lf 124809335406672) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 17249001657)) (node (node (lf 84023517546404981246148614) (lf 1144034161046044762) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 483381) (lf 1008926169741606988) (lf 483381) (lf 483381)) (node (lf 1144036915530088654) (lf 990888684977258516) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3227913)) (node (node (lf 15100813457) (lf 131953878499386) (lf 15100813457) (lf 15100813457)) (node (lf 5436416071) (lf 9371981942711529554020) (lf 5436416071) (lf 5436416071)) (node (lf 1974473) (lf 8191147092427720228900) (lf 1974473) (lf 1974473)) (lf 3457359))) (node (node (node (lf 565253) (lf 13825531982) (lf 565253) (lf 565253)) (node (lf 1062944631225090188) (lf 819754093328646196) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1080987069898670224) (lf 1022421580158320678) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 974931) (lf 140752254074968) (lf 974931) (lf 974931))) (node (node (lf 927820697673220230) (lf 1135007170716205110) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 34638441930791) (lf 8486484158687564480566) (lf 34638441930791) (lf 34638441930791)) (node (lf 12765696389844703002650) (lf 1152999579327774732) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 1007707)) (node (node (lf 3825410069) (lf 1135039056419192944) (lf 3825410069) (lf 3825410069)) (node (lf 12819325111) (lf 9298122896727891165262) (lf 12819325111) (lf 12819325111)) (node (lf 123710025113761) (lf 990893083158052886) (lf 123710025113761) (lf 123710025113761)) (lf 3227925)) (node (node (lf 99517413499043) (lf 131955220676686) (lf 99517413499043) (lf 99517413499043)) (node (lf 5302231115) (lf 140752723214348) (lf 5302231115) (lf 5302231115)) (node (lf 2056429) (lf 7674674293757002055728) (lf 2056429) (lf 2056429)) (lf 3359067))) (node (node (node (lf 335889) (lf 16912449543) (lf 335889) (lf 335889)) (node (lf 1071961176731369614) (lf 1026919677798481972) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1531287650886631492) (lf 1022421581366280248) (lf 1531287650886631492) (lf 1531287650886631492)) (lf 1728691)) (node (node (lf 10805715085) (lf 1144016568994218042) (lf 10805715085) (lf 10805715085)) (node (lf 105015642742935) (lf 8855364999165921312826) (lf 105015642742935) (lf 105015642742935)) (node (lf 139103322218715) (lf 8191291194421656813580) (lf 139103322218715) (lf 139103322218715)) (lf 14093884496544902529086)) (node (node (lf 50031738707987) (lf 131952938975276) (lf 50031738707987) (lf 50031738707987)) (node (lf 97322144410151951708749891) (lf 8265123247394833252438) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 9445746397715736690848) (lf 1153018271965249562) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3244321)) (node (node (lf 15503646887) (lf 126458870415456) (lf 15503646887) (lf 15503646887)) (node (lf 12249124497688531386380) (lf 1022418280415428628) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7584194637) (lf 140752253747248) (lf 7584194637) (lf 7584194637)) (lf 3506533))) (node (node (node (lf 1646745) (lf 981879285827190828) (lf 1646745) (lf 1646745)) (node (lf 3557187619) (lf 8855419039062914973748) (lf 3557187619) (lf 3557187619)) (node (lf 122610110881991) (lf 1022425980218163268) (lf 122610110881991) (lf 122610110881991)) (lf 8523800663)) (node (node (lf 14161191059) (lf 1080977169327194190) (lf 14161191059) (lf 14161191059)) (node (lf 12416639129) (lf 8855446063959214129210) (lf 12416639129) (lf 12416639129)) (node (lf 12913288357932668993614) (lf 1153029266276384782) (lf 12913288357932668993614) (lf 12913288357932668993614)) (lf 17249067233)) (node (node (lf 14832328853) (lf 113261912113206) (lf 14832328853) (lf 14832328853)) (node (lf 125357547602052) (lf 8855446081551400173658) (lf 125357547602052) (lf 125357547602052)) (node (lf 9003074083391570215076) (lf 1153022670414479392) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3309885)) (node (node (lf 1450153) (lf 8043591158634331406380) (lf 1450153) (lf 1450153)) (node (lf 114912858267791) (lf 1022425977131155478) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523751535) (lf 990899682912272446) (lf 8523751535) (lf 8523751535)) (lf 3391859)))) (node (node (node (node (lf 1335431) (lf 1105925) (lf 1335431) (lf 1335431)) (node (lf 3288702989) (lf 8043744281021662281772) (lf 3288702989) (lf 3288702989)) (node (lf 101553901350691461298454544) (lf 124809335013408) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175194321) (lf 990910678565584966) (lf 16175194321) (lf 16175194321))) (node (node (lf 9887797105876965343236) (lf 1080962875676033076) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 101716973740181) (lf 9297996782744185028662) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510288983) (lf 140752723771472) (lf 6510288983) (lf 6510288983)) (lf 2105589)) (node (node (lf 118209782145171) (lf 1080987064931844192) (lf 118209782145171) (lf 118209782145171)) (node (lf 8389091381) (lf 1026943867054456908) (lf 8389091381) (lf 8389091381)) (node (lf 53332689952801) (lf 1153025968144105492) (lf 53332689952801) (lf 53332689952801)) (lf 3178765)) (node (node (lf 3422904355) (lf 14362001484) (lf 3422904355) (lf 3422904355)) (node (lf 5973352521) (lf 1022398488668962828) (lf 5973352521) (lf 5973352521)) (node (lf 893027) (lf 990899681167441956) (lf 893027) (lf 893027)) (lf 3244369))) (node (node (node (lf 1613957) (lf 14630838362) (lf 1613957) (lf 1613957)) (node (lf 12819243175) (lf 8855256909476329340980) (lf 12819243175) (lf 12819243175)) (node (lf 712787) (lf 124809335062566) (lf 712787) (lf 712787)) (lf 2007267)) (node (node (lf 3288473615) (lf 102259682131975) (lf 3288473615) (lf 3288473615)) (node (lf 93696104730989123407855638) (lf 9371981917422762115126) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122610379350227) (lf 7010501415318493364236) (lf 122610379350227) (lf 122610379350227)) (lf 2056411)) (node (node (lf 5973155865) (lf 1144052852273938439) (lf 5973155865) (lf 5973155865)) (node (lf 516153) (lf 8486484171881704013902) (lf 516153) (lf 516153)) (node (lf 123709890961569) (lf 1153029266813255702) (lf 123709890961569) (lf 123709890961569)) (lf 3162391)) (node (node (lf 125906229502117) (lf 123159664394326) (lf 125906229502117) (lf 125906229502117)) (node (lf 6107521035) (lf 1022413881966198798) (lf 6107521035) (lf 6107521035)) (node (lf 2056431) (lf 990896383437815856) (lf 2056431) (lf 2056431)) (lf 3490139))) (node (node (node (lf 1187975) (lf 17046757502) (lf 1187975) (lf 1187975)) (node (lf 7583703085) (lf 7896134304032744914996) (lf 7583703085) (lf 7583703085)) (node (lf 52232775721031) (lf 1022435875017654328) (lf 52232775721031) (lf 52232775721031)) (lf 8389566517)) (node (node (lf 14027071633) (lf 125353386082380) (lf 14027071633) (lf 14027071633)) (node (lf 9076653869361651925158) (lf 8265105217603160948794) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138553499295962) (lf 140752253452300) (lf 138553499295962) (lf 138553499295962)) (lf 141304358887615)) (node (node (lf 12550627475) (lf 102266661453876) (lf 12550627475) (lf 12550627475)) (node (lf 13624729795) (lf 9371927891819419615318) (lf 13624729795) (lf 13624729795)) (node (lf 843875) (lf 1153030366593335322) (lf 843875) (lf 843875)) (lf 3195173)) (node (node (lf 3288670247) (lf 126459138850916) (lf 3288670247) (lf 3288670247)) (node (lf 52232238784583) (lf 1022431474555158548) (lf 52232238784583) (lf 52232238784583)) (node (lf 7315693613) (lf 8191210153817619808312) (lf 7315693613) (lf 7315693613)) (lf 3359083))) (node (node (node (lf 1006739467) (lf 1035922481221517356) (lf 1006739467) (lf 1006739467)) (node (lf 12550840499) (lf 8855446060660679245876) (lf 12550840499) (lf 12550840499)) (node (lf 119311441649815) (lf 1022439174357893188) (lf 119311441649815) (lf 119311441649815)) (lf 7986667575)) (node (node (lf 12013756563) (lf 1008923973335646294) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 9298185936127558189114) (lf 1531963) (lf 1531963)) (node (lf 123710025162959) (lf 8191291195521168441358) (lf 123710025162959) (lf 123710025162959)) (lf 141304224686305)) (node (node (lf 14832377997) (lf 125356540198966) (lf 14832377997) (lf 14832377997)) (node (lf 56630687948871) (lf 8855464095949909688410) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214782563297027211302) (lf 990899680899006496) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3342661)) (node (node (lf 3959791659) (lf 9371765739143089799212) (lf 3959791659) (lf 3959791659)) (node (lf 122609439662223) (lf 1022439171270885398) (lf 122609439662223) (lf 122609439662223)) (node (lf 8523735119) (lf 990906279982137406) (lf 8523735119) (lf 8523735119)) (lf 3449251))))) (node (node (node (node (node (lf 155659) (lf 3416479) (lf 155659) (lf 155659)) (node (lf 12550774955) (lf 927836086473424940) (lf 12550774955) (lf 12550774955)) (node (lf 8781650092566125297806) (lf 1022435873004388378) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040911055) (lf 999920076306759742) (lf 16040911055) (lf 16040911055))) (node (node (lf 9597722763) (lf 1144008872412823596) (lf 9597722763) (lf 9597722763)) (node (lf 12282388627) (lf 9371972909123995729972) (lf 12282388627) (lf 12282388627)) (node (lf 135804653068487) (lf 124809335324742) (lf 135804653068487) (lf 135804653068487)) (lf 17114783975)) (node (node (lf 10182836929063844724740) (lf 1144031962157006934) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 105015911276699) (lf 981897974504865868) (lf 105015911276699) (lf 105015911276699)) (node (lf 140202699612367) (lf 140752253468686) (lf 140202699612367) (lf 140202699612367)) (lf 3260675)) (node (node (lf 120957017735308) (lf 12482871354) (lf 120957017735308) (lf 120957017735308)) (node (lf 127008023109831) (lf 8855464099248444571744) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892581) (lf 990910676015448096) (lf 1892581) (lf 1892581)) (lf 3342663))) (node (node (node (lf 1335443) (lf 12080701492) (lf 1335443) (lf 1335443)) (node (lf 130304007577765) (lf 9371927868729675431980) (lf 130304007577765) (lf 130304007577765)) (node (lf 123709085573265) (lf 1022424878559035428) (lf 123709085573265) (lf 123709085573265)) (node (lf 17248952529) (lf 990910679236673616) (lf 17248952529) (lf 17248952529))) (node (node (lf 11611021453) (lf 837769595174993974) (lf 11611021453) (lf 11611021453)) (node (lf 1098979476296319140) (lf 8265069186607118663734) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14564384969) (lf 140752723837016) (lf 14564384969) (lf 14564384969)) (lf 2105529)) (node (node (lf 963870385950048390) (lf 1035953267681312868) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8389042221) (lf 1144039658134208588) (lf 8389042221) (lf 8389042221)) (node (lf 123710025212121) (lf 1153035863748902932) (lf 123710025212121) (lf 123710025212121)) (lf 3326221)) (node (node (lf 8338730055520019054755) (lf 16912449612) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027399365) (lf 1022424876948422668) (lf 14027399365) (lf 14027399365)) (node (lf 811083) (lf 8191210143922015158310) (lf 811083) (lf 811083)) (lf 3473749))) (node (node (node (lf 581639) (lf 15436128358) (lf 581639) (lf 581639)) (node (lf 12819194023) (lf 8264979113515059462196) (lf 12819194023) (lf 12819194023)) (node (lf 14430134467) (lf 1022431476434206768) (lf 14430134467) (lf 14430134467)) (lf 2023635)) (node (node (lf 3288604689) (lf 1026922978682372154) (lf 3288604689) (lf 3288604689)) (node (lf 105015777091735) (lf 1008908577555447866) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610245066907) (lf 8191147079233580695564) (lf 122610245066907) (lf 122610245066907)) (lf 9445872513900345131228)) (node (node (lf 10805780629) (lf 11543347244) (lf 10805780629) (lf 10805780629)) (node (lf 4228259873) (lf 9298167932724164952142) (lf 4228259873) (lf 4228259873)) (node (lf 123709622460577) (lf 8191291199919214952470) (lf 123709622460577) (lf 123709622460577)) (lf 3326231)) (node (node (lf 1368103) (lf 123159932829786) (lf 1368103) (lf 1368103)) (node (lf 14698504331) (lf 124809334865934) (lf 14698504331) (lf 14698504331)) (node (lf 2056395) (lf 8191246178216592326704) (lf 2056395) (lf 2056395)) (lf 3473761))) (node (node (node (lf 1253509) (lf 837764097751072812) (lf 1253509) (lf 1253509)) (node (lf 16174686353) (lf 8043744285419708792884) (lf 16174686353) (lf 16174686353)) (node (lf 52232641372183) (lf 1022431477373730878) (lf 52232641372183) (lf 52232641372183)) (lf 2007269)) (node (node (lf 1812111379) (lf 138547525812300) (lf 1812111379) (lf 1812111379)) (node (lf 1515577) (lf 9371909862027747311674) (lf 1515577) (lf 1515577)) (node (lf 53332690001999) (lf 1153011674090078222) (lf 53332690001999) (lf 53332690001999)) (lf 9445881521099734106302)) (node (node (lf 120409073868947) (lf 125356405981236) (lf 120409073868947) (lf 120409073868947)) (node (lf 5167947843) (lf 8486529212276024311894) (lf 5167947843) (lf 5167947843)) (node (lf 1859747) (lf 7674638256163890004000) (lf 1859747) (lf 1859747)) (lf 3227943)) (node (node (lf 11879653543) (lf 138553901154406) (lf 11879653543) (lf 11879653543)) (node (lf 52232104501263) (lf 1022405086409916438) (lf 52232104501263) (lf 52232104501263)) (node (lf 16980517101) (lf 8191291218610912624696) (lf 16980517101) (lf 16980517101)) (lf 3375473)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359103) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400971) (lf 1080958476085723180) (lf 1400971) (lf 1400971)) (node (lf 53331750412365) (lf 1022413883174158368) (lf 53331750412365) (lf 53331750412365)) (node (lf 1958095) (lf 990906280384790596) (lf 1958095) (lf 1958095))) (node (node (lf 10403045515) (lf 963869285364187188) (lf 10403045515) (lf 10403045515)) (node (lf 1482805) (lf 9372080995515052818484) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571270) (lf 972891875365814352) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16577781943)) (node (node (lf 1237015) (lf 1035947770123173978) (lf 1237015) (lf 1237015)) (node (lf 1126004372998013082) (lf 1135020364117164108) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1144037465621479638) (lf 1153009475469443092) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3383707)) (node (node (lf 6509830161) (lf 123157785346106) (lf 6509830161) (lf 6509830161)) (node (lf 8486466157489772093574) (lf 9372026976508780085344) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1974501) (lf 140752253616160) (lf 1974501) (lf 1974501)) (lf 3490125))) (node (node (node (lf 106501) (lf 1089612) (lf 106501) (lf 106501)) (node (lf 1062946280693907620) (lf 8855473077860397006892) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1080987069898670280) (lf 124809335046180) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 9445818464107209818288) (lf 140752254009424) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 9961593089371192508422) (lf 1008906381149601846) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1098979476296204436) (lf 8855401025763917086774) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1008925627905540248) (lf 17181925596) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 2056315)) (node (node (lf 3825410071) (lf 1080990363466727526) (lf 3825410071) (lf 3825410071)) (node (lf 8523341883) (lf 1144052852273938508) (lf 8523341883) (lf 8523341883)) (node (lf 123710025179345) (lf 990879889018322966) (lf 123710025179345) (lf 123710025179345)) (lf 3260687)) (node (node (lf 88253503491431971867082756) (lf 123159127523406) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1712329) (lf 1022435872064864268) (lf 1712329) (lf 1712329)) (node (lf 109412288176133264657432618) (lf 1153035864956862502) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3227993))) (node (node (node (lf 1630343) (lf 16107233392) (lf 1630343) (lf 1630343)) (node (lf 855780697633505422) (lf 927840484519936052) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 981902380672499858) (lf 140752723509296) (lf 981902380672499858) (lf 981902380672499858)) (lf 2056371)) (node (node (lf 10805715087) (lf 1135009369605242938) (lf 10805715087) (lf 10805715087)) (node (lf 105015642841255) (lf 1144016568389828666) (lf 105015642841255) (lf 105015642841255)) (node (lf 9224371956933029609626) (lf 990896381021896716) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1139548161054703836)) (node (node (lf 14563942553) (lf 123156845821996) (lf 14563942553) (lf 14563942553)) (node (lf 3825606689) (lf 9371981930616901648462) (lf 3825606689) (lf 3825606689)) (node (lf 8302034753247350751392) (lf 999920073622405142) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3277083)) (node (node (lf 12282290339) (lf 138553095848026) (lf 12282290339) (lf 12282290339)) (node (lf 44535388872717) (lf 1022405086275698708) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 990910677089189936) (lf 1941613) (lf 1941613)) (lf 3391845))) (node (node (node (lf 1384593) (lf 963864887183458348) (lf 1384593) (lf 1384593)) (node (lf 1466419) (lf 9371909858729212428340) (lf 1466419) (lf 1466419)) (node (lf 122610110882003) (lf 140750239850558) (lf 122610110882003) (lf 122610110882003)) (lf 16443547829)) (node (node (lf 10134659219) (lf 1008919575289135182) (lf 10134659219) (lf 10134659219)) (node (lf 101717107974297) (lf 9298140900131284402234) (lf 101717107974297) (lf 101717107974297)) (node (lf 69825364451415) (lf 990893082621181966) (lf 69825364451415) (lf 69825364451415)) (lf 17249067261)) (node (node (lf 10805797005) (lf 139650057355316) (lf 10805797005) (lf 10805797005)) (node (lf 109964384813188) (lf 9298194958719975735382) (lf 109964384813188) (lf 109964384813188)) (node (lf 107598678076771388835266596) (lf 7674674284960909033504) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3277113)) (node (node (lf 12416524453) (lf 139654889193596) (lf 12416524453) (lf 12416524453)) (node (lf 122609573945547) (lf 1022418280549646358) (lf 122609573945547) (lf 122609573945547)) (node (lf 16980484269) (lf 999920075904106552) (lf 16980484269) (lf 16980484269)) (lf 3482023)))) (node (node (node (node (lf 1597573) (lf 3473791) (lf 1597573) (lf 1597573)) (node (lf 26941055131661) (lf 8855364991469339918380) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750395921) (lf 1022425977802244128) (lf 53331750395921) (lf 53331750395921)) (node (lf 13577312605488510795824) (lf 990906280519008326) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7453250302387237781643) (lf 1026919680147488820) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339638464533) (lf 8264979114614571089974) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061472918) (lf 999913473130086480) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2023641)) (node (node (lf 100615582834835) (lf 1144034161180262490) (lf 100615582834835) (lf 100615582834835)) (node (lf 483373) (lf 1026940568519524428) (lf 483373) (lf 483373)) (node (lf 1843297) (lf 1153018271562596372) (lf 1843297) (lf 1843297)) (lf 3260681)) (node (node (lf 123156108083344) (lf 138550948364346) (lf 123156108083344) (lf 123156108083344)) (node (lf 5973286983) (lf 9372081021903331885156) (lf 5973286983) (lf 5973286983)) (node (lf 1974441) (lf 1153018272636338212) (lf 1974441) (lf 1974441)) (lf 3490127))) (node (node (node (lf 1155205) (lf 14362386518) (lf 1155205) (lf 1155205)) (node (lf 1062946280693858444) (lf 7600878312461798129716) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8855446076609906933904) (lf 1022424878693253158) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 111830139851395718072385586) (lf 1153043564893814872) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1187857) (lf 1144014369970962486) (lf 1187857) (lf 1187857)) (node (lf 31339772698647) (lf 8412724203990356328502) (lf 31339772698647) (lf 31339772698647)) (node (lf 12765696389844702937114) (lf 1153002877862707212) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 1007675)) (node (node (lf 5972893717) (lf 1144046255204073479) (lf 5972893717) (lf 5972893717)) (node (lf 17114325179) (lf 9371909873022863589454) (lf 17114325179) (lf 17114325179)) (node (lf 141302345490593) (lf 990896381692985366) (lf 141302345490593) (lf 141302345490593)) (lf 3277077)) (node (node (lf 125905692565667) (lf 138552290541646) (lf 125905692565667) (lf 125905692565667)) (node (lf 6107537483) (lf 140754333827084) (lf 6107537483) (lf 6107537483)) (node (lf 1941707) (lf 990893084902883376) (lf 1941707) (lf 1941707)) (lf 3391835))) (node (node (node (lf 598033) (lf 16912539772) (lf 598033) (lf 598033)) (node (lf 1071961176731336846) (lf 1080962874132234292) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1531287650886631444) (lf 1022424879901212728) (lf 1531287650886631444) (lf 1531287650886631444)) (lf 9224480056518695862450)) (node (node (lf 11879456909) (lf 113258757996620) (lf 11879456909) (lf 11879456909)) (node (lf 135802505322647) (lf 9298086856935755857978) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101305051) (lf 1153035863212032012) (lf 15101305051) (lf 15101305051)) (lf 14093884496544902398014)) (node (node (lf 50031738707979) (lf 138550008840236) (lf 50031738707979) (lf 50031738707979)) (node (lf 13356277955) (lf 8412697199984778100822) (lf 13356277955) (lf 13356277955)) (node (lf 9445746396616225063072) (lf 990896381961420826) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3277089)) (node (node (lf 8486322021408760414342) (lf 131956428636256) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12249124496039062568972) (lf 1022421578950361108) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7584194605) (lf 1153043562209460272) (lf 7584194605) (lf 7584194605)) (lf 3408231))) (node (node (node (lf 1646761) (lf 1008900883457245228) (lf 1646761) (lf 1646761)) (node (lf 3557187603) (lf 9371927873127721943092) (lf 3557187603) (lf 3557187603)) (node (lf 135804653084887) (lf 1022431477776384068) (lf 135804653084887) (lf 135804653084887)) (lf 8523800631)) (node (node (lf 10403111059) (lf 1135020364855738446) (lf 10403111059) (lf 10403111059)) (node (lf 12416622761) (lf 9298167921729048674362) (lf 12416622761) (lf 12416622761)) (node (lf 123710025195735) (lf 990900779202691086) (lf 123710025195735) (lf 123710025195735)) (lf 141304358904033)) (node (node (lf 14832328845) (lf 117659958689846) (lf 14832328845) (lf 14832328845)) (node (lf 125357748953220) (lf 9298167939321234718810) (lf 125357748953220) (lf 125357748953220)) (node (lf 1892455) (lf 7674701306558673305632) (lf 1892455) (lf 1892455)) (lf 3350935)) (node (node (lf 1515689) (lf 8855247897879028072492) (lf 1515689) (lf 1515689)) (node (lf 122609573945487) (lf 1022431474689376278) (lf 122609573945487) (lf 122609573945487)) (node (lf 7584211023) (lf 1153029269497610302) (lf 7584211023) (lf 7584211023)) (lf 3424627)))) (node (node (node (node (lf 1597575) (lf 98965106622469) (lf 1597575) (lf 1597575)) (node (lf 3020201997) (lf 8265105209906579554348) (lf 3020201997) (lf 3020201997)) (node (lf 101553901350691461164236816) (lf 140752723378208) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132507191877809) (lf 8191327255104513048646) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 9887797121270128132100) (lf 1135006071070359604) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 99517816152213) (lf 981884780365316150) (lf 99517816152213) (lf 99517816152213)) (node (lf 12691792317210438467608) (lf 140754334384208) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 17248985273)) (node (node (lf 819738705199775878) (lf 1135030260460388448) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 8389091373) (lf 1080987063388209228) (lf 8389091373) (lf 8389091373)) (node (lf 53332287299617) (lf 1153029266679037972) (lf 53332287299617) (lf 53332287299617)) (lf 3195149)) (node (node (lf 11208532131) (lf 14630469708) (lf 11208532131) (lf 11208532131)) (node (lf 13490512069) (lf 1022399588180606988) (lf 13490512069) (lf 13490512069)) (node (lf 893003) (lf 1153029267752779812) (lf 893003) (lf 893003)) (lf 3260753))) (node (node (node (lf 1105927) (lf 15033475168) (lf 1105927) (lf 1105927)) (node (lf 11879637135) (lf 9371765743541136310324) (lf 11879637135) (lf 11879637135)) (node (lf 745555) (lf 140752723427366) (lf 745555) (lf 745555)) (lf 2007251)) (node (node (lf 5435957263) (lf 927843786880041018) (lf 5435957263) (lf 5435957263)) (node (lf 105015777091763) (lf 9372026953419035902006) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610379350219) (lf 8191093036038052151308) (lf 122610379350219) (lf 122610379350219)) (lf 2056379)) (node (node (lf 10268893333) (lf 1144052852877934716) (lf 10268893333) (lf 10268893333)) (node (lf 516145) (lf 8855419053356566134862) (lf 516145) (lf 516145)) (node (lf 141302345474257) (lf 990900779739562006) (lf 141302345474257) (lf 141302345474257)) (lf 3211543)) (node (node (lf 6641602578041397330052) (lf 125358687682646) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13893198019) (lf 1022424877082640398) (lf 13893198019) (lf 13893198019)) (node (lf 1958091) (lf 1153025970023153712) (lf 1958091) (lf 1958091)) (lf 3162463))) (node (node (node (lf 1253511) (lf 810742499852582956) (lf 1253511) (lf 1253511)) (node (lf 11879686313) (lf 8043708256622689763380) (lf 11879686313) (lf 11879686313)) (node (lf 65427317923927) (lf 124809335210040) (lf 65427317923927) (lf 65427317923927)) (lf 958565)) (node (node (lf 14027202705) (lf 126452763508812) (lf 14027202705) (lf 14027202705)) (node (lf 9076653869361651925142) (lf 8412679170193105797178) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826911) (lf 1153002877996924942) (lf 1826911) (lf 1826911)) (lf 141304358756543)) (node (node (lf 14698111123) (lf 12080218164) (lf 14698111123) (lf 14698111123)) (node (lf 14161600707) (lf 8412724221582542372950) (lf 14161600707) (lf 14161600707)) (node (lf 811075) (lf 1153035864151556122) (lf 811075) (lf 811075)) (lf 3227941)) (node (node (lf 3825541159) (lf 131956697071716) (lf 3825541159) (lf 3825541159)) (node (lf 44535523106831) (lf 1022435872601735188) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389501005) (lf 1153025970560024632) (lf 8389501005) (lf 8389501005)) (lf 3391851))) (node (node (node (lf 1812045835) (lf 1080958477495304236) (lf 1812045835) (lf 1812045835)) (node (lf 12148170915) (lf 9298167918430513791028) (lf 12148170915) (lf 12148170915)) (node (lf 135804250415255) (lf 140752723673156) (lf 135804250415255) (lf 135804250415255)) (lf 2089207)) (node (node (lf 14161240211) (lf 1026938371845161046) (lf 14161240211) (lf 14161240211)) (node (lf 4228341787) (lf 9371972912422530613306) (lf 4228341787) (lf 4228341787)) (node (lf 140202833862871) (lf 1153035863346249742) (lf 140202833862871) (lf 140202833862871)) (lf 17248952545)) (node (node (lf 14832279693) (lf 126456051843126) (lf 14832279693) (lf 14832279693)) (node (lf 98530627489893313900199942) (lf 9371972930014716657754) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15503777959) (lf 1153030366995988512) (lf 15503777959) (lf 15503777959)) (lf 3162439)) (node (node (lf 3959775267) (lf 7896044227642150830124) (lf 3959775267) (lf 3959775267)) (node (lf 131406606491791) (lf 140754333909014) (lf 131406606491791) (lf 131406606491791)) (node (lf 17114734831) (lf 1153035866567475262) (lf 17114734831) (lf 17114734831)) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p26729 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18ac2ad86bd0d5e19342e385bd04ce3cdc03c8d0f065609040258931092a10142fc86730f6e2d044824b358d761afc5828263062e28ca2bdc90d0b2a165c35d857b127e1af45c2862b0b8e16f425684a300f22dc40688caf0a4e101c65984ed16a515ee31585970b2a1af42e385bd0af612b425187b716692d0636d8f2f11ed2cd66598527195d2bf63cd8ab990021c7a3dbc4df0f6e13bc2788905166a01e406884068f6f137c4898b5b00f213cc0688407168115ee35e857b12262bf22bdc6ab0b12165c463855b0b2a1abc32786430d7e1edc57b8b8b0bf219cc72684a9028a2d8c27784410cbe0cbc36d8817102a1fbc3fe87db0fee15ec31b81c704f20b8455c4e4d923e3cc23dbc5890d7e16f42e386430c9e1abc31586ab0f6e2bf62ca8597145a1aac7a28c62945b053c501c0db00f11ede272804b0092013402788d112620b8420285f90ce622d447b833307721b6c40988070f6e3932463c58f0b2a165c7a185c90b7a1afc501862f118e2bf4494892b00f203641198a2c918f1afc6298319069a231c4628c211e93037403c4a039e861afc7a483250632280c46388c51e713d267a186bf15fa24a4495807904d628b618b8a2c9e8f029c1194f438c861afc31d8f430d5a318c0a78f45869630827a1c58f05f23d0c57e831515093d0e17c858f06460c645244f4186fa23c279fc4e516ad243665786bd09b9242e486890b00f13cf63ae871286ef00f41bb4f3b8e2a1fec3ce4f3984d601e279bc5c90b7a3a5403c8f35809209623afc7fb0ebd3cce06980789e63099c03c4f2f902e3c847884f2d84c6180c12a4f2b9c9e196c2cf86c29e530b9416e80f702860482776c6bb0c1a3bb2793c6b70666203a792c0db032d1eae3fe87aa8f2f1f2c3cb4f2381be01e2790c7ef0fb53c7e30a825b04a13c7622084e10965322e1be8c8a9e37194c2e64f19900e1f1278bc6730bf21b4a78ac0d101693c4e2e1865109a13c461be85789e1f0eac03c4f0d8d7e39141888e4705120a2c77047498ffe1d2238bc71700b5391635f85cb0422084c72247718f821dc2387c5f50e1d3c2e2fa86d28fc31f842d74f098bfe1b92783c5e91e0b0f0477a4f038d121b9276fc6bf0caa0a241458edf09a51c2638488049e03104430b4ecb8d6a0edc2ef8eca9cdf08342e6470f8d6a1f243878e6e9dff1afc10683370c1a0c2c32486ec8e1f1ed4369870f0c62200c3614ed590221ed2737c6b5096e12d42d28ed482d31afc0b483c71cde3bfa36cc6b30db13bfe35f821302d20c4277ec3871c813bee2fe86d89ccb1afc732480f8cee1b5a3e4c6b1101e204c387870910061edc77d470b8e161f2277dc4b7096a167c31986c29df317d433b86d288db12742364ef78bbe3bc224bc69105c9124624b864709213bd630085cc9de70f0c1df802c9de31acc3618eb70dab1acc33985f90da915f62ae857c9ddf158c30383870d1a160a776c3370dcd3bae19c86e68fbb1c3c3ee85ae8f7b1c2c3de4ee98d7e1b3a773c5df1dcb13c43598ee50d86200c38787b5101e1de2772c4f1077217f435986310c661b4c21a84b29dc7201c3db4ee1878e3b7e1e2802c9dbb1b4c21ac4350f6d3b6e04a836101fe00b276cc25d0c293b5e76088149dab18d43694ed38aca159c0164ed18cea13cc369478d8fde1e32767c615100a201c3f44ecd9c921f9a765c8130e121edc407870f10061b0c31984b29d9317d4763c6b30da93b1612e86169d8715842f68e969d6f3adc4074ec18ffa1f623efc7df0b5d3afe21e846a8da71acc3694ebd89660f543c4c7890f693aee407878990221e2275cc7b51d6f20444014eb581de043238bc7e50e2d3ace143865701f60b7a758c35707153abe01d81e5033e070a157c2c705f50a961528641055d3ab640087529d57111426640f581ea03cc32b4ea984fa0c2a753c11f0d220482752c27b05bd39063478e409d47192432a848e9d4314dc29a862e88ef11bc23b86569d3f00e40a48078890f15fc1d284869d3b067c0e04e9b8cd20aa21b8c5610aca0dc274cc1e703ca08ba74bc6bf040e1732746c2031d19121e02684869d2b01340f480789d27183419d4e9189921732243c1d700560e32240c4870902195a747c62708713a3630482529a1f013c1d280789a1b343c36f8d0c9d170bec744c66905593a1e0b682ac9d0b05e4156475d90021d72740c1e51d013a0e0a681969d0301340cf81d68eff1ffc3bf4e7f8d7217ac33586c89cfb0ebc03c4e7b80da12ba73cc78f0b5e1c2c3f14e77887a12742354e758c1e102a739ce5f0a4110d63848812885f10bc03884349ce3103c1da83d49cdf19542694e439c86134a72cc55b0cc2177472c4e6d84fa0ab2735c099035208d2734c6b90bde19943644e67893a1482732c30d061e19042dc86ce9cc71d043fd872c9cc31a4432b47798d6617f41dc86d30c6a12ca386c70d0ef1397e72487c2837706ec03c4e5d8d7a111428183c10995396e35e84450a060f042694773900e1dca72cc1ad0add395e35987b50f6e1c3c384880310261b0c2cd86d29cab081c1874e538e521ffc3cc4e518b5e204c3efc8070fbd393e35a8e4d887e12ca725c357073e199c1b94e499022203a723c4d10caa0c42722c4d11c87112c226802c9c83158c30481d50b0538fe34586ec9c7b139c1da837d07d138ee036807304d9) (q (ReplayFast.packedGroup 6 0x69a1b1c56506c5160e2b185828243012c09041238096048a093c04b024d04960258124816b012405a40a9806e02a2086c0390219047e025811e837f00ec0df41c5807607120e1c03b03850dbe01e836e86eb00f41ba4373807a0dca185c6bf06150c3635f830c861f1afc18743118d7e0c422bac5610ae91b3e35c86ce8d9b1ae436646c98d721b22363c6b90d8d0fc602483f09ec71ac47b14f4580763d125edc5e917b53c4e35e8f1286e300f41b84e4b807a392a660c21d04323302048c0910b993dee1c6856506be195a7bcc5c50426084432b8f77888e11240164f758b8a3dd25ebcc6918ca114c5eb4f758b86025c7694f73805200841e44f7186c20f24010844e9ed3062c0c2808901510fc606983f11ed13dbe10180d301b2094c74082309edb0fb47b5c35d07153da604880b49ecf0c242e64f6593b213944e74f638d6a1acc5c24f579eae3d8602784909ebf0ed420783ea9e7b09ac79e4f5d9be60d3c6c84f5b8ce619d45b74f4b85ea3d2a7acc11b1e993d5e341849109260d7c1c54f5586ba0f147a785149ea7155c501c4ab14053d460a281430d593d3e25484949e9b12a42484f4b85e601e27a2c061003a070a7a1c04b009a0b9279ec601085218ba78cce490f99201678c88049e7718fc23986ac9cdb19fc3ec4ca997b6214c6548e6c9e6f0cc419788a69cdb0c9418c8864995332346548824996719fc7764ca98646214a64fc3b91c9d323601c803b190319a47364c638c0210943174c41888213bc25a47958fde1e52614c4ef0da5308601c8037002600440c58181098205aa5ffc4710cad2f961468656968319a45a04bdb806e00ec131820304612ede13882e905752ea62e0862e96cb13f42aa4b41807200ec13d82f10555237e79b805a918f08ec1208312915b016c79b80a08fb317fc37347b58f6a20443e185208f6f1e241e845c98fb21ff43c9457b8b92231c2bd803b006e237c4568037007a1edc47248df8af600dc01e8589118e1aec35f85d90cb22d045b287b711be22ec1978ef096cb0c644694b41918e15ec01b803b0b9222b631582310d7e22b45a047d38fde1f4a5a0c8bb11ca0c7c43448ad807200dc01d803d0c9e18ec1b48ba917b630a410f8299055a217a3dbcc9f19020f3c5db45798bf215e238ac7fb0e2a016a3acc7a103221ddc3ac471f883a190e79d805a8af72d0431d86430b2a165c2de87b70c5e231c2bd88ad121a16243088c210e3e1aac1a58c628f5f016c79e81ae8e531f443fe88088e3f327c31d8643121a308406486ad19520e7409d851f083a1e743cc879b0ff61ffc40087af0e521c7c24f845b16ca0e341ab8c81006a0da42298be5195e3a7c0bf80d1176e2f3403e809c96cb3234023846317fe050c03c80d701a22edc5e6807d015d2d0631d86430b2a165c2de87b70c5e231c2bd88ad121a162430883db193e30840648c410d5a32a41ce813b0a3e32cc1c78b65191a034402380791d3e050c5f28b4117fd32ce64f8ca9073a0f6c326864308b6127c3d787fb0f3a107c6598b65092a0344758c14300f132ce7588c81079e2edc657817f08a62f92620cc9f188212a403c80d1179a2d941f184751965310664f83db0d7a1aec1c78b65191a03441ee8079196612b42854a6d94da127a486ca2d121a1ab25a0c0e508c6127c08987ad0e7b1ffc39e4a03895a01e2486c14d140522b62de85d90b8e01240278405115a1aac4868b6516811fd640387f50c6d2d9664f8c8d07be2f325a0c64d0096013c321849511d632a42318c8c921b012c5ff48ad8b8e01242de804f080a013402586bd0d76193c32182e1115a2ffc48682b718c524360268c40915b22b44558ee5116d1ede4638595121a190c31d8b650d5a18ac2c485970ad232a45a080791d3e0bd45f287b703ae00ac1b9845319011f6e0c887db0e811cce4008732921b10b44864f3795721c4a5b2c62b0d563cdc06e8c6316ca314a79bc6ab0c56165c6318c53168201e40a78b65869e30825a0c5bd009217245a04b5d81ca044a59bcb5d09c2138c2728b3696bb2d745a484ed16c92d7627784f116652d5659c84f316a92cc65ae84e71685286627484eb166115ee2cb85950c8617242de863b0af618bc50c86ad168e39344864f31828a047a797cb9116ee13bc5b14ead9d5a1c7a726c4ad18e710b403c4b4780922d060268252943316f42bd862f0b2e16542e48b4106562d1c50c82f500f22d4e069825494331aec35f8a19160a0cb45604b4786561aec32786430d7e012c026893f11a20b9419988b48edb1ff43b64b418af6165c2ca8b5316820bd45a34b8b89ba062a5a9c5bd0af618bc06985c918e62d1c1628252968f31cc35d86bf06752d062e485bd00f23a5402482528fef1ff43fb8636966b1fec3d74b018ea22a263ff872894db1ebc3edc7fb0ea91ede35d85c90b7a1afc357c33b04a115ee2c488c70b2a190c31d862b0af61ab459a87b705f205340a182f504c61afc50c86af0fb52866197833115391abe63982410d5d1f6e35f8b01062a2a22357c55b0d5e193432185c70b7a1afc5368b410fb62862536c6730bf212545368492968319cc2fc8407080a29b626f83790db63b5c2bc4a198d7e2b9418a8a6c8fb719cc2fc8b410db6205c3f787db1e222b5c18b8a189683137c27484f30aaa2d1a3dbc5970b12190c31d86ad166a) (ReplayFast.packedGroup 6 0x9f41448233046a41be0f681c29d9f3b3c361506d8d0a0b72835c0db1d053c3e01e8f0ea0d315cc1bb5067810e02a25b7c44509252b86570831916dd41962278656a0c713a42778b72a0c3166c763505f810202ba688c031006a00cc688505d858e049282dcf7709253b5e33986d51dae15e2620c39f188141660cc81ae9e7f08940e04b6b96d63cfc5af50578cb23bc24f8c32506320c8c4f84f1b8d7e08343078f1b0621415635f82831cc10c36141830ca0a7075c1295051887a115a775ceeb04a9413e30381d30b054136083904b8e661cfa824c66d04fa1b242dc8310a00309c48005047841a3aa2822c5db20350c3619a830c86bf0d7c2275043876e0f5a820ca7d170e06b4514503f9ef20c2a814c685205140f614183351f4d40ee07b8120a0730bc481750379032203456ac6d90dae166c31886c295972b542078acaa06b17bc36450298cd240a2819c1ad0cc215b2818c2710fed40be13d8e9aa05b19b436447e58d1618343f2502b8cca1ab2814c2f10d59409e13d82f1054d40961018232a047080c12a502184061732801c5df2005407e21f84b4a03b183419b86eca0370da42b75019837a0ab280bc27d1fc1405613e8f791d51404e77985cc9f4b19bc7d250118d863adc36b500f9ef20c427eac6071fa940362d384b2a017021c01650098d02160a5b6c67b0cfa2db2803c13f023d401613e8310a007178450750018aba19ec3fb47c98f921b5a7ffc10b00f111b621e846c9ffb172c1194ffb828a04927fcc4631c413fde03684389feb09f41544ff38282047a7f8c1bd1fdf17b42ba4fed8cb63e2c75c88c69fd705947864fe98bde1b3a7f3c60f0b99397e21e84548a4719d424e86d71cbe148a7f2c20706153f8e13e86569fc3083418846438c86106a7efc8130e121b0a7eec5d90cb21b0a7edc2071d513f660da822e9faf10fc72b4fd5870e10027e9c35b06dd3f4634386050dc93f3e33187f69caf196c3fe8e570966204c7e7479d8f061e727e7c5a50da53f363de84b49f971ea44064fc986ae0e227c1cf8b081e3e0c4064fc78bb6127432f843d06d211541e88fc58f1a1e9a7e1c1950aad3f0626d86c69aff36146bf83df19c93efe77184b29f7b136c2a64fbb8cd20bea7dcc3831d793ede2f5866b0d8d3ed63fa88129f670da479d4fb18cca0ec43564faf83ee16627d6c20706213eae0f982fa8e271c4c3b4c76903953ea623587ab0f713e9e106830a9ebb3d746eb4e438bb6390a79dcf3b118d3e960de82a69f47204c77188c68ffb3b8c38487fc9f430da47cfc49d087a197c22a4f9d89b61b2a7cdc08f01693e663068f978cfe1b927cac3b70f953e4e3068f028dd718343754f918ad63e3e22a8f8d8f521f527c5c5df0d851fbe20787ee9eff177c7bf8f899d721b0a7c3c7950f753e163058f029f071c2c2904f8183ea01e27bfc4411edf0edc2594f558c1614043724f4f83ea16627a1c3b909653cee22a8f2b8f421ee2794c029023d3c7607b811e9e230edc25b4eeb819e01e275ec491091e112408f4e4d89ee11142654e478bb23bc2721c3690ad538f630586e4880716fc2014c4186ae0e325aec7bd0965231e1db8e4e915b0efc7aa4811805e22b2407c6b51d79201e1308f6e900310ac72647ff9e863ca23fec6b11e551fee35e8e428ff319e478847f38d7e391a3bcc4f10ef11fbe2fd8e3c8fdb191c79d47e58d763baa3f1c6bf118d1f860218b5c8af315742bc47d18d6631023e7c6831e9d1f2e35a8f1c855f050c15747c18d66203a2b5c55b0ad5041e0188106836300cc0d841af806606ba1b5c03506d5027e017809e813700bc04d409d805e0272050c02f0141045602181148227010c089411180860442056c041015902be02080ae839701140e541cd808a07321c0c04707010dfe023837e8daf1acc36b478b900e1e2a3dfc8070f9d1c664088718801f1f9400747618fca1d82391c7e50e451cbe3f2872e8f3f1f943cf47858fca1e12382c7fb0e091d9e3fd87668e831fec3a047358ff61cd23c1c7fb0f050d563e583548f531f2c3d4478f8f961e3a3d9c7ef0fc11e963f787ec8f431ff43d2477d8ffa1f423bbc7770ef91e1e3bb87b28ef71ddc3d047758eee1e1a3b5c7c10ee91da63e087688ec71f043b1470390021c0a3a5c8010e951d963ff87be8e371ffc3b246378ff218da38cc7f30c6d16be3f185ae86ab1dec1aa42018ed6080202dc71b00b51c4e38c805a8e231c4c02d47078e22016a007c707001d1c16382800e8e071c0c0074f7d86d2176c32f83d7013208d40d4856e9df71acc77d43058d6e0c12361c6b10d851b6e35986da896f1ad425b44bb8d6a12ea259c6b5096512d635a84b489731ad425c456d8ab615b22b7c55b0add3dae0278f6a9edb013c7b64f3d8bd23cf2798c04b1e6139b635d8e6c8fb31aec3ec4f1580923c522bdc6b90af5395635f8e549e5b080c7964f098d763c22781c6bb1e053a9e0258ea69d6b00e475a4ed18bfa3b42755c6bd1d553aa635f8ea89d3b079474e448783d6121a0ebc04d03ad0e36027838c8717013c1c54389809e0e221c7c04f071d1ba635d86e88dcf1aec37346eb8d761baa372c6bb0dc91bb635d86ec9c7f1aec71f41c180760702267c6bd099d133635e84cc86271afc18944d38d7a134a265c6bd0995134635e84d08d971ae436541a78ace))) (q (q (ReplayFast.packedGroup 6 0x29ec53886b7066609e436a86770cbe10fc7da4ca58696316e62d851f18b928ee2b0856506ea28ec51e8a35224628e208bc04b1da618f432982ad0c8a16ec2e185610ac6442c16e81170a1e3d3c35281f51a1e0ebc1208405194a294c5348a7d150229ec5388a61076e17d420890ca984b18f432982ad0b8a450c32885630ace013474c81d71da6040408b811d00f2143c35283af194a25925e8c2250d4e2f0e5e88c2505322f523b8c5c5046608bc0bf915122491dae05d8bc2865317bc31e86cf0b8a0ca40be82330652036c2f7863d0d9e1b2437d876b0ca605ec74182a88ed717140be8739846a41bc1194725979e04dc60d43298bde18f436486f90df6171436785610aca08543608375182a1dc439087250ed61ce40ba817f180208d41198ba120de0a3c150832918220bfc609823d181a01140ef86a5182200d42b0856318360e6c09e8f4f0e2a0ebc0628c188e7315842b283750b8a194c31e8bcf0e7205dc11a823320de0aa4354911e8ee315842b28375182a1714329863d21221ce40bb8235046644248374739979e30040c080e722a6302c39c86a718211ce614c85c50ac6159c10a813503c2041c39b87390ec21dc48a282ed181a0ac474c81d6a2a708946079151220a0d2460851518ca618f4884c6a7055142462e29143042a05d40bf8c01046a08cc5d0906f00fe453c084809b183202e4848842f1776018c884514f879e0314050514d852a04d4083514b82560394088514984822efa8a3c7a50f75451614c905897bf04ec0998bdea28700ec01b8234a283030489fc07f013541be2b0856720dd2f4614a829317a144f629f910c85a70d4c169513b806a00cc61347af83321eba89cc3cf102141f638a87110e421ccc83e5137806200d45ec5135a23e2f3a899c2a12209445e1d19116994b3294648851b1931329628f851d194944c65ef851f17b944be3a18112a25b18ac7d742d388ba0b4a756c0c100fe026c7568190a20b15842b39104974b316c62b83cf174944ae0968112a253191432885630aca125424983f30715449e60e8c950a3e328a2d6c5ad0971442e3228653221544962b0856703e2070a7c8c5db06d23e42891c41506d231da890cc7f08a6329a88fcc1508a6306a88ec3f720e9446e135862ea23315842b18faf1e9e440a88bc5630aca11d41c65115994e327428f8c1e9d6700e47595113874e4432888c5610ac6443e03180610b31443606c8438a2170474170510981663b4a883c4f3135d44160f781c296ab1b4459b8b54a207307c630834f189d2ff66448ca508c62ff2880c1f705f53ace07880891da5392e2b08563179b01d4039859897971bc4784479d8cd61b3a2c0c16302be00b2243c4ef09ca2b7216ccadb09d22ba2091c0430246338a169c39d0a320f741bf879d0831048e091866902460b4c3508d0285a73ad466f845319ea048c0238e4b19f10b2e3348eb482470114674804719f22f345e582cb028a11f41d182d3024600a4850858107190b4e02582d905a615fc7bd42cb890e33940228ce9008e33e4165857f008a33a40238cf9179a2f2c7f98029004e03e40eb848d00ee0e32165c48719ca05040228ce9008e33e45e68bcb05aa0b6416982cb1d6612340904487808e33e45e68bcb2202121c246c485091a195a880c04519d244040238cf905a6068c2bf81d6a203079c0f48ced069e33c287fc7530e66041a243c04519d2011c67c848705b20b2c35650fd83d2075a75ac13f1d690c2e0cf81be84230a24108830a8d3f07c42ba46258d2a1a7c32b461f8c4a187c2e64edf8caa3b7a109c5cb0422084c3fd456b86d215aa72bc43f09e2395a87dc6771d8d43e601381c2a1ef179c81650f58d0a0b7a3fcc55d0ff143ce3618eb91e8543c612e8c4ea1df141437650ed82860492875c80b21d31e943094edf89a60f1c76f50e7888a123a872c3870d1a123a614c67518513c362638f0ca1c717b41194eab89ee3aaa870c6f10d91437e1988ec6a1bb17cc76c50db850203d415650d985060c2a76cc5d71db116a62d483030fe9435e2ff8f02a1ab3f4c1b78357091d434e3e987ba8ad715ac1e890d18f1e1f52867c4fb0dc943361d58376a1970df476884f3102e1e541f450c98a0e10ba863c6bb0d16431613d86568fe31e3c3f850c38bea175420a8612a183096c30a50bf837a17b411750bd8f7e1fa285dc14f217303740cb50b79c923b1a85ac28102120aa2859c237046606d4104802ca1631a141788ea4a15f3b3436950158d7e4052856cecd0c2542ae32d86c29953165c6548078a15310bc21c80d30815429e35086970cad429601380210232416a851c297035d428607d80f90cad427e3048250a01340242cc509d81921d6420c509b8512084418850998e7a044284bc6210c3a1732204c2a10219100e2018408a12b181437650938a3e38da3bbc7770e4d424606f8438a11f01dc03984aea11b044400681ca9bd30d246f4438f874a0e3a767c5d31d9d422e13d906ca11316dc2e5822ea10f17bc171c66d0d9d0b6e171864905b5421600f836ea1070ddc1b784af003e164c5015067819a419a840c0fd0cad41fe0d081c2a0fb041c003809aa0f70b3416186568ec71d8c39250798ae60dca620c3571882161c1b9507795721caa825c1072096044a83ac087019a02d2839c6530c8a0b82838c2071f5a) (ReplayFast.packedGroup 6 0x36da8fec0d7015147ee0b98234a3f306d411a51f781ee460a780c2831fc93b7e2fb8f00861f0cdc187421384263b7c18851f5899a133c32a85cb062147ce32384d2a3df197c1b491ef097310fc25c4f7d8fa61e347be44b9876e12e28f8c7190f9947be869856e86b30d642e6518da31a0c428f6c7bb118d47ae4f6825d12b147a61ac836ea3cf136c36751e58df6370a86ec14b0219373e74e825104b207b46e750338ba2437485e9032a13f075484f4de183ea09b268dcdeb1a36114c6f051e384da09528f0c0df04d9477e1b0844ea3bb094478a8258a3b73a8c79884989e6b013479a51d9804a113a8ebc6b5087e1fd26e7c0d104d91a7e2ba869f037d370e37a89ee9a2b373c68a84531b85475619890fa9f7f30a422084ef1f7e204a8e9c5e90c5d3f661028fd8a3a3050c0904f1f8c123c7a7c9c4ff1f25473e10581cf034d3b862ec86590ad90a0632a82811dc2134a8e6d1c90b021334267844d23970f1c01651c988960f1426551c7836a069a8e2c27d1f59470e8e186550995470e26784cb0c7e112c15381b50b01470630084f9080d46fe2f491bd840e08ba8d5c6f522bb19fc3735157840617a42e650a589ae3faa639c42b18e532a62ca8ca8a1070ea4841500f8d7e403a81fc6bf207d22b61b088ac9ca31acc72840958b8e02527efc5d31fbd027e0ed809e85470524151452389d2148a7bcc6bf1ef13dee0278f7a901f0edc4074e5f8cb6397a786c6bf22ad1f6e07487da890f04b40c842d9890e0b622d5c067214916a62d585a8897b12f47864f3b887e3cea7d9c65f1f6543ee2fa90fa8eef1a243bb5145874e46aa7a4c04b1e9141b609a906ca0f302fc83c476382621d8a851c1db228931060f090a28abf0eac62043558abe0d52050c0d7014145460f79150a19704fc8ae508b8d12432a82cc1db20b115662d9855888130524204505d85e2422a3fcc5fb0ff1413e347904e9e7f07b479f5003828641727f8c5d320051f8609587e08af319cc2bc41238082048a1b8c3a906e13f263378ff09edb0e7c7e445b587423db22bdc5b50af53a7601d8e9c9ca3157472886d4812b420404a816a9fbf3f7c87d47fb85021fea8ddc2632049467e33f919ea37313c425b51b7886a1b6a84ac68f0b051dde30290950912160a1b5c373004a02a2050c1ed044a09b202cc60f20e9015602c805501421ddc1b540af87be02fc390871d0f062a24005c37f001602ba8dac0d307ee3e6a8d9c5b7080d46c62518490a35f183c2025069875641a28d6c5c10b96102a8d5c03d01b201e400f8372a3531a0c24c51a781b202a2621c1f51885469604a80930b99468e06e84388ff709fc01641678ff6059c01651a18bbe0edc1e84f4982823d228cfc6f31e113f8e35f8fe2a33b3eb474b919b82c205747695199876a0f428cbc63f0c8e1ab23f6c4910d061fb424751958aca158c3288645091e464e1d0838aa2f327144dc84ed13a1095e82f80e922f1093e12b85c1049d46462ae85f30fb9463e33286ca861f0834187479d8bd61e72754cea90cda46362dc86cea317133c26884450a2546260db81a6a30f033c7cd4e1f9cfa40ec26842098412025a680cd011c520f7c70f5185891204828c1c143058e047a840c0ff2101027603e809c8ed301cc0378196813b02e404e47458ed21d12111c2230b99460601a83990e2d45fe1ed905ea2fb1c5c3d8849ea2f71c5c891c757032108de1d89122845b08b42dc8236a2f3398c0885123829e448a87fd0ff032145de1d5836ea2eb0e941c6517380fa02b28b8c357073e0dba8b7c0c5079e02728b6c07f013945ae3448509221545a61ca837e8fb704b43ed8112a2cf07dc03c5165829e033c0cb51638b6e102a8b0c07d017202ba16bd0a102410b4616882d70cad39b63798e6ca2bf0e8c1c4515d81de0482164c2c9057e195a8adc1f11a1d456642e885900f1455e334827d08ed4556009801b00f1454e008801900f13a3e1d7853f1d1d454614d81c28547043414e82a30cad02362138a028117022c04685cca27b11e489e507987c602ba185c3ab20f107960f2830aa23717a488d513d828a40ea891c03701aa01e288fc3ad0a8a10e2885c60b0dd944263078400a197142480e4f858a123e12848c35b06e9091673f84dc847708ec12285cc8ec7118c089409f813e1d8c82c506d81ce0a5c0834fb58056070a74cc12d01d21f6c0884e7d890603ec0904e7b81ee3cc2652c3fd071131b60388e7a98d30e7c1fe8fc89887037c73e47d7810202b23dfc7bf0fad309674c823d05be075a602cbad0a3e2eba5ebc34b069a310a5e8c34b068231523b8c08f1da51ce6603851f180915662e2873886530bc48824117865217bc31e86c90dde1be437d85c522861b3c32984d90ee2045c11a906f22a205d415081091f5a156444b8f75148f012c0269072912f090411f906c8ab3156419d8897148d156619d8559148f0d2c62a489d8ab2225e4cc832d13091566197833112e1045e2b0856506ea1dc42e291430ca2194c31e8177014e02940bf82251f5a0ab45e88c250ab23b4c080811703e61aa4157814305f604742878897113a28ee4ae832f12dd2276636851b18d1225e5238a81065e2f5a2acc5610aca0dd40318897113a224c445913d2245045e08b863d0ca60ab42ac85610ac63d3c35283af147632945238a791502)) (q (ReplayFast.packedGroup 6 0x3a8e35d86890cae126475181452142047a86bc6f721ad4af6095904aa53317a48ab820317b6098c5a3862f2532422286bc4ff21ad412e072904a9dbf175476f529f8d1a4a7a95dc4db0d994ae63008404a56f104c30b52b5882a175430b52b38bea184a90dc4df0a492cae2098b2a8393072490d50138c02404a860d0c1217d19b633686ca9e4f09e435b84e5087e3c9a958c5dd15054abe209841516154ab620a8a4ea53b13ac77d50218d7240827d1cfa30db5499e94e84f124cd4aae83391fd0786101a954c4fd0a994a9e101860304c60942952c60304a54a8e2e58252a54313947b7529f870e126294ec5fd09e21b6a113c20304a5088611082270b994a6e150818aa53307c4639529781e2437231bc55b06d218da94ac5f50bfa26d2949c20721c5201e403862e8b3b10fc2ce50218c1e40828f9c01b252542de28383c123e638f2830c4111c5d1676830859d0b4242dc361529380be0432948c38506c5201e40392909e3f082c78f5291875e10c27efc5f51fbd439e1e091568b5b141487343058b5a0c12793cf27201a20542d087f6a51f1a341c390e51cf61262830c6b10fea1fdc409880920c14a363369014a01b1ad43698815201a204a945ce9d05c13cae3fb87b90965115e22b8f2b096517062e08232a0c3418436151cba392472c265528982c60f1c26952878bd208ca2bec5f90af94a1627789bca5073ae480f5281830a062c044816a94c329845295213850a484a1e2c5cb078a0f1c8a1802ca4ff13648434a6194fa1044530527d8bce1bc43634d1b807a00e468d52798a0a38fa8fac16509b239948fa86df0d9618fc3209278a4f7111428284d2a4f3059426c83110b96134293bc1651cb50ab601d8039055949d626c8e5ca217141c88550ef8d1243ba728c5f91ca149ce7d186d6a4471a348074edd9dba231a7c6c5db1f1a406a5e5cbcb09be231c91187baa4e31ef4463526f9a5a38d42298e14a4db13c464f500d8fee3b8c806526b8bae3b12934c4ef1fad441e88389bca16f42dc4015263a4c6263a933c4351e8549968eb8812a4c70cbc4ed526193b6271c27889ae9cdf180c73751578c06455a92fc3a50921497631f8498a4b7124c24884470715496635d860d1cdd38f62838e3c9c8b059472252578a0a3c0a92ac3a706ed0db67e4917706da4352929c5df163948de072812b246d49460a78196a49f0cdc7d342ef84f6042c17782a8a04317bc08b902087530ea41bb4e799cf24662926c66b0bd615d2925c03d007615d2924c337208d491e2718c9ea48b1fac30b4fb3887e3eca921c34b1af1234e37f88d2a483059480b521f823a11240804281850247ae2e1865691a71bd446989eca3cb1a0c334827d1ef24012140c27f0501234e8f2831911a545f62c389e896df128c3418b6e91a7234c37a89989e3f074478f503195fa36da50dc0370072060a48ac6670d3d234e469852b23ca1bd48f5891502ca0c9490f9241191a221c7224915a3d6245446984df23ca174c37a865b0d622c6c21f87fd0d861fa481e880b1012200c76a8c9f203e393c0a985a50b4e083450d84fd200a3b644fe8a2113f219f48184a1ba2fa286a920d005243d47ae48a88d30a6e14ac37a91eb040e05943f9909b030e3eb41e383c5006e0a2c474802ca3d7245446984df0dea2c6c8f2865b0ba61b0c4018ed5203e054c8e2832314b5245646984df23ca174c37a865b0d86202c40187a51daa231c48a89d109f247ac76f89b8922b234c26f91e50cb6174c36188031daa231c29b852b23ca1bd448a8165238a3eb40c2828b0072043402f90a4922b196c2e986c310161f4c48a48d38dea234c4cc523986d246627ffc325144d234e91c8fff11a61bd458d4fff91a63ffc8f286f5243e083413e831102ca274290fc323064a27e27ffc8d323ca196c2e986c310161f4c37a9239122b24541918a76922b245448b8fff1c862dfa8bec7a5243d299614183351fc923561cd917c91a7234c37a89a891a7479437a83250646196c2e986c310063b5425c815310161e943c687d311aa46841b488d30c2617dc53248d58822390c53288d391a623545268a051ffe2bfa532d09b1fc209f414588a313f222945328a871de6183c761522986d248a291fc04d009e160a91ec3b707a9487e2d28ed895fb487c6de441995fa1062549c19f05c12a4654884111525439e34490e6a477135c0b28eaaa473135c0b291f496032c040c8434386860d3c6bc5237a09a044291ac0e7020d43fe073813321fd48ce018803508b148c61378312a45f157433c8718a45b17dc30a51cf850a473a267c3c109f2133a915c411233148a622c90430206489e04c8180a44b197c911c7d31c853ffe1018ffea4430f1c1e287fb005a06d415350278cd2409a7ffc1bd217e1a9c2c8859304c23ffc152521f868a35a290ec4531b0d486e00787428ecb434482144f58eca13d231bc4550f5218da90cc3c90b99485e2228656a42b13dc8735213850e00b2908c5f72419483e34781d505c13e367c68458a41b1044309520ba17a184a8e3c27f238d4826078810ca38f08148e3435b86b645da903c20306b315842f68fc906b245da04ac09521021734107816aa3b347640b54e3f8c1a0ce471f5177a2ee3f22902c02902d540664cb831712ad19be3379018a4070d3419f8d78a4030d346b851ff869a) (ReplayFast.packedGroup 6 0x308a79cc31b1609028e89280a30c7a0bba051cb290c8a18f479c86ad0c5215842b3932b0b2a449401d8a470ca60aa408480a29e733ce4594803b148e19142dd85610b66159c31e85950b2e4cac352911b0c5e01e47a890729e732ca48818f3926c7151c85d51038c8a18f431386ac9e732ca43158627220511f62b08567007607b479c81c08377158c2b2847d0719028e76985b30aca42cc05181baa233466c18850738c8a194c16f823d20e53c4e131823097af159c2b28f12969f17cc2fb8b4e965327b42b0856317ae3ebc35586a705e20ca41d5936d2232329c63f85c50b664c742298cad17c605fc5948235142544664f68bd726c6158c2b081f726ce1a9c1788faf26da01ac19491111f8216ec2e186530b662a3c88c919d062a2c1288cd11914654db65eb82f10d4e4d8c2b08a871f820c8c5cb4fc18b6618f47e0503384e61c62594c5610ac62ca4593903314b54d8e5eb86a726c54da65e9845318894d8e5eb85610ac6392c7d786ab26ce0ebc9b1819722294d8e5eb85630ac20bc44f68b89171a2a048198a2b022e0c8c5c8511984da09740d68c2297af191431e8e4b26c64d9c5eb86ad07624da40cb9118a6d730c4627821b17694da62b185650c8a18f435684a322ea0ec49b4936b0a7a44629b5c5bb0b8619448818531099610048bc8cb0a6d3191431e86ad0762151c88c4bd791a618f42b085670e02045c9958653054e4d9c9b18e4b13da2f5c9b48197181d4da612e903d140a0c544fc53678ac2158c9b2c07100de16629b1c5630ac2191431e81f51e9e01c41d8826d0d5a045c9a54f138b023c4a9b0c17106214d7e2708b7ea6bb19143298241047e0b729adcbd718220d2460753598c8a194429b8549091d4d5e0f681c0a6ab15842b28374a6a742d40528ed2a6a31ab41d88f4e8ee303dc3b84eeb8b761714775534f8c8a15842b1863d03d61ab49a6c3b10b314d2e4698700a693181c1c39094a02b19a415690149e670eb479952138ba63b928d9cd8f1c6a147c7174e618b6246ca3f7d2131cc117263f785c90ff14d1e33f86f5219d4d162ca859700f1458e2d891629c4338b468283df1c414d0e67f83e71c354d067188e2507be34228d4c04f009611148d4533f8d12111499c533387824cca99ecf17132518ce77187091ede18cc7c5533b80c6017c257515b85b60a32343c6050d0e48fa5b0c3a3075a10021c4c03b22b500a6014838896b32d6427484ef16e92d665b084e516b12ede33b8331176d4ce6025804f0931476e32491da9aa711742318d52a00f03bc803533782ca395231bc65f0c6d4a3e222928ea66b103c717503b828640ea999c60b081549ee9128816a3d70e841c644d38d7a47ac26942818cd21af422285050d120a0493d53318ce61b6a997c647098e1b927e7c1d321293a3e21f8fce87b3036474743d387b2167c1e9532d8bbe48f287dc0a704591ca6961872920890cce19990fa8b5f156c2ed83b50b5d4cae0f881c0a3730ee48dc5329811200b282bc5d920ad485e35e9216a64f19a401d803905552cc659b8b30a64b00140d75323808a1eba2d6c3c10b594c861d2838aa37717a48dd531f8bb243ca98ed31d1c85393626b8e4c9f9713fc46986e49cbf0da49618fcb1cbd2b462758ad0a63b1ca4961531b8162100a98cd247236f10d48db53178dae4c561959046a6270e1420051c187824702988c3310f81414624e9050a09f4a7c1c38fd5209e04747794e4f9c9e1ef481b4e7986d239e28d0cfdd10121e84405878d087e0da47f691a10a32115297ec6f725f916b61c28363075216b2986c43d26194c3e21f836908b14136072812b20994c3624e8454a617231c984d2250f751d961b4876520891ede2e88369076e231c20a87b69e4f19dc79352698cea49a2983c5f50db143ce21f90f2a60b104c85588051ccd4a0e94190aaa60710fc27190f2a45310fc914530182a63ae297fc5d321553ae625c8eb9258515f602380450af94bf62ff90cea36f17f427886d28fa313bc8db87d0a5db0ee497652fb84f21fd297cc40f076a3f1a869c8c721a6411297bc3a307193e261e08507099518c62ef86350c623e247b752f59d9640dc36b87bd0c6a4a827a3c5e91e8d4bce10e8cdca5e303dc047816aa5df0f7c6a45167875e459a976c5fd1f7d4bae2fa8fbea5d3103c2738e66a58f103c27383db0a2e12747198e2d18da4b1a973c4e90cea3c2a1ddc3bb077a4b32361c4130ba6148440286c2a5cb13b47bf52e3834a0a32970c2710cc61fd296fc67725bb139476e50df8cee437a96dc3af1f5d4b6628784008ddb19fc37647af83b61eba846c7410ece423296bc125023e1a0c85052d59ba24b4e68b84531b894b4606b826ca59f390c1b487649c8b1fcc26c8e44a59b003c3a781589fcf08347f34f43888213b47a14ee19dc21ca47ee52cb87360e748d050bf8406098c85f4e6f8d7e39ba80dc65f2035470621291c0815f0e5405745ab80be16aa822c65f208915f6339857ca587196c7c54b6f89ee2dba721c65f1c8545460d091508fe713640b283110c824b0c3f952c98bb64662963c3ad08614b162d886c89d2717bc36646e98dca3a4c37452c180ea4b027e2c4db0cd90f5e7e283d6a49717ac925519986d2466273cc3b51cf146662079198a58716dc36752c180da10ca309c5f70826184a95fc5f30c25)))) (q (q (q (ReplayFast.packedGroup 6 0xbc388870715721c6c0e5800901351c4e0228c272276066438947af8f5e0ac415b900717e527f62b08563072227e463f47af85ce0dc45ec8c27052e04d489b8045056a31fc4fe87af042a22da4fec5610ac60e444fc475b837631d21b8c6530c7a0aa483742b583be015c02989fd184e06641a48c45154a1d6c60a871b06e2072c5f982b1056a2b040a08c6501de03dc7928bd91806145c092845b20da1cec3c3849f18f209042a38bbf017e31da3adc75b13fa309c55d8bbf017e31dc55e8abe95830ac415b8ff317e52afe5528c15016e31fc2a5862d1c76065a55ec2150526416255dc241067a3192552c3450176452463249fd93fa28be1a48c4493fb0b9c32985610ace18f479f906f174e0aa41a580c5182a31fc63b81470a963c924fcc1f50c521662442cb8d1652315c42cc34f18891f8e10f905886e3077c15b81ca865316cc31e91e6862702ec0638bbc85eb17d42fc8a2e84ab2fb40778bd28147028c49d82f5065616ec2e282590fc609541b883290ca6221442c896f06260ba43b88bef057230ca3f1c5bb0b8a3cd212ac3290ca64c9c17a832b014616ec2e285610ac6159c12a8e8104a20964118826304be098479f80491fb6392c6218f0f06e20bd4194832d159e0cf45d242558652194c31e82ab06e20bd419580a30b7617143f1804d16520954519831311091f8e19486530c7a0aac1b882f5065616ec2e2825104b2012451987e3110b0cb44cc43718146261217ac0a305ea221431e856115760ca432286ad06e231fc1b48aa4916f18a44fc488581460bd445b85610652194c2b3863d13fa2b0408b932b054e22124fec0a30ac62af42b08abb0cb23b840d489fd04b618a455f8a3f8be63b3a4fec0a30652171432985b30c7a08bc15389fd064e28fa5f8c6450ac2158c31e93509653158c2b381e703ad28ce01c85670aca023c078802c93f34d9c6f0493b8ac6159c452c1eb03ad228e0bf8f7485eb0ca42b082f51146006c02f8f45114a04345e148a385ea221649d8117110a228c4fc831712422932442c321062a22144908a04927728cc49d8a8f062a24845824a3386462ca2357c653264e18f49a942f58146158c31e83290ca60a9c74085bb0b8a15842b382f500c6018402481c104a6098c7a742f58652194c31e82a9264e17142d98ca706221abc36082f51e2646ec11990b51eea09049a58c708d5f194c2e28ca70622028c2b1863d06520a9c74085bb14662c1408b82310d5d28ce65383290ca618f415482a70b660c5c51981170d9e08c40bd935a94670ca432993270c7a42d476980a30ac60a9c74082a90b8a16cc51980a51eea08cc120900718aa30d415b8bf0994f0ca432993270c7a0aa40788ed30146158c1538e81011e028c2dd85c52336312619d8258984701d403b82fa971b158c2b390fc9653228c1928319195124ce5d38baf08a62e721fbc1f323c10ca605185610ac607dc35586a706520fdc8888e4b1f5e4d9c78783af05f624cc1508b290ca618f40bf8e850aad2ca62e285b3046a09b464e8c7f176a4dac1e78a12948f4da4624493387ee44449b381f71c963c3c52349218b8a194c88c43f78d4e1aac49083f7165219142dd85c30ca2158c0258049009e24cc202849511f2322c4834b299652158435386ab0aca0dd416a4b29924216540fb82671d3d248635383290b7607dc2d9862f085a17142b180a30ace075c128825318c60cec2e286531f360c42194c6a70ac6028c2b381f703ae17142d98329124224945948b8d268a0be48928a81064228ac131822e971b16ec2e285b304ce094c069862e96530ca49b381f7171e1a9c5948a2b04da43c2594c3290ac62e345c785f30ac24d9c5c486a7022e2e445948e83069a307a594c6591d9d0fde2b0856307ed0ca635386ab0ac6028c2b381f703ae16ec2e285610652094412c80d11d0644541fbc3af22590ca62e285bb0ac6028c2b381f703ae0ca4594862b04a6034c74185950d4e1aac6119129194e307c28d8cb107ee144a611c14322aa460a594c3290d4e1aac88a906b1dd50ca635386ab0ac615847d79367075e3a0c88a40a381462ca431e86f90b661b22179c5b30c7a1b22118c5610ace4d5a051c0a3165208c461186a70b2a0bc41798149021a455406b83289e2700dc2e286531d660c4417a80a502123b4a611d35518453bae2dd85b30d4e18ba654c5bb0b86194c2d98a4d114a46744fc4c238146291e35586a705a90ca60518231006e2ca42dd85c50b6618bc06c8b471e950bd618c832514090b568908be2846340f405182f105aa2ca4051903d06520bc411885c50b663c4c0518b290b66221c17a42318b8a16cc16a8267046227c451942d5842a0c9416a42f585ea32a2313c0dd0c5d028e051935b01462ca43138629183d189e1a5862918c10b565198f39151d028e31e80a30ca62ca416a82a704c640f44f882df94660c5c58242d5948e2ca49b68b290dfe291c322865305aa0b7c0a0819700e201bc0328eea85ab2ca437f937101460b5431385950d4a16cc2e2822f0ac215949b9814702f205ec0cb80b706e6317c5fd8c2f1896328c63d8bb1192a308c021813104320e6c89c53738c7a194c1538bc313f20c9454753718c8a16ec2e2865305c205040cb80cf04a54db6322863d26da4dbe0a786aca6db16ec2d9862f01ba32a2611c1e103c6) (ReplayFast.packedGroup 6 0x24ce23c8c0e8ed7152c2a08cac89a70954062808718322fdc6488c950a5a24cc64c425584aa2eac269876b010e2e8449d8549176924ee32286510ac615942499174926711840008561137e0da44ce476b810e2a945d0464b874244a2269c08717421dac000836504aa2eac2698bb3222e24ca269c2551756021c5d080b70c8a194426f84d324a2124a269c00106ca1914329864b0ac618f47bd83a3126509565cf80010c8a19441bc835312762e740728a2f09be119c24c8a3309a62aec5cd83e704a92aee233800106a602dc7cd83db04a9134e23384df00020d4c32286510ca618f42698255137a138c4dd4a3388ce2e74072800106a6021c5d0836504aa0f745d68547126528be49d808717422ecc5198a2f154b14b45d84a3380020d940a78932945f021c5d08a19816e065a49dc08717421dae0bd8bb0810f032449d80870ed609041a08c66927711e4043425580a6015c12a47458532412a3a1c5630aca464a23cc3af08f1095612a811286ff0d4c1bf43138e8a044212ac7430f0a0dfa043c0c70192194432983131276311c0248087006e3b4c12a810f189605dc0bf810084ab2fb40dd86530c7a1914328911d09a6012401b80871da60954081800106ca291c625853920ce045c26e49fd872a1c5a4fcc5610ac6440c2cc41e98b7617142b1856703d2075c74a82c501be2d4a49dc0c701822e8a451c13b025a2fe2442c047008a30e21a7c34f190d216609c8c5c8faf0d2c62c476b81921daa3d7c24117a11dc62b0856313f10ae66098c0b047e30340718bcf17ce0ae484c87310f5d1d7e0fb8e9e8ebb14c4928475b87b613ac930471b8282065a23cc5610ac618ac7a7434f9946118c5fd4001a6aa00021a2c53719390ad66558c8708ce2fea10dca1916a900360068c9907be32220f1cbfd03c611742308bf483c732142338bf88377012c07b81ba801b0f8c1f38c82800b41dc04d400382261d1c3c3849e800331ec001800117b205ec60a8005027631e429d8c7e800b00045ec817b182a05fc5d38175180600148a08ab90ea6030400185170321000e0008bd90006078c22d821b18f200342448c75008e0e5c63d817502f605fc6018c15174e04ec01780c1000a45043908b350e2a127c28f8c7718fe2af43538c56855303043ed42978c8a1944118c04b009e125210dc1e3000611e400641e380022f64865800d97e631ec0008bd902ea05ec601800d182904a6024900a801b04b4074800117b205fc5d3807f000a4504390871d0e821d7c3a4811102b20ac418a834b110a315c61b913320b2309a001cc7b00022f64001817b182a31fc354834e8007000c63e800117b231e428d8128800700045ec800318f205d40bd817f180630545d3813b0019072e0248a32835f158c2b291ea8007000c0008bd90c8a19441d6814b095e4ce4094800117b205fc5d3814b075a12bc22d8175180600e4329863d01821f6c5f980ef1d6a3dd479982f718ae0a9c09c81ed1d5a0874622400398fa31dc0d781cb182a03240018c0303c62fcc15a87da83c7072c60a81e3069a0d044fe8c4483c700045ec80ef0072012c00188a2839700040bd8bd8835f31dc63e800117b21474094c17b182900367568005842a087c10e8c2704623112001c00102ea2f62000c0010396315c08181e303c231141b88c26800304a463b81cb18ae04d40008bf301ca0014083873700061d84065871b188a30dc8398b28800b072c14a8c56800703940218c770396315c09a80310ac6159439887370e7a1c5c1c8839518ea0e3422d811505620adc49d8c36800304a463b81cb18ae04d4018804b0552000439b800500062efc02087110eba28bc613829720da041c60180e3001a06bc0dd821f174d06ee2b38565006e4ca2001c0010e6e012c0e58c57026a000c613803b0ee2300c0738107051e4492001c0010e6e06ec622812918ee0014154804b0396315c09a8031052e41b40838c03000600343b88711006e1d745d3821b035d06ee02581cb18ae04d40818371184e0a5c83681071806038c3b8806726ba047a002c1cb18ae032c05f8c4515762efa000c12918ee1d8400080cb017e1c6c6228bbf047e30da000c12918ee0aa40e58c57026a00c438b804718ea0e94018812918ee0aa40e58c57026a1c5c0208bbf008e31d400280010ec21c8c3cf81030ac615941c581bb07b60ff463c8c7d0a32107463d83451882026c6138ba706e205f49ad434580822efc0228c3704ba08fc62242a987220e741ca875b18f104a60e581030ca618f415481cb18ae04a460a8859025230540e58c57068a1f5c5df4345868a27f61208c648faf04a460a89fd1806039c0e58c57026a2afc0838731151202ec3eb41298396315c06e8b8d025230dc594907302822a940cb4b8d988a072c1a48c56945f072c62b810306e228ba560c07f0186026a55fc1cb18ae0a5c8928c2693fb2afc4fe8c14957f072c1a7cc57068a0d3c6328c45047a04a461b4abd8ac2158c0ec81e3188a18ac1d78598954b152c63f49fd82e231ea3d7c299020d1c6e63b85610ace032c05f80c5188a2efc5d38f3f20ce309c10a90a28e2714bc2574707817245ca15ac45b0ac61594230846718f24bdc63a41cb8d4e31fa094cc7f039604a409c813d182a31e42a48f2483970ad43d789fd03be01142b085670e2608c479f8215174e)) (q (ReplayFast.packedGroup 6 0x177610780b3012d15ae20a841115a50af60088f80855b0044621406b8022012c75840679bfa333c1e78df480cb19fc37a8f54807b332410f8d9680774b243c4924680731994426403794da0642008c011007a01945a0803717b63f2401c803b116624d449491d5102e1f4c72188e48077019401b8c8d17b600ec18c88ca807701940088b41191a00ec4018e4923aa0c64453403ba5860c6445d4039937e00de0358065006e197c32d8317191a15aa01bc06b00ca2d0400882ad04fa214c79b8317114e00dc36a91d510c500de335806504fa231445d83690bba156c0088b41114e19dc01d8039054a0b9c1378067006e00f440b881510261f4c3b6882b23ae406c15e88c3043e086408784d9198a2dbc792818a90c709f446585891191217e37c90f690a70c9418b88ce855b019433482ac907f16244c9482b80221acc137827d0fee10f4460406b80ca01ac4408319191a2192035c01100ca2d0443186770d661b043358c8d10f621942ad865f04f201ac44d887f0ba2475440b881510261e343fb91d7087a21cc4378e5d10d221ac1b4922a80d7019464688651682218c444866b10f6197c0088f2709b621da032c011107e156c32f889100ca01ac429885f110222544318677066209c426c887323ae204c8ea86d510552256448885310be40f418a886491131364439485380d626fc429406b80d620fa032c83f00ca01ae98e8323111101a62fa861480cb224444f8853137e24ec448889b107e0044033806500d201ac136887f1436048444a8865065e4c1c93d886894372244033806905f6218c1748d1b0d4a37c249dc891113620fc2b4806900d6166244fc85f137e227a44dcbdb11020e362f3838c91230c844484895841a0cd484f4891842a20fc0328069064a227c44a826d11360974444889b00ca00f403583691b8a1bec4488439082a370244ac325113e21f633286f90bce1b2241fc87d112a19ac41f889f064a217a43ec32110fa21ec19189bf125121f6335883f06462202426c6fb1f39210e2fa8ed8907f00ec01e8842907717d476c88379d9a4752415c87f0b1221f2412c3311fbd1ffe11e82e08c6b0c341418efd03aa1a3c3ff40b58c6a3c2a00bc41521d5004e10e8d94802320dc0088013002e32cc41540178cfe1bcc00b901d1055005e30680b50dbe20ac0328069041a4cdc8f1401380260c64377885280270bf403380650c1a00449a3801680230044659806700ca004c28b8017832e30847cc40158cbe2f2a009c011002632cc412401399661f9433f86bb0026005400b883f10a63e4c3328fc11f8a113c5f240118de62134377806700ca1bd40cb867f0026004441d84df203a05ac49d483b9076214c0338065032e174c94181531277137450d49338cb6174c87948338ba620ca423cd7d243a342a3f9c20d0fe5210e3338fee906f019c032806900d64562419c4e7260920be1be8ebe8ad7231433588ce816b01940088507016913561d99020800b01f405c800522e5134e32f8f90871b1be436641218ad601e426f8e3f22aa134c8ac86b309aa183c1e08833024220dc2748675087a20fc417884710860e3449d8932871b005c26f838d080210942cc493b8ab624ec34781d51c861f3438c826f04e60b9419a882a908f183c5238587108d291e33588530bbe005c2bb85f9071a10042068425109a43ac9614833a4ea214c81e8825863220aa26ac83309e620dc22284eb107e137c412885309aa132c2db8a46904b13ac41f84f3106e48ec275883f09e620dc4158e4d0b8628cc18e8824948f1bec3664a338d2219a413d9216945f174c77844d389be38fc2b580791076134c8ac84f1106615ac03c903d1076137c77e8e3f22b2211c415893b0aba19cc5a0882504e6475c4098a19865e1b52335c66b249526fe10185ef228524ee3318933968220922b5c4df1c7e15ac8ac4745809a012c32a864705c9172e02680490b9616fc12c456b8ad61d143b5c83909e620d23a2c04f0096137c3488499088a1a2e41a84f1107915ae02780490096137c73a83c10ad620f427291b1108115ae41c84ef1079134e8ac883b09de20da20cc09d07be106216ac0d305a90fd60f583a50afe166216ac3a107ea10ca15cc68b1ea909562ed856a80a7021c12a805317ce05f45fd412980020d9416a405384aa021c029817902fe3072029c255010e014c0b781771839014e12a80870ca2194c080812900a62eec05f80bd12663062029c6510ca6040415c825500a615842b3814f02fa134c05f80bd192a151c1d684af08b6312c79f8be10e8a30ba269c17d02522f1a15cc25509a60ae43b5817d178e0954269876b02fa02fc23c8c948ed7021c1a242b98ace09542b08f3f010e014c3288653025204040b782410571134e04384d3068b306c1a28bce89a70954328865302fa05bc0808129189602f45dc8345178904a601b85670aca04a21a2c45300010956043800106ca095406184d3068a303c625817b148d0d1623c83448c971914328864b09290d16269834504aa031404380b7000230646488197028e114c5ee44d389a6095406280871832053c1a28a1889a702dc1a2925104aa030c0438932868b0954043834509a6151c29c8c1c89a703140438c190a9232721a2c255018a021c322865109a6125424984fd0e860d1460c44d384aa134c06180870ed6) (ReplayFast.packedGroup 6 0x71c777406d80da0bea6d0c27b05e20aaa6cacd25053236826bec5d5082a186a31ac43f076e0da482290d3066a1f5428c878f07a10cd61b48f8f2089023e304820d066a0754186863523ba023c12c4d4780ea3fda65bccb7079e349a6a2c1f103ee0aaa6a0cacf15fe19647bf4d1b8baa105495f4d0f8bc63b12685c4e909ca2d6a590cb771ede2c82667c2052311331603f8158997707cc0f7822c817302e489f4cb182620e5c231849e800704c40014ca98622426c329828b180528b626c8fe8823b111472d8503023a28b2653c6ef1f0916862d285a11e553266026819f17e532362b086670cad322656a84e51f990c4e56a84e524e100260ee908d0e5a02b4003800906252c0605c8b010e0d1b6e0f682a68b4f19dc56a87bd09ca1acc21f84b30b4a169c36d92e110252b5627288190dae139440c86d909ca20649838ad5193219dc4c084e5103232249838ad5193227942fe867519192b5640c880d09ca2b5264ccc9909ca2064644858913cd32661c685170962137443e881909ca4c1c64489e51df61b5c3e08675130232364e08efd136932262fc93309907156c14c829123e215ba63ec4df1c7e31f263fce6322c1305604580a883a70ebc21c411da69207ac0e983870d1e181c91f8c15091e4a7c08e8145175a30d42054c7d89ca13844f48c7d1dfa271263ec4e309ca26e2337d1c5040e09f433785ed037a47ea63dc67f0d5931e6960854e98ef07bc17d4c75885a3f0a620c67f25f90f5e0178035076e17541eb8c4098e70cc49334c7189b60e32633c6ff1e7a309a3dfc7bf0af1319695191ae98b303d486e4c578d06485262ac5ef1135311e37787e4988b1e944214c43a1a23962620c43f246524362ca81f5121930de32d843f24661e9c3c6802f006a177c8214ac183de0abe0a182ae91bf030c0ee88df158107a685182990ec21cdc44a4011802207a261ac0111e6530ce008919a924300444904bd780222f5a613c01126890a0600882808fdf00443f74c2180223faa60ac011209d303e0088e449807004480942138022084a5fec01123952fee008922297f300449464bf7802247925fac01124412fce00891cc97df00448524bed802231ca5f2c01123852f760088f488ff700443fd41678022059a046c01101191606008858097b7004485944bd802212f25ecc01121052f4e008900e979f004482d4bcb802240fa5e3c0111eed2f160088f78977f00447b44bbd80223dd25dcc0111db52ed60088f52976700447a54a038022280a486c011121920060088800975b00447794bab80223b4a2c2c0111a1d00b6008802c80f3004403c401d82da007406a80db019e40e43018bab067646ec1848c8104a63a742c28e80975740e4301801d01b60374067806f0de618bc2c485b9175624ec13f9052975740e430186f30c5e16e41ff8252803b00443349039003a4d1417c814f1d36232c324833b0de61ab200ed0390c06163c00e80190036017c0cb816f0dfe2eac8dd932a9757320449d833b02d619248674ba78022193c1458289040e404a5d2c4a30dfe15325d1c55b0cc209c43fa4b9f80220eb47914b9d9ca645822d6c4450b592e6e32f91a0909b011c4264b8d8d6a3a3a5aac27d20292d4e32a91da968300cc9914b318bb648e2594c51716612bf632f931e957f1b447e54abd88b64b1a3e8c6750fa12aee27292f4954b196c8794a6d8cb64c0a3c4c4110f11291e35f8fe693f30ebc4fc475b8da21d6a516c503251d286e32f930e93fb176c96747658bb61d924dfc5db23dd24ee3348e86912b04ac44a493581ce45321bfc39306fd24a613e82a68bbb0f0c2ee4635866a18d2472c4472521233e2839332850f0a1c90f42ef8cd20bba465c6691fe923263348fe2918b19a485a48c38cd2431a460c505267d18ee31d863d0c7e18e4151459d8cb616721e2c5b707890d0e1a18afc917719a486d48b380220ec40fa8a2c914f41e428e8b00912b0394083484d819227f2369c3cf1099002e09580e508ce002c89742e5a0320b7618c8325128903ee17282dd01f6474232ec049009e197420186d30a1e013c024885d878246ba369c85d0092013c32e88890806137c72e8831107a226c42b86311d963c5c369884b0be2225244fc6651dd1226e33286ce912b1a3491f48918b1e24e2444c5b10b6e101232ec85d0cba210400f8063106a21144188373081e0da4707486f8c7218fc24a468b997636041e78d7c8cbb20d4418884109d62244444868b10de144c413865d1f06126c43f489190821584345804d009620c441a84eb266a103c4378d451b5a144c5198829056e3794354887e91132104345883509d6215c444851310dd22267db804f0096111434186a5092921fe027804b088a21fa440c5eb05c521fe341849490e7118c680468b8a221a2c439487b9a820f7c6a3487780be01740cb468b8d1621bc41a48738a22249448b88f909c621be02780491c410ffe2c48e8087f70ffc1fd85cc855719a41554125819e3a0a08fc1431cfa41ec08f812509164282435c3db0eb6498427189d090d300448b3478588ce1f6a005c72f0f0a002a432c1ef054243e42044863873200d406481390e21214e27989ba813f087c04f484d818245b2415c5f70f4a48323c4c3b50bee0fa2153c669054d19ae0a18fbb25ad0abe16382af0cd24b5a089c1310225))) (q (q (ReplayFast.packedGroup 6 0x31b484786ab09be32dc26e82450d9240d415f8de1038a37a265bc3b10aea062a5ecc67f07e9222633f86a507eb183437340bd92da250418f895c801302f400441018d761aac0fa8bf10c1a222206bc1010a62149c0c290cb030e1a9428b852f07ea035c25684ab1b4618440508e2f1b4a363c6a88db303b6378c5ec8e149113035c25684ab140634f48a9801f040608a490c43f59b1e0d346ea41018d4a18448478c6d07ea09b473486a50c22423c63683f50fca3fec13682030c1a494499d86bb1ea606140c084dd014a08a425f810087eb18446368f4b24a21a9465b8e7f231e199426c86c9206a14342d885b9076212bc0a5818120ce22241fa82529bd300f44a8894d129e1edc4a34cb7996e141c3088c6d1e9649443558de8996f31b492886a509ba32da7bcc2991b2d3dde1a58df0996f1aac65b8dd49eeb1b8c2e64d27996e349a7b4c60d23553d4e0a58f52820304042e6458d8b1a01e27aac5011ea70ec42574f4b875a10e2049c253012617148404f49811202a279cc4c109b9070607a829f0382195c015844e81c33a1c12580e09e6f010c69f4de19d3637841524de59bfa0cf46f241018ca619440804f359d360a9432982229bd3359c4d7cd1f1bd210444d74f039ad20d246b84edba0620d0c1a38dda9b6b31b492840d183ea03426b7d1171db5359e6da8d669a27344c6b74ed984c2368a745c5b30b8a08d273ed2af168a4abc2088b1c9ceb16cc2e282329c630d346b34e2b8b6e3ff22e0c5b10b812d3e2fa8b4e9bb345548a9816a9b33183412942238456088a68cc945063a255a689c34b0682376210bc21700090a4e68c82950526344a68ccd99053234626f4cd1f134129863088a6108264ab26bbc50502d535be6bb833d1add0b3e0129204851b0c1c32b41a383460b3c146447588ea160a080c1011755378e0648043025a46048914db586960d346da4d679ace0d246b741a58d76195c92c85cd047206948ad4da3809a079c03c4d73819e1c6a6b5c4150826235a049c09302d535767158e309ab70bfc6df40d18092034269ed1530151349e6b6834b1b750bb615b82ec9187230c3744d21975a39d268fc4150826266a68dc0bb0fb5186e0968b00819b01240668078855707b40f982aa8c33064c0ca80788b37186c2cd86189983182491f4cb7869a0d246ba420f9a36451c7ca4091841e02441294b0d9cfa3a04744411581ca0452537c21d1db1218e39988628127024c1294a6794ce29ba372c6bb0d7a143a365cd73069235aa363c669053e195a112c22523f91a7e1458b528c4710fc644457f80561a7a005c3e7001512065868b1f248e2c6217dc1950b090b16741936f032d0afe31185ef04d902be05784db057d095e717825719b90afe37786650cfe02bc36385b10dca14c435681f7029a3f1415f4257879e3852057c6ef015e053412b81970cda01bc15fc7e505f5095e66080af029a1b2c377867f0cca1ae40cb906b02f605f426c807100de017405b80dd019e1b2473f887d0b6216cc2db85b90bde1b943738097023e34847d7857f05620afc81482c5038a425401e84810a1a0f6c4a382571b46349c6a481e91b5d095e6ae825708a632da12bccf51ab6347c69e813704ad357666c83cf1c2515fe33286c90bde16e42db85b11cfe44041298e9d0afe3a2c32a83630ff5348602e806f18da11dc2378475057e0d8c3fd82fa99831bbc6604cd399da0f7c6e44ccda6820f8c1ee8cf8815f1b2c37780af198339fc86646cb8dde19940b886ca83cb32d41ef8cd2815f1bbc8c786ef0cca19fc356814f1f621ae40cb8f2502f605f4037805d016e037406786c91cfe21f42ba85b10b6616dc2dc85ef08b63c0c04b847708de11d41b190090ff607946f4803d198234840578349199934861a48cf0815f01f404d8721015e1cd46f18d21126a3572660ccc919da37246aa80af227d00f6660803c9bd337a46e64f338b424032795d2c50dcd3c9e2208fa91e852d962518b649e471754874468f8cd2158c34790c49e2715442a68ef3829a03744344eeb840615842f685cc986b012461a4ee981d20e740014edb8b8616ec2024ed9806241f2769c04d1cfa09842c580789d9f03641d38430922b03948954575829e12ba1fbd30b12a106861fb8dee804f15842ba8915004e06848324e73893a4b9c2748e729d8b183c96c4ebf89de231a73ec1a303ad28863688a1d1441285e2078a16944339f45114a1d944213942748a1c9443289c2708a20955b19dc33986751559285620a8a149d632b9c2708af09d2b147c69340d181a201e265fc9bb197e276a747c2710cee4032743c04d03d601e2742cf9709be4c2a3adc5170eb5310e9648369188539f62778a1e884f109c21080789cc716dc2d88049009e102a533ce6309ca13a45334e6394e213bc5344a6f950229dc2708a6e998f197c3318a86997f4a144e340138026086410f8cc68027004c65f4e31a12638c272dc65f0ad928562088a14959711840014ac38ad62b2c57a456b8ad62b1c2098ac2937726ec4e884e1138926ee27484e5137538ae28e851b1c55394e2dc85b11e690aee33b82ba966f13ac9834b29a20e13ac27489aa84372cdc10d475b8eb613944d6421b84362ca45bc424984920fc42e64e45a6560a9a6fac66904fa46326d0d05d1d3a36826f0c27f038137065c687b89b5b) (ReplayFast.packedGroup 6 0x434a25dc9d70bea271c25d832114d112ee2208c2910263b8c25d83b70642294a511cc5510fa288c57c83171455288e50e831715d22b745638ef5151e2bd250fc5f51db928765148a23143e28745058a8f8bea19d476e49bb9842068410d8c55131e1d6618b894e8a3b156c35b827323e239620d0c21b151e1d6444d85ef0a1e14744dd8e331b1a2c941a581a0964b146c1a68dd2951f30845474b21a46e4142589c4151ce52a3e10d8759151e226c2f78b0593160c5c4a54ae7a6ca074a547c89b0bde2a3c572c999062e2562547c89b0bde1e745478ae5065622746d090cb21612b9627486750dae20543d08ae5062e26445708f9e95cb25447d0894695b709ec17890270d0a4a2a547c4e90cea226c2f7879d15b62a3c570c99106d2261a56dcadb1e161b5c56fc32f13292b6e40b87d3151e25744c88e5912892a3e18b8a4d862a25023acc87d043518b65a48b8e8437086c610862d0e02293418c83230eb22574814833a949b1c043ac833b205228864cb831512d90c0e18187f68c5b086c610862c8dc70be47a7451d8dc6288428d851d1c4d1b8e6c38d8d0a323602316c2e504361af4371860304c6080c8dd9157211218b483a8c9904a51b8e10d86bd0dc52886716851f1c6527fe6c78e350a3638e23accd8f06823822371d0e70a2518b635e8f068437086c380850b8a1e32fc71c421b9442086c371862d0a1638e46c6834d0c52374a316c50f0c591b8e50e83251e5d18b67198e391b1a18041ed861106820d347038dd30c5a38b4955824101920e7420e8cdb173a341210dc6e30436142c6c6834d04c6374a371c9ff1442143c2f48ba71fca0f6c65f8e331c72363409d8611069a374c31682411c5a1b8c1ce8759083928864dd850f144238e2521c0d9182928867198d8d0a3e0d34716862d1ba5284624e8d0093ff27fc5088aef15ca2bdc5828b210e022b341db8fbf0bf220fa508caf713fe0b7c500cd0b14022dc216fc2df16b61274180c50f1c650b7e16f8b71065e0c4c58942df96421c0418a830105be2a3c85f8b97093a3ecc597430188820c5c18a832f0cea2b5464487bd06021f2c7ca85a5201a2964508865f217e2c92500c4e1144127fe57b865986320c941918b210e0227fc56d8af1140229142748675217e2bac32c85d920220d0419e83311ae20bc454a49ff86322c843808323064a27fc5738eb1149a281485f8d4093ff0c8c19282d924d2290c4ff90bf15be3f744018e491e2e16245704b219b1e38d428d850f1c712bde7c78b2115ba2be457b926915d12c8618c8b6316ee2e442208675065e1b5c4098ee316413e3e77a83191e5d3bd616c8af89db717a477a45bf8b6e16fc3174b51965a103c5a8434386863b6c6b84aa7954e13c45584f3389ca10fc7994e0d872a0e64706440b8c02102a48cc91906d2236a7c0c505233d167633b833104e216723fece4f0ffa169440986d89eff0124027840288af10fc22b4f7b8dde32ca132c26504ce01e27b3c26904d601e27aac6f319653d4e2c789e098e719dc6394d838bf2360a7a7c2f700f13d2e72487789e6f161c4f24f358662169a76cc9a5081e26d270bc09d20ee1c1a5a4ce171692104c5884ecd90d638e2387c5d30e1d08e611c82430b9939162fa85f313d1385e20a8b48914f02044534de9975a442242dd16119d92126074912a8afb216c2be884890d721ac930875b13712e9e3298ba6914f032445340fb8caa03ea20cc39508311a7e141869e857f07d415f4d6f89ca4a12429c4f110a52afe3448abe996f35bc65b41158256045262bc4a318ad0a06460828091cb0efc4724de18bb648a26d2c60325311066062841897eb19a45fa4b49969210445914d838ce63b7267dc5d314d933360238f368b7b16f42e3840a834f07c40d34cb98c72497263fccdd1a5a341c6a88c7f0fc132de2e185bb080d28866858b848adb482c2b64a1d944228745154b6b96d6418c9af8b8897b33b24766806894c316c42dc82509113379c1a58d8284bf098412f80788dc7032405d8cfc8dc3059428743c38432087465c4209878608222c1d0af0c2d15c62e885d712a1025604a8e168ad71994364429f999a4d0c9a0428d817e032c67641c18d56349a06bc0c3018a3732044c0890d4a3e6204ac3e719f5022606b808902e602240a58f550382159c04480d701e2052c08680950ac2194c3558e448383035c04480f10cfe1a9435d81c1054632cc6d141c18112035c35d86a50cfe22247a984fb012a1b8c078814b021a0a340e082a704fa0b920e0c66901e20a7c0f886570382477c6d185711ecd025604486a50c2202547458e7522662fc204ac0d71112022435286110d7619fc7a984ab09f61b8c078814b021a19a465980951b460b3c2f6865722be068c1168ed90b063d3a146c175231d068e14f810183e241fa049c6e10519022606b86a5034613ec280856b14c21aac35d867f011205ac07e80ff20ea184435090a7020216ec9a7809294c31a94659456b8346149c298818a834b02ec0608cb4834718440d18c6d1e95068e65b8c6d01ae3d2465b80d70cfe1a8435d8611076212bc72590810aea1aac89e86a517b21b8c6d284c70a0e13240b290a71e6a068c2b58229034915ae6b3856b062a29826d2c67f0d421aec8408089196605aa6d1c4c723b132de06b8da3098232da6d1c6a50d42)) (q (ReplayFast.packedGroup 6 0x5cc48c802d00f632546178bb1187a0f3c04f41e391aa05d40d7c6a7035e44542d9863d0d92235489986d2835f1a9c0d741bb985a147c61541af91aa05fc656413d8de64322071cc05174101ae32980e305e601ac4fc807303e204f41539208827b01ac071863d0c8a1ab429f82f3027a06ec0c5413d80d6038c4fc863d0c8a1ab429f81eb03b2145c029864b1b8206bc194813c80d7038c23c806b05e617140e585bb0ac6159c0a4920905e243f4129413d8e4a04f2035c1e300d6062a0f1c0e3075e15842b18faf085a11e42d982f30b76171425d822f224a2d1c371406b85e6038c2b085b30ac614a426d81770a7e0ebc23c81f71f5e318c2168743232a01ac0f184190faf00042b088d906d223fa20cc5670ac239d49958c3317810bce07186450c7a0bcc35689f90df611e40f885c50ca616cc11782a708310bce35382f288331714329831101790bce07182f3029215842d98563075e11e40fb8faf18c610b45f6874300d610643eb8529030d1f5e14b868b83c620e220cc1f708f244cc0a485c50b6608bc34542f381c618f432282f308321ab2179c0e30b7617142b0856305e60be417b83af08f23ebc5a38bec8d1703641d78d3c85e70bcc07184198a7e2f82179c0e3220a171432985b308f20bcc1888bae8653321400040e38a2e1914329863d06521ab437f8e4b26ce44440718bdf03963acc90482a7071205d43b1800106ca30645d0868b182e10645dd47638696317a071c63d0c8a0ca435686ff2222171432985610b66159c18880e3054e4cac3578233118a2eac5de80b304824d745e88a911825038e194863d0c8a1ab437d912518220ca48928bdf0b8a194c31e86450d5a1bfc9b38e4b008e0e6c28b85b30ac6159c0bf8eb5021a014c01080e301524d6c3b88c25074a221409e8c0717d21f5c0c887510e7a2fac3b181db18592f7e1948bd580020d9489a834b17aa114c62e432991aa0ca40ba8c0a86531a9c606832911aa44cc28b86d38ac6159c61c82f121fa401c42c8dc117be014c1cd8001006a158c2b287170da61ec422d917522f6306c5f38cb1182d30e68998c1097d730e43b18c3a97d32fa40ed8bea9823171432983111d1602f2606c8d502fe302e3538556980f302c0ed8c0c97bf30c40ed8c3e9783194c74485c50b662ebe11780bc91ab1a9c09448a3981a077c60846d38736000401a86d290b3228c6ee413d800200d48bd8c1c808f04f442c8c1a8083011c0208bc08da723543698c1a873700041cc839b19211c965ef87248da7000401a871111aa2ae46488c070da62eba707c1f1269937d60f882a69793152c78986ac827b04f409d8c10801b00344298bc89bbb306c0988be69b8301140218bea98cb183c6324dbd80c6017421c4da38bce4382321c3df0c85122e245848311912b366ff851f1c0926be56689ae8dcb1b946d14db98d7a3a42184c6bf06123dd26d3c5c1045a38ac76181c29ac70adc6b14da38a1e3c142894c8587260e6c64249af935e275a6d0c5ff0c0214426c5c5c11c56101224ac683232e12525d4c5b91751361e3008e610c5d36163a081129a47124c31c865517a52a465488d12979f12440278bce8c7318e431f849299ef0f8c82f438b804a0e2a5ffce271a46114c7074be180022f842298ca295372b0c197862c88f711ec5ff4095812a0f741f18cf69523234c197833115222a6a6aec4a9094e01e22c6c58b0b1935067c387889a7f19dc98c46cf8cf634622e6c1170b9918b6367862c8b9b081c2f785c11c561732036c06f00d92cfe58c840f167d34e678b89e48f87104c29287c50f863b8c7a5482f8cf220ba68ccdc1193d2cae2078b2a8c870e54321456d8ba215b2205c049009e102a685d02104222eb2013c667004d287e33a84ef143d32662ad8e7898ab19a45254c458cea13bc7d1421b8416086a614c6690dc61ab25d3cb35093d2e763d28ede972f118422e8d3e972319243564b8f8cbe09525c3c5d5105516169b285990b0a0ebc2014b258c06098c8e946cb964a1b2a5bbcddd1a720adc6d340ff81fe368a5b8ce750d8e08b25b1c357061506fe0f781be944328845adc319064625725acd2031b7a0d046b44acd9a3e3b622bfcacd16b1009e2bf8026959b35745664b599aba362a0adc74902b528a618b913e817b28a405e40dd81ba3a0a3ffd0f50d0a1ffa5a8c6850cb12d2634286ad0c820b82597d2f31ba92c961a6834b1b712bde44d870083a7037c31581d295bb1a8c34c8656959b364428c8d84958f04dc0834aa9869a0d046df4a8f869a375a514cd1906360c9c4cb4a159416285451445d98bb2494a515c3af2219288e1bb837500ee3ed250ece351aa2118c7114a0181d21d8a4ddc7a525691a7634e86930cad1b3e5a48b5085b7075416d46598cd243120d3c1a7201112ee06c8f4885bf2ab436b41b383660a9a10dc1d104a506860d0892104360b7c0d0863d0b661b3c57b42df834224840d0863d0b661b3c10d86591402158c0518f5b183a0b7c1a08aef24e62b3210dcbd70343086c0d089bb1446315425d879d16f22e245918a1d1bea054c98484b8943b28ac1908a808977288c62a887d113628742e785b909763aa41958cbf13ae4c1c534cc45102d12ee50e879d14d2097425d8e6506220cac1418bd90cea19dc55444bb82a632fc25d4a6996ea2c7c5c38b592082) (ReplayFast.packedGroup 6 0x185c1e883d51a1e096c1b4809912ae083487189e08ec7137c2aa85df081a3ae496181531016405c3d292b3130216744b547438e4a136c46387bd10323fb417647259352136c4f787250e730c8c4b74725a602405a372c683178e11e2369c65b1fbe25ca363c5f91f450aa61548cc8835b06b400640538cc60cc4138843f00a63e8a357c4df09e21554212899a8d3b1fc41ea468b93c20df42c389e68cd71efc72143d9841a0f6232cc85313590ffe1ff82268caf13c44db4001800236e2245c00109150c2600083088ca7000484b465180021b9223dc00108f5192e0008adc85a30004168464580021b1a31ec00116a118d6000869c8c630004521462980023b6a312c0010cb1187e00086248473000411c42d780020b5a111c0010445182600088c281230004048424980020922157c001055d17160008ac08b87000460a45bb800231622d9c0010cd5047e000811e87f700041fd45a38002291a110c001044116860008a328aeb00043f745678002485a2b2c00125ad158e0008da48ac3000475145598002300a28ec0011cdd12ee00091a4891b000492c447d8002455a23cc001119111de0008f0c81170004045423b800208ea20cc00121010b2600082c88547000415143d98002187a1e1c00109190e9600090a08737000445d43718002429a1a7c00120a903d600080f4868b000423b433580023a5a194c0010cad0c7e27891b7193d0bce4cb8a1913cd0bb64f585f505a7437c4c142b58632263214bceb7260d024e00086bb012501562f4820700a908fe4e184ef139d086e13d82e083cf272c047897883c747544ba41e18baa2f620e5c9b70822269a0ddc641172106be330851c82533dfc6f4406b858201aa008c12f0021045e253925e81f7191c07d41078c12086a071cecb0c623c2a070c65f1bc102f611e80e0814719846414037827600da035c1e71da5015635f8ca880a7168c2d040478cbe18d2022c25b1c6101062768f268023077c176400d8cbe0cd2000c00d0082000402e80630022191432885750eba4ce2006c00d00020104027804b0022128c298806a801b010435285b30c7a1b2402085c50ca600440b88311001a0004416817d02f6011474d83710ab22f0c450831f10c1011635580418002004443b804100020a5c027804b002214dc345404180820004025804f052e0d3c3eb4001808a00449b18000808b00042b08563008a011c022801101ba0002022c04500020044322863d0a6a2f22022c0110002150485d80e28003004400088b3008a041c3558000808b24840088001029e14f4792800d8d4a00440bd817d0d5617142d982330ca63a6c31e86c90179000600886450c7a011435680e3020e1dc403a8f25008a18f432286ad01c62f5c0838771074a004445b85b31136194c37a853726b2028c00685591d36432c0298001194632546438cab17620f3c169400d8b8616ec20085610ace3cfc0bc86af20ea2f0c006805514ba49a452f410798be0d2462540e38ca60114008817b1d3605f431e86450d5a150c2ac8921017a21f49b38e4b032d0156000856114b20da454240458d4e32b43538041802205ec094401180221a9465680450ca601542e2863d1d3601042d986c902ea0c44416809f8632215a02ac0410022006c86e805520de011423c80110082012465b8bc3111a027c449888b00aa11e42078c9c813f010402a84790022012465b888d0ac6226402784a31916223a020c055008a00441d88bf1013e0104656409f8ca63a6c153814b08f9010602a906f013e18f402284790b661b2400885630ace159407184a90296137497b85810081038e02a804500220ec41328bf0813f015431e804500220ec45f885b30d92194c256847d1ece0a9c49080bc810f423c136406b856a1f5a020c0410002307c64e8c3117c6302463081e110c641b202ad35b008b1aac008c01100aa01ac0ba804480d700445ea4045808a004402ac76318390116008806b0ac2158c0228047a2062b9a022c045002218f432286ad020e18a43b89111074a021c04f88b70082038c000839b008e085408b8e8b035206bc60d8c19182e03141e7914f06a6204439080550f063b8424e8b2b22d106be2ac81090f5e2ef2020c041047e2212043c107002218f432286ad116e0044022810702fe18f432286ad0c5244442ac8109177a08fc04387af1145021e008863d0c8a1ab40838771074a18a4888804502fe15640848bbd047e221410a839b008e00040438c191742031489c4087802218f432286ad020e1dc41d28629222201140bf855902122ef411f888500020e6c0238035010e45ea083c01126b5027e0bf8045802218f432286ad008a0f640c0404580224d6c008863d0c8a1ab445b863d0c8a0044356862904b6194c74d91251786011c0358215022e01141a2839b000200d404391310e7206ec07381070e6e1ccc3b0809f03c2316a04fd3250e2101162b0856314f229ec53e8a7f0cbe28fa008c09f11aa0524008920905e2158c2b390fd039616ec2e2847904a500463538cad0d4e235404f817f22663a2c2e28653062205242d9863d075e1b2423c8011189e30fc02281af021202f2022c045000200d4025804f10b20ca41a68c0117420f0c46f41af90d2034c5de409f91aa44cc0a4806b000215842b185670aca06bc0789209051e0bc487e81e3224e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x204c3d28ee30cca210c4f98a2d0072294452993190f961354527445187660ffe2068ec487ef054c31142b986620cbc4c38127a07a25ca07cc12701f20ae21f8c6ef1cd10e860da86e487172cfc20a8413160d02f619889428083010481e80bc86db0c8c4b1896f05e713bc4b040bd83c602cc29c84a3095612b40208b5b20720bc413d868502fe432c05e90b08083135c0f180b309460104044838b09361ac4179819d13a226a44e28eb91cbe4b0c21f865b02a6278c404901712de40048be42f385e62612020c1e30166135c25185270a76126c4c0836d00ca3f44020438b89ae078c05984a30a4e14ec24d838b00ca3f44044898100832db44e689c1136a01044f2438b83c602cc25184d706da1d0c32d82f3113a3f7a1b6c9ed139a49a44e042f392f249a44bb41e383c6149c25684ab094614e437f84d704ca0bca182c6850cd20b5c85842f3984e467c18286ab05e502f605e82e086cf3f4c64643058162361a179c2d31eb901061be804085db382c169d1790cb245e442984ef1355078e37f812903c61554216842b17661bfc0f185550c56349a0f1d0290a5240f40f141298166024416981290166024437b84d709b6155426f858f139e0b764d3930b13c104a6059809102520b4e294919e8573401c8768e9a850f17a419a4129812202cc37b855509be04a433485ff09ae163c63d82f9184e446c143832507ee251a143c325129904a614380b30122467c294858f0dee435c26b84db139e32cc5928983087e269c4e1896d12ae19f409442b5864a2502143c0b301221bdc8cf85291966078e59289f08123136c04889ef0122136c4c184db01220cc433b80b30dfe078c21f92670b120a1c212858f0aaa137c4d38fa30bf24c2c5c942878cae2c3c3638b4c83c7024426b81cb89b6273a0d7cbad262600b2094c9e1132e0da40d740e1889207440944091812202cc37f857b01c2155419d82dd01d711f41f88f2c81c302cc04886ff0a522c9416e409181661bfc26b80e10aaa109421580910c0603ac2f491bb04c646f483a83fe81d708342c48fff01d619640e5409181661bfc07085550856109426b8589041a180c2bd80eb01220cac0f185e904c609241ff91be83c7078c556843f24ce49a44d54091841a180c2bd8fa7051222943158621012247720f1d17903c503ae2bd868324b603ac0a187ed0b6a194a0f1cfed0569038605986ff09ae137c29480e1164a16240e5c1e31ffe196c0e5833112f1078e2f085df1411072e8088ef103950386059858901661bfc2948603164a137c2bd84d701c20ad40f18515050e0cac3fe41e389be13f40f142b5864a284a143c20d208e3e9c3208655051206ec08f88a5184644043e7838b23b9078e5568fd6839719dc55a419d8cb62092059c4d709b606744e7819d01661b4446984d7063232cc4c6419d8166078c0ce86d109b6370c3f2419d89b627ac36884db1b8606744e189a700ca26dc0e584ed193e1eec3c6879516621a2c3c441e381661bd40598f93050e078c15c865b134a270497289b483c7269433f81e300ca26d44e084ed06460c944b589550cde4c2c4ef42878fca174c33f806519661ba426f8287154a266a143c67f03c70384374419d89fe1a247c28fd10aaa4b04075cebd0742464c794925a81c3137c7f640b389b6135c05989cf0166135c4e680e10166135c15a85f509ae267c96188031c92437c81e897881c302cc26b89d08167135c26d82ed0a5614fc228859d0166269c21f83b713d6265c2fa85d51f7e270c341832f062e1c944ab865701c21e0c4f382f30ce639444098ee3062a12e44b685a904f60bc432f8fa513c1038619783b71f7e270c21f82d31306205c40a881304f21e343d08ee30ee60c54182896d02a603841b689e081671ebc7b185170ee24b0c4018e4910161e943e98ee70bbe49a432d81e30d0a02cc07587830b0e390c4d840eba4d21b4a059d2c310163c843c687d31006202475c81531dce49a42be86d301d6264c4d9831712a602cc1438bc7033a0e142474287a39e06a40db904513b906760168bcf01de0a1a059c0a501660822075c7a1186e177c1db865b087e157433991910fee0c64042819d01d60564966874d06ce2cd422a8459259604dc24f46d38632262a0f1c5f506761efc0f191d5113a3bc44bf90e51faa3c7c3b1459d89b616744d384db09ae11442ce8f6313d617d450f89c3207a10fc1698983102a204c639876d1dc626dc25c815317ee25b43319001176e36b44f3459d88a2135c26d8f630b3a40f4369459da4d23ae40a987d713822fdc4b5859d207a26023ebd2c31006202475c81530bbe0edc32d843f0fae40f496188031c92202c3e991d512fe161c721897c8faf39242ae86730daa46443fb832b03f248c23dfd1d512ed1e0e3038fd521ca0e1c7e7876388922eb2228c8d305db136c17687630f06269c28b89eb132e17d42ea831708a240a45104451932e0cbc19d82d3130635ec7028c6f102e204c33b827902761e3477191d70972114475690428e4b1c9446347838f061ebe18c89868f07177c7f692c309be202c2aa87a5081a4acc3b8c31913291d8e17684db13de1d0e18c899885db40f417647258f7a206498342ed8e4a136c17689a70da726944b983310da50bb639284db076e1d0c26f8555081a1d8c17689eb102e17d42ea878d0f4a) (ReplayFast.packedGroup 6 0x39448a873d0ea2064402b8002855305d40bf82a91aa903360668dd502fe332406681131ada03240968dd50a2e06443a887530e7a2ae41cc916f1b8a45c46e483a31bae1e1417543a39baa05d42938d55140237421cccdd500fe0bae0ba8d54819b044c6b680c91baa04b428b8c51189a345c07280cd199206443a887530eae2a2439e8ab90e661e7c895914b112a10f4158867d04e24b8433187190fd21e8c3838ced009204a424d845507320f3c8a7909d083e175c91640cd9a2e044c6b680c91baa145c6288c4d092a37442938dd70812121c87f87510fb61e1474c8a8908ca11a46e482710cc60e8c38c87a308aa378c0ec82eb1b760544066846e881310246ea4495822635b42068dd50a2e126c2aa813b081305dc6aa413b8936032424387510fb62a2422d846325aa10246e4411382760d5c6aa80e91baa14b429e8dd71ba21184089873f15721d2c2388d17092a05f4664449581d2035c03f913f02b20c6c95e447182f63752237ccf719d910266348f6d19da0a348bf439f82da345a1abc1711ba904ee2a08dd4800f04ec66480c103221d5459a8cb11b921d44544839f06ae001c22d8f6d194a0f6c42d40078276332406081910eaa2cd46588dc90ea62ae43a8873d0226001c5b1803d01350fde5808cec837f0a3c14c8da7037e365a161c0c9018202ec6e68cc9223a33b209ccc53027604e409681331ba236ec6998d17200e03bc86582cd058618ec239832887d305dc6ea43a7a3ee2aa21b5c3a723d2314c06c83a708fa170c2f2836a866b21ec67042dd8452426c5d68f1a858b3a5469441e3851605747d641cb8cd22fe45e9811b86560fda08cc5e70de240b2068c063210902462c4859507d202444cf8c710232024406885950b2e163c25186ff0c32046c4d189a713361abc57e411b8dfe10945b241198122435c4d4409198e2165c06885950c32435c25186ff0232046c2aa842d0121046e2cb80d10b2a186408c81e308de072c2c784df05b902462518619012201e45d9811b03762d2487a823d1a4d04662cb80d10b2a1864237858f21ae1a0c25186ff08e212a463a855700f230a4315861d058a3ad408c8185177e4a048da91bf1d5e089a162c62b0b2e16541628bbf1d3e349a162c61d0c4218ac2cb859500f21a0c2bd82c5040e0cd494388ad0af10b1610186210c5616242bd8653045e16d47b982c5081212522bcc08b079112a637f84a308e216542cb8589174a15445ee8f5688e31094954446f8b2a16241f4cc5707d23dac72643e996de034437f842516ca47040a080cf184d072e2ca80d10b2e186406884a30dfe0fa42ab81e303950fa623784fd09be03442ca85890b1e435c25186ff0af610342168529071a3d8c23884a9092a0de47b5865303f20fa45c08b8516fe2d0c2fd85df19310fa61f48b3b0cd62cf21f4c3b50bfa0fa43c987971d8216bc2bc8b7a89530ddc3af926e88e303442cb8bed027e11bc37f85290b1e16541bb84a324dd11be06885950b2e128c37f846f0c7218642aa84c902362fb2237c59501a2165c34184a30dfe15ec356846f088e186406885970b12128c37f8555099210945f691931eb111be34184a30652124c0a182c30ac903462c784a308da21fc26f80cb906220f49858844806b11cc23884470892111423784a709520344251845b07b610042db86c906de13747178dd51c4638546a88ccd1c1a032c1bf80350f021dd455c85e103b2016c095812f1a5a37c417b90dc8bc312a425380cd165e453c66e45a980ae06422cfc08102b111d65148cc483eb19fc73f81f5269a08f423a459d8fd61df472d457d99d20adc67145238c1642dc9978f88874b0e9479844759fa2181423a44c982521542162d28109920612124ca49148a005452041d784c6080c35d847d0de639b48cf85ff0c5e09241f78d9903ae00ac01183c881b7148c16280db0c4d148e4868ea089ab3d4416b44818252153a236c04b1ec111668148e0f204d1146912880a87eb0cac1fa43ff8dde26848c7856b1cfe13642d889d31d0a271a1dec6ef23ea15ac73f89c7134216c474289d287172bdc74943598d06159a1a3c2711a310ae612e8946831f13ac92387bd0f860d1c56a410f807226841ac810f0fe6267427485170cea063c15c8ec9102a1eac2fa86110da23efc1d98e771ce60de42068ec5135d0d6608787f3133d063e08782b9133a21f417e88e3181e2c6401c8b1f0cea13bc36b88190e16204c77188150f56110425a92ed09660ef424e852308da39dc290818f01d20e540ac841b0f3e1d3a087c98708b2043c1ac84d905c6179c4d2435990fa11641ac9087062e283a1acc2b9133a19d458c84ef0dae206438588131dc620543d584410da2136c2598b1f09020ecc24e8e770a420de41ff410f933a19d415c8ec910263b8c40a87ab102e1e944c384590d66210c1ac843d0072282c274846d1cee043c1bc838b09b2220456d895113f6156c32f92fa8717210c505899d0cea1b4450493190f96281c2288e7286b319d4764908724fe136c4098ee3087a0d6458a84ef25da12cc26a8b0886b3080c4098ee3102e1e942fa8611051e1ae4739857d06b21f2c2cf83b32182408473e435984060e2c58b860f06b115f640a87ab09d219d4236843d0f42204c359855b0cbe1fd413c8b2088b30ae44ce8675062a21f452b8ec9102e)) (q (ReplayFast.packedGroup 6 0x1f60b289c702a621f44ec8eb9134101c64ec92490646259202bc6d100ae25ec14189d900e20cac7f28325129d01c6368805712f6276432d8a2f011e275202bc9db033a276201ec15302ca12e44e3402981ee3fca008c3c3092d001e0038ce5002205f46834011800e339405b8cb519be004400f806306e6337c0258ce3009a33a4014857319cd00a610f81e8800f001c8f98cdf01a2004667a8011005233c2003c04d19d2012c671805f00ba0184031805719be001c0d280c7000600f467381e9042a34f201ec0190449001e147804b19c6015c66f88950e6600c4096812300fa339c0388711009a33a40088cf1007a001a038c04f19f2007c1c9807080fb0a3c0258ce300ae337c44a87370ec200c4096804f19f20134674805f00c2048c0ed81990fc606c44268717196a15a467f8393228a33d202bc28f0096338c096801119e2013c67c804d19d2007c03182a119ce01f402b8cb5043e2d041c9836f19e901f60d2805782fe341a008c04d0096338c2be801100fa02b402b8cde815b02b405bc17b1a0d02b61a58ce481030d240014011802201f614791f3052a337a038c30b19e90046038807d0096338c0268ce900e202043b780108103013c67c8cff072a0134025857d1042338c2338d0908c6340c67481df025e048c426871719ca14c44578417115101f667f804f19f2012c02682e719c6119c68484631a0633a40ef812f0d0a0044170876f04f6207c4268ce50a6221da038c04f19f2012c67184631a06018c02f845b08ce1c4c6844057a09a045201ec1db19ce114c8348cf48053114c003c6ab1a05000e6ea80071ada00a4699803d1ba2000c2318dc900fa375c0b88d5500e2020402b872a80e3001c6b680291a6600f46e8800308c6372422d80711eda4b52040c3fd0101015e0038d6d02fa33240b88d5500e2345c02b803d1ba21ccc3a58ac7062a3312001c0711a2e001c6b68057005234cc00187e1257a1cfc6ea817115721ccc3a5817d1aaa332449a8cc51b760c6c09280b919d901f60388d17007a37440038d6d005234cc00184610fc21cfc6ea873302e2355449a807d1b7603746e64071800e11c46b6403d800e35b40a78003217237540038d6d02fa33240b88d5502f6345c3558dbb126a1cdc39187310e92015c06b8474800f02b400386ab1ba100de0a590cb200e03bc75a8ea708e61892003c03d1a2e001c6aa80ad006e0b0c0c68c53016e43fc2298181051e0a646e28d9700e2288c6e686670276047c69940b7800e00f40c6851f1b9a02dc0388180816f00f4969400787d202b401e818d031600dc260803d1a2e001c6e680b701823de405d4007807a345c01b851f08a62aa46e291f7000e34ca060c037098200f424d8003016e02ec14792d5048a288a05dc03d1a2e4af41d38d32816f000c22d903b0a1a34cc1f984631b9100f601e80bb1aa900f66ea8139031a000c05b817f19923ab401e80c10542349a060cead0642259205bc51f1b9a06340bf80c11a4e332455480b7054234cc01e80e922821c8424e8d84818305fc6648aa9027206346938149016e34cc07480c105fa33143a6874f0e821c8c0889141056231dc01e40c182fe288473f925510ca3714116803d149a2b8205dc1751ba902de0779182815b063469340379bae00dc22d845d1b92118469990cb0936039a01bcdd70a3604e40568dc9072e00dc24f80c9018202ec3d68dcd199233b43bf807120ea37141ed837e815b375c28d8dd50936000c4de8139016e02b46998485019a039e8b892d4819b000c629900702ea0b2c1a782d11aaa356c4c740ad855202b205bc7470e7a1e1c3a885a9093d02b63f08d16810333b41ed83f320be0a346e6407d88c21464774407180063b3c889860106d5015e0148d3301d203941cf8d54805300a41ab8d54805305040018d7300ae1c6c03890b91b9a00a42388d1718a61da41578dbb026a02dc676905f0e5a1cd4040402999da0f6c1f18cd31bae4614244802880af000c6b98ced1b7e11c468b81410006065c05b80d5199201f41ab8d5501ce0bfc0ac874f0e5e02b2001cdd509b6000c6b685410a7a05c40be817b1ba2332468b80d7026e015a040cc53246a24d414c8dbb0b8a365a02bcd5501ce332402b8735246a24d414782991b7628846cb81ef213606fa02bc7210e9a11d2001c5170272015c6aa817719920fdc02b8d55031a135c0018d3325e2020481e8f1c8103012c0a2903d0251015e09c818d09b6135c0018d330096145c62980cd1d5a33240bf8d1700ae020467690750406044c0a280b3084a16fc31441138272145c0668ead1992135c26d817f1a2e015c053818d000634cc0258c530ac602cc29c8dcd019243fc14a82991b76365c0f78a02810304e428b80cd1d5a332426b84db02fe345c02b80a701ce06340018d33009602ec04090ff03220a5414c87511b76365c3a4814303de056403c82ff1b7e400c16384a10251015e664894d12ae251c83392c31fda33b440580570f1a4cb2066c15309b6000c699804b042a033468b82cb01de04fc80390cb1d6a3a9c13d8bd305c9033610a81130272145c06690fe8227030405d8cc920ce33b2066c0e7042a06443a88749019a33248338ced0636167a066c10302a6063491340578266229a001c1131baa03346e685391ba214a46eb84611ada04b428b82a91a2e) (ReplayFast.packedGroup 6 0x137c201829f233e23e409a88ef09ca13a40a0413589be467c47c80910ed5032e065805f00ba01840319159012a04d45928317104504d619b882c822b0124003804f009a36ac1ef8dae81970cac04a804f009216240658403053e04d440b87d30b1e23c472188d681970454024804f25720f042c780ca822b1b4408a818f10fa04ea0c7c11518e223dc04881150b1231c44828931065604d440b8f210ff104563688095022a024428a8091009e1624195813510261c2426b858f1fba388c47f8f41124d045636881150a2104d678b8efb11e50456195804f0b12137c02f805d00920184031858f022a197425f92b90a2621fc24d91590cb620c477b8f8311e50456492891b0bb2196c7784095812a045409a818f0d821c0426f858900be0174030806322b2212c78b88130e123f740cec58f1089063e09a8115012a013c024818f119e1414379884f007a20d44198838831f025409a84df107a3fb4418418189ba197209fc5cb257102e600c801f0e8a02e209ac13f10ae1bbc09a8115127224740c7891111c60c4c198832f116240f44664135822a00f43778181026906463f392b4826b04d409c418f89b2197209ac1350cca0174027804d009201840c7826d18c9063e51688310bea20f41db80b50baa013c024878d0f4a0f5495a809904b6362a09ac115026a02520c0c415106104fe08a80950df21bcc09dc93f0b1224c448f84df0276241426f858912623c5c40b878d0bf219cc47392dd0b1e244c4958503259223da09dcf17102a1eac2fc804f0092127441788f725720ecc1e08fbf122504d632e84d90a21045604a811511a61bec37f884f10ae174c26f8f1710261c2440b87a51e4217e400f8615108604ec3fc9211027e04d48bb8fdd11b904d626f887109ee04d209fc323111504ee12d8323009e0134024813b027e3194446413f803e04fc8bb886c827f096c027804d0092319209dc577221d04d6552832510e90456099884a812b025437a8049009e100c41a8095022a00f4343804f107a212c460883909ce0df470c84130de6213a08ac11509c600f208ac04f009204d408a80950276013c025849b092204fc3798902827f013c08a804b093612444998904827704fc024804f00960cd422d813b082602244398e18827704fc220845b0d0e3d0c3dc87ab0de624bc1be8679027611aa09fc91f233e24cc48e4095822a060404a8857031e04fc93484ed124a116c02f804f0092018c0c8413f831e045404a8857030204fc492890709c611b424d865b15fa1b0c448892c827f045404a8857030204fc90989030b12395c3398900831f045404a88570302013c025818f2362241c773899c831f045404a885724d2234a04ac11510ae060402f804f0092018c04a8517031e245c275813f11f606462578a10831f46a40c784eb09ce241a0c7c06300be145c257804f0092340424e8838812b060404a8925121246a447e8ed110261c2496188da812b060441e804f0092135c04a41818092013c0a2c4031069050647591a911d9045608a86ef0273017c02e806100c64562099c6811981045637d8049009e100c025811511de1be447a86a5092204cc24e88ea8267012402784030096124447584e91ad638a208ac6f90cca04cc08a8139027f1a9423641398092013c025833500be018c2578d01027204ec2098cfd1c32118c1f28871145a23ec4ce80b5031e2e7209cc87911fa28b433a831f12110456099805d009e012c030821504da045409c849b092204fc12e891c827f097409dc49d120504e6099804f009204d63528d00826713ac27984f111fa46a44844115809e012408a8dc6825f0bc410d41238a223bbc287411f93a213644f7411d8bee4ada06fc6110cfe1bbc05780d90dce02240fa8d2681b319fc377902a812b02547104057830e4a5c0c54035823e181c77781eb006a4a7c0a28efd0d42036461a85bd00ad036620085c70ac900d61d88eef03d61a34303923f023a048c03c86a50b0e1aac23986550c9a18fc1ed845b006a037c61a80d922c646b4119856b1d3a137415385bb18fd048e2398f4c806b18fc01a8402823f0ec477781eb0d1a181c91f84a5084e4c6c03c411599d60f7c6e5411384de09c462a832882230d6c7e440f78cd21fec19440ef80461fec37181b281cf36f47bf40dd882a343a06bd07f0c6903462fb83b508220faa066c5df0bfa13ac7c5880b0f1a1e5473880051ebd03262f48263044e067c11740c7a00e0622060c32f062502d627287bb102e02d425940bb8166153a05cc691046215d2045c08b0bb902de06a8196815b1eec40b8778811f161c83f40718dde1baa02bc3a508fe3fea01ec057007a21f44eb403d80ae00f41ff89da807b01c402b8665007a263c19785f51d8e205c3d28843129e28b481a89c713421c946b79225062a137c4e989650d0601f67e483ab0d4a4352038c03d131e1d6402b807d13b619cc4ea858913ae19dc4bd8675137a19c40388665145a271c4d087251dfa498203ec3ff00ad01c602b803d24c61bbc1fa405793b200f418c898e807b00f41de8070807b276c03e89d71342015c01e87bd1032475481e897a80af21044ed807d13ae015c60789c70cca268450f89bd0d0610fc2fa909b17ee2f4c4b2828b0506198c4bd83211d1e253c93085ef175a168a03ec87d13b201f4191901712c9))) (q (q (ReplayFast.packedGroup 6 0x20d2026c04d001621f46de404d90ae0c8c4138095009a180c005805d00c6183c21b404d8152027400f86d1009a012462440a98406027405488d1062e220a054c09d064a0c64433409d8012405a030ca8f1b21016e02e806300b500ce005805d00c6016c1714009806620f40058009013a14bc294853309be054c00f805f00ba01840318dd90d7e00fc41c84fd106a46e43de809f206e00e442b409f809e012c437832b066202e4414409d8012137c0a9801f0da20134019883d0246212c78b88131dc612dc1db883080670594416831910ae0c5418b882724fe208a018c6a90d950026005805f00ba013c025800902e24d8c0cb84910a9600fc41c4009803e1b4402e804d00920184004832b06620cbc09d8829105a093c780826c8013007c368805f00ba0134024804b00c2018c019883d02ca20b4018809d06760ac409083191b62353c6828d8d10ae04b40048dd3057e0c5417188268063002c02e806309ae13140188430813b013c024804b1c0e34dc6fc8cf308ce0f9c41c8e5d106900ce0a9801f0066188c01e4033809e012c01991b1107100ce00f800b0cea11043e892670bea20d4212884e803f04e400f86f50de6002c02e8063086e039c30586df0139007e01981390016007c02e806300ca10ca04ec04d0092018412782590406478200fcc41013a002c21286bb0036006400f83c902d60f640268049066e093a04ec00b0d76017c00c919f0a6a14a40c38563234d0256342812e81070174031838d0d9a016e73184328067002c02e8063027210c402d805f009e006c00f80491f0a233c01984dd2676113c2f3902d0d76199406c8e6d0592440202dc00b00ba018c21c805b071a215a02dc00b00b620e402e80631f0a230434484371e12137c41e883515fa067202dc45b267600fe027804b143900ce6de800a80630174031840b0871002e0188139012a00fc0058e6910ad002e005803300621b040c0400b906200cc005884f009e012401f805b10ba17542fa805f00ba013c030806311de1054041825b0c2e1f9c72491d5115604847208f1711e5020e2fa804d00923a3412788f3065642b436a405b807e085404a800b109e17540248007009e0a7c08a83b50822137c64d808300b63b7a041c5f50d661fa43f387df1c92020c0cd91d5260e3c5c0e6832f0ece080202dc0950016013c024829f09be213c2ea804d04b6093c19580bf260d00fe04a800b109e0124003805d009e013400c806104da02a4001825d18ca21b4002805a806700c409c8831012a002c018803f109e02747bf803309be0cac98388130e124b0a04ec095001600c4427803f013a418441a409d89ae0274027804911d2245c7f684df08060a7c47c409d89ae027c099809c813f135c339883d0ba63b947eb804f0092137c0a2409d809e0124470890f01c63b9c26f840311e500fe427809f013a136c26b893f11ce244c065825b007d032e027804d00923a34632893111ee19cc18f409d813e213c024804f009a027474988e70baa00fc12d8e8d18ca093c49888f706561b5405fc82b102d00fe2fa804f009200fc47b829f1dbe137c3f38e4921be3c5c45a8e41126100fe7bf803f0066137c489832b0e49027e427805d0032007c030806304da02a4001825d0572220c26d8fb706e6095a04ec09d1d2624fa04ec05d00c209b4443825d0005016e027804903ca335a01fc4f91efd00ce02780490b9646ba018c00b012a00cc018884f1f32016c43b803e80b7142441a403f811200f4343804f009a01242bf8835109620e43058507080a17cc41e83b310621f2c63287bb04b626ea019c095001600c4019884f0092013c14f88771afe050408a8687007e006c00c803d0826386c40e884b105a0df41bd8839118235dc3f2883d1abe20a40ab815503922122018c031106a213c02d883900660224416809d015e027a04ec68710960df42aa84df09f620f47a18d411061016e027804b09fe46c2019c3370b96394c24640318a023dfa005c0cb026a002c736804f009204fc47c85cb1ca6147419788be8017032c73681350196013c024800b027e23e2005c1350196184404a804f003e012403180071bfe37ec1ca800b1a3a016c0cc836f1bed002e019828f019602546ff804f1bf60e540248007017e01346d4804b1a76063c09a861100be017401f806100c600c4005812b112a382c398873715121e7c38b905f083a106c0ed8d591576382477084c10b1e242a019c0cb012a37fc0c781350c22163c019405b817e106c3cc879b15122ae482f809d1ab205cc6684033803e018c7a28d9b00660dcc6fb4033809a36a40ed8033009e37ec0248007009634ec01f835300b647cc68e4199879e38240bf8cd080b70e5405f812b00b6190c32d87751dee0e020c7c1350196184404a805f009e013401f801b003e01240258063000e063c2f3902d1cda39fc0868f4506e634440d28d3b1bfe36a46fd8d1d1b3637dc05f839501ca04ac0cc81db06a6016c38886430e061dd41e58369079a020c1c08e51125906960c78e6d0bce013c02485cb0a3a4ae445f832f11f1063e024804f027e23da0a0c049000e013c0258140826b032c04a813482834bbc6a141358092001c02781351cda04ee02f805d00c2018c8ac85cb1ca61474197882c826b37fc1ef8dfa825f0134025812e8197025402780490196) (ReplayFast.packedGroup 6 0x2cca0e6c02d06ba1a7c0878aad03c1070e0478611051a028481e810103c61fcc35c815302c205dc2e681c3039a3c5405086b9011e1fcc0f18101207a1844146815302ee17340e181cd0a2221ac10a81d38c2210bc01e8d1f19aa001467e41c384b617d4195803d0c46267c08fc979106e4ad2080ce69011e1844050811f051a0b0c0e982070fe617bc35c86c5046206a475781011fca0c440a9816102e205dc2e6825b03da0984120823903860ecc01583c904ee0b2c6a383ed223e0fbc78e81df092232fc16284b70f7626a4722828084ef0b4413b841513510b4658d841516f10b2e35382cb0a1e32fc44442cb840e0c440a986110d063bbc194843b179a16142cd84df0fd23b8c25a82c5998e2c6c12a8b7e8203074c0808231811e184408f80a1051a081c3f985ef237a08d40bb817f03c608c4316842f10d614446ca896e858740f40504277971226fc59141d384ee074c4d442778f3a136c01e41d392de028404784150f3a136c30887f303a610bc435851104ee379c14a8d2502f6222213bc6a71cfd074e3ce84db0142081c0f1902103a601240db82c481430fc413b80a1023f136c4698e928143028413b808f0c221b0408f828c814302842f783f104ee0b0c4d482cb13c50b0e13b8e690df60fc4050803d1352096c101808f0bde17541618099046a0b360d4804713c50b0e2ea82c28597080c812822f013206a43b240a19cd21bec01e83f104ee26a42f783f104ee023c05089b9059310541db85f7248e0a043dd40a187e209dc4b78e690df640840e9808f082a080c2f7889b0c220b140db8049059202840be86a71acd0b2673486fb011e17bc1f8902504b612c42c886a50d2635f40d987e91dc6231c26f85ab197d074e04786110bde074c5159024858b17bc44d8e69046a1a9c0bf829285870edc20a869d1af90af6923914702390a8635382da85031e943c685d507aa0af430b427784ee0a041618e690df60a8481083b3065e10fc01e84e516ba2b52150c2c31cd21bec197803d06262b5418a87bd05410b0e4cf8e690df6023c16182c5102e1e9486142c58bea0ccc368832f0daa1b643ad8979197e3bf44e542c39cd21bec18a8a7084ef0a0413b898c857f4ad415ec09904b6409213bc2bd1cd21bec04785f5057e09dc4c942bf8b0e00f44c387b7132109de21f855d0ce63c5c76e8815102622e445e8a41171a3b8c13a8277203e0eec25942bd9cd21bec158c4e50079023e01c808e855f08f4117408f811e00f2156c86b0a221b2a154c27b0cd2432c16b82cd1d350a9e817817f2375023e43e808e854349b4527429f86d21f4c3c690451cd60f4a14cc10f16590a362f7838a811f023c4e682818cca28b2047c08f0bde0fc44d2843f076e27b4272831325421eec3de820310323df478b89e50b0e0cbc57d408f8bde1ae410383f1113e0a040a981770b9a08d40f689a509721ef440c89ed09ca0c4c78b832b13ca3f947ed808e85030fc410391c51caa0c44195828313020a0459685a714ad0a0618989ec84e303d40864265850211141ac856104fe0e1405f425f867239b212cc2630bd2435c3018f850fca201a122c4151e45075e2f485970b12075a11bc6ef231d00d627e8387006903de295853f0a8614ec05d4007800e03da077c00701dd02ee00380ba8397001c0e54231800e0b7206dc00701b5086e00384808427001c26441af800e06ba100c0070dc904a600381288167001c05941f5800e0e82020c00700810156003805483d7001c61441e5800e3bca0efc0070b19076e0038d5c83a3001c69141cd800e342a0e4c0070dc5068600381a0837f001c13241b3800e097a0d8c0070c3106960038426833b001c633419b800e2e7a0ccc0071165063e00382bc8303001c4344167800e1d7a0abc007184d05560038c20828b001c2ac4141800e084a09fc007078904ee0038bfc8273001c5fd4135800e2fe2099c00717ed04be0038bf4825b001c5f94123800e2fba090c00717d904560038be481cf001c0b3408d800e0232065c007046d02fe00385808173001c15640a9800e2d5204fc00717b5027600384bc812b001c7874083800e2f4a03cc0071795018e0038bc680bf001c5e2405d800e2ee202dc0071769013e0038bb2809b001c501404b800e2002024c007175900b6003802c807f001c03c4033809200cc95e803e80930b14686403f9a62147c6a440339a524af46a6401f9f2a10543da401b800e3bbc1c3824b03a21a9424784491a4100662fa8582801713a49738d388013174495f4007803620e400c804d003e002c01f800709be14bc29484fd09ee20f441a88570772393c657809e800f0124005804d007e001c00d85170012013c02584910a8e14e46b08d8f1a36354200cc04d001600cc00c803f8a8a14cc2364033803620e200cc04d0016136c01985e7003214d402d4033a576013200dc00b009a00fc00f801b09e60134005805d006614e471c405d803e006c0268ed110261c241ed800b00ba018c21986fd10ae4b0c4184033809e012c71b8d531c49006e41a8095009a007c00d84db0151006e026800b084a0274004805f003602e4019810d030a0134005854b010502e604a801f0153215c934883c813b0134005803f8a6614bc294803e80330134004800b00be006c00c8fc51d2604348d38182812b013400484d7099e)) (q (ReplayFast.packedGroup 6 0xd540ff8704816b0da44b781ab03b215a410a8327038a43346ce84db17321bfc6cf409b9daa12e41db86b50169003e062802f0f3e1c8c20e809b07c20f743ee835503f6003a05ac3e102b207f43ee40ad887e0da450d813708a90286540841514b5027e2fa83b7048a02d204ac32b1911023e1798962804b00943778997012a263c01286f3013e1b04012808f09be02844c580ad1442263433f8b9b064a264403e8944815b137c4c58b5b0cd238fc13240a18bbe26544c492c310161e94309408f812a023c0508ac3085e325c2ef86b1132a26241da85f72586202c3c687950f4a1ecc7388f5f042e4ad2050c095011e2b0c4ca80250dbe0284282860d131226342fb86330f221fa47af92b524d602ac12d90231289028604f898a811f027c04785091315023e36080250cfe027c35d898b14420b94047807d0b5a11149448006813f027c01280a10de620cc4ca40a1813e02842708fec81434b0c01286f3132a202c3d2809f0c1a1aec4c68989093a397c1e089911dd6251412e8d7c813f00f404ac6f5004901d62968094808b4a0420c8184804b18347cb84df004a141c022898d26162642034c1eb00ea055a022c60d1f2e00942838f8500ca163c2c38993007a262c4c6820f1329009601289930b0e1834022934724ae00f44c5898925f22642022c7e50c1a3e5c0128993008a3e4c26f8069011d02562938128811f26347f6899680d33e5c0228665015e16242c584db00d210cc2978c7b1f8a01b2034c55701122652022c5870b124334561842f014100963068f97011e009426f8044804b265c4c4860d0cfe15dc0128069011e027c7c980950b1e09642f3902d049200f44c88c43128902567c9855d0aee18347cb84df0fca2b0c21780950bd640b44b8898d12ba19ec1a34095812a0ea4050409598f607dc9b28bcd012a02865708e10813f02bc7cb850d09b649f47db8ae30112037c96d8556811f0094306808e80d300943068069011f495c4c540698cca19a431f855d0c1a3e5c26f867f0fca1aec0228a9d15ae044c52586cf15dd01167f6898c804b18340128f97131201149a3803c808b116c2bb838f09be14344c6837d1fda265c26d8e22804b01140128988808b145c561842f08b615dc1c78e1b06fa2622012c5890b92264a010c5ef011e0284171927f09b60fc4012817f02f6042406080690202027c1788021164e2c6c2e881cd164618442178b110c5a011415e402180d2028435c808f0bde0b8c26d83f10c7a0bc404f827b004a05fc060817524fe085408780630042225c10482f104f61ffc241886b03a5027e03480a107e20404056802502061ae404f89e2820306f481340ad80d2028435c863d0876040404785f50baa17bc171802502fe03040ba91c50212136c93f81cd204a39f412d86170fd21f9c3d28ee31c9207845b980ad168907869508aeb16760cbc59b410180d2028401281030d72027e1b4865f204e18f40d4843b1f1901a62f780a105c600940bf80c10212042c1f884db24fe023c10181cd204a08d412d8261035206f408085d5013e07842fa904500d21df492241e18352080c08186110c5a411414f87d50f4e1e3c50d8b311685027e04780a124fe17bc17184db07e20094085810902fe03040e6902504c2080c11a81a9037a040404f8b8916fe0b245a5409f814217bc171802502fe080c11a81bd021203040e6808f09b639f493f83f10216409413081a90202175412d86b90bea027c30b86830fd21f9c3228ee31c9210ec86f8ab725422aca080c10115462c5c5938b0b1a7e2c72080c25b0cbe01a40ef8b4f0ad901a62e886110c5a167403440c1840a47e204fc10f16d6040420a85f51ce62d5c96f8aaa804b02840f682a5036a06f40d488c5011e18442f782e309b60fc4012809f164e197c0e68b110c5a17dc2b6409f814200940f68e9b04de0a940de808f0bde0b8c26d903924fe17d44d1855b0cbe027c5508b150cee499486f409f8142009493f808f207207b44658e9b054a06f44d1826f035225cc32f85d10d6619dc7998ac50666205c3e98e5a804b028493f85ef05c6136c81c81ed11960a940de8025013e00f40f08a9901822aca0f0c08f014249fc2f782e309b607b415281bd004a17d404f803d0cee4b744e4409f811e00942fa80a103da0a940da81bd0352232c46285ef05c6136c81c927f013e0784822832f0f9a392436c8333039a2a9a04fc4150bea41141b487d50efa1e3c3f582bf07a5009604785ef014249fc17184db07e207b415281a9037a00f40da88c5004a2dfc82287d50f1e4b240e68b42804b17541664021804a0084052809e83c317d45798a97244a205c86f41c382c207d2080c1e10386175411883b721a60402118cb7916e62ac432f856f1e324c420f6c5ef01421a9c81641c383c20da40e18b7283c3043c59141c386d20edc080cb8925d62d7a050c3f1007202840f181c3213604040e6c0492041040605081e30386426c0478611051a39a47f081cd014a00b40be8e55065604043f9886b0a224c1c40b88131dc6078435386ca83c302842f786b904b608e41d9835d0d3e07820e6c0a11caa0cac84d903d0202078c3f9808f0bde1ae42e6907104b608e42c383b3009221ac2889307102e204c77181cd004a07849908b5283c31e9404785f501421fcc2f7810f256a0a042088b391d7e) (ReplayFast.packedGroup 6 0x1641284031840e023418891c5050600c40a69100806301848de85ed0b9e42248df808d2136081c188828b00620294016817d00420a0c7f991c50c9219540a0804b065603540398081092643341b183790126064c37a81df011e234c16f8ed710261c2485589e6811f04a44698323011d024e77f8700810315249284073810237c2030c207011a0c4414191c5006202c40308093011a471410383110062426c14580a5005a05f40bc8655016601cc0a7819320fe163c2b98a2b06c62ffc1df89ae8167081c04683110062192432a80d5032e073406b4093811a47141038311050602c4018822b21360a2c052802d02fa012c06a86bf06ba088c30180930dba2bdc0c983888163053463b4093840e0234188803100c301840dd408d82de00c2025c04b006101860f880ca80af353c6d882b71bdd012e0b78e54806300c40b281408063012c77f8207250e061471585c101ce015c03080310a924d8c20380b3019e32ec02640318096015c018804b00c2015c103822d030a4a1c77f80e70126154c04681ef0165024e103804b00c212b402b8e2b0b8206149438eff01ce2d840d58407020e32ec058803e80c3015c1038185250e3bfc02580e71c561704380812500c1015e103822d252606149438eff0096039c71585c1012632fc26e8125030e070c02b4125a6c645942034093894604a404983a9021a04942a4936304ad049635281d31a4e32ec046410d8a7a0102073c0e710d6128c16941078a7a1b2a074c0f70e01039e35580b30e02152436540b382d2000a025ceff040e4a1c0c28e2b0b824a4c11680b30096454418880e702e2059407481250e02101c76640e980964a4c116915101ce081c188817101661a9c2a640e7840e4a4c116804b22a20c440599287030a02ec0b288651715012e10392870166039c02580bb1dfe06143808d2681cf08b41088fdb03e2369a025c04b238a05b4465404b81d2081c073804b11a60cac11985cf030a06540c981df12da196c77889688097081c949928701d2039c07b80b31dfe061409181e30326012c07b822d03e205b41168eaf1c5617040d88227230e10041c1832302520602074c0e70166081c0dd93610a99039e77f8207250e0614949822d0e0206ec188816d02e2232c511926e81673bfc1039287030a38ac2e09293045a1afc0f883af0b3203a40598701085e42a41c381a101ce454432581490621039e0dd810d062102ce949822d03e20ebc10392870b321a047158eff01d202cc2a880d70caa0c443538107036a232c073810b02c2069410082d30d95041e949822d03e20ebc10392870b321a0407480b30aa2035c32a85c11d5e369c0d382d5020d060669582951bdd035e0f886bf08f2035a074c3af03e203a2049c093135105a61a48df281cf05a407384c3239105ae08681a082bf00a4803818a8293130c26e410d82ca1372025c10d031100060f982670002012c02d4129847e27ba075c0b30aad024e4ce84ef133d013e000814d032a055a000c6ff03b210b4215804f0252052430e8621042615ec00081830c621094048809303ae1452049c6ff0af6310407540018dfe0764216842b009e1a8c30e86210d32084c0e484250af6024425d8419012605ac07f80010c95024e0b285150fb20c247b8809282931bfc0a4815f03b210b40c0415f8dfe05240bd8c7502ad00060af816525c60002075c0eb02460cea0f5cc7103c3135c0f0853d0082126c4d389cf1f663d4a0f0c53d008202440f084d7047d078629e80410a4e467c4f741d98aae01d42aa41d38082154a0e6c5930b2206c20e2c959129a13bc4a541ab8a72150405940758a5a14ac29380b30082136c2948075207a2c9480c4199a366155c01e40c98c06032209ec5330279022e25d808a830b1afc2e640478bb6011a0acc6b51e6504fe23c8608826f003c4f14113833206ea084c021128904162728ad082030ec474340ef83b61a0c65c84990b76111c077806281d306c48d140c5844204fc8ef40c1855609b205ac5fd09d60faa056c4790c4a0cea051c3b50bee17543c687950f4a1ecc1ea8f5f042e047204dc27d039502160748aca80ff0134059805a80a311340164035810a07ec966400f9352003c4b786610ab61ad41db843f07ae0da44fe930b1c86095426980c50f9a1f5420a839d1daa1ea425c8a1b015a01fc082803500a2117422f83550e3209cc13a92cd124600e449e405192de003c21f930b09a619841db8255082a0e7472187d50f5202b4208849f09ea1eb201ac3690ba20c9c89f80a30e42117c5d3402f89fa00d4872400f935210fc4b786610ab61ad41db83690bb627f49858e4309a609543e687d5073a146476a87a90972286c056807f020a00bc491800f0f621d3c24f845f20660562017c96f1c861f543d48a1b020a27f43e68ed5097201fc1b4843f0cc202b498584d3076e095428c840d073a126c26f80c5005e176c2ad86b500a202d419380c1127a003c38f874f013503064698fbc816b390c3ea87a9143604144fe87cd1daa12e403f843f0cc202b426983b704aa0e74062802f227e1c8438e87150e9224dc43e893d063a0562028c96f1c861f543d48a1b020a27f43e68ed5097201fc1b4843f2616134c1db866104aa14641ce80c5005e176c2ad86b500a2003c3a780b5227e1c84393877b083a0f841ee81590fba)))) (q (q (q (ReplayFast.packedGroup 6 0x34270803910fa021c011850f0d561b2a00cc45b0242002c00684e1093a00640654117801a127422084e108b6008429087c70f8a1e947718f6f0f96284c14c85a524d5032e01180390a1e36241a58e370d4e37b200cc45b0242002c00684e1093a0064011803902f605c481c90170676143c44e8e028033008c01c8300801b003400c802100461be43778b83144e2c6c5bf84151f423f1c3d385a50f4a49aa006c117001a006422d80210046049424e80cb12a22df453983170259032e011800d022e0064092849d219a116c09380cb14a229d41b480891c25032e065812da19a0224709924915c1049e0118021024e0c5c5044127893a10f42694125804643dc4b1411780460084190894c801b008c58d800d022e29da006c01900462dfc0108a2721ee10f45c1849d1f420da400684150f4e1e3410f83d2822f008c0108321144d043e01189d08033008c73f86ef13a1002e09080190016008c22d810f1626163c4e6410b8b1e3cda005c45b0b1e161c087800b086a3e52065c02313990066065812109d2116c0108023021621f40878117024a006453a84411ede1ef440c9311207a28f200cc67509d2008401192e7082a204c00c8ee304ba3e544fa411788b6043c589845b021e21f433a84e900464c5c40a88130f423b8c7ca8fa116f9042e090867509d2045c09392e70dae3c5c085412788b620543d0887d021e3e8407741178196048433a84e908b60cbc36b88131dc6045c2208f6f021d04962b892b113ed045e33a84e9065e1b5c40a87a108b6008c08b85e70df240b40878fa114e5045e08b867509d20cbc36b88150f42116c0118b7d1f42043a08bc45b1626043a065c0cb0241042e4c9858915bd03be010895101de2bea065c45b021e10f424e867509d22c4c0658663076e0564148845681970084011887d144a06b45be4087804200e4636808680df28540378a070826283a011c02309b208da011c4d9007200f4065887d113616dc01184cb088a042c4dc89a9157a2712085c039135e10bc5948e2c8047032c01c887d135e1fcc010802309be2b9494a86d9102e1e940858949128e2e1c4aa410ba4d60c5c4ca40718dde19fc795402380e21fcc26c82370045042601289868047008c06580390a26168444e407180e2032c01c84d9046e226c2db918a80e3008c26080210fe6058c0388237147501c601184c10f3a0cac06580390cca08dc43e889b0a26227454d85b10b7210bc1ac8dcf23ba0b04689816d0525008e19580cb0fe601c444e84d9025a226c01181cf041616c48ee4071865601c2065c4d90195041e30f8e9a8197042408587f3020e25740858e5d007200f43f980cb05c6179c4ca89991626262a085c7f31cba0c5c084810b022e0b8a090c0390079045e01c803d0bce00844aa8959128e2c4c582410b862e041c0108940820f041c01087f309b20e344ca831b12a9041e18a810682131bbc2914107820e1fcc0108109140a1bbc2838f9882131fcc30880d51331041e26c8e5d0072041c01e85d704ba1fcc4c584e90cea006420a810e820f1fcc08440fd8d0a1af433485a109aa42c207dc25d0bea03ec07e86d5102e1e9495a812681fb40f44bf40fb8aee1fcc534930709ca079a07ac25d01e319dc1988bd881df0c5c077903d132103be2fa897d23aa0cc440b88130f4a3b8c93580ef01e200e42fa841515e61fcc5b98c4509722d7c0a9813281e300e40878ac9163a4904341827d03962c5a077d1d5102e1e94190803904ba17d453c92b514a9039e2f991910321037e40c933c81ab1bbc10a828f04ba000c30687e51c76034e7d580de8013390c85e80088197043c56740b39d5613dc06580b2802309ec3478e4103aa004407d404f809e14ac001404f81ce035406984d709b61bfc0f5804f0b2e16540d8804102523d72073c09101a9035e4e7865713dd035607b800281a71bd400140cf8b4200a2065c655050a03f409d40c782be031a014cb6f0122135c27b8e5d1d5600a473d8c791e3902ce348856681631aa42a9409d81e20a8a03bc5a1055101be20a8a1680d32bc42718ad880b70f1c016401380ee01bc6a2803f02ce37d2000c0010382004c000827d17520c4487b81d902ca13740cc400184fa3f84924800100d205940ba827d011a004c133805b0a1501a60858069094e06fa049c241208d000613e924f04fa3f8482390f7002600040ec80931e720662034c68304ce01a2049c01301260006000827d1d3647dc33486bf02a20d1408b81be800309f474d90f700260274058800103c2154a000c075000102c613e809d1d1205840588225031502c613e8e9b21ee19a435f869b02920ca204ec01303b21b84049c57f03b200f2047c16d127607bc74d40138026017e17c810b1195004e2cb827d0cd21afc009868300be020c1ac8329088e1afc0b0865302ae10a41e44013811e467c090887d002609f485c816b1fc1023e090827d0cd21afc049803f0846023a049c27d0cd21afc214808f8a1a0274194867f0a25004e13e80130d563a6a009c69702960eb413e86690d7e0ca407a803701724924301820d248240140b9816102ea023c23b847b0122080407780d30852094c435819f19b634140098004811f477c329408d83e61b6a045c67f0de638f2040c55d0bf219cc18187b280c3183c04581ae80b30d9c1bb404b849e) (ReplayFast.packedGroup 6 0x26bc03680ef016e020c24e92e9191e324c05187c681df3da401e86ed09be43bc4d7806d25fe20cc4058b87133901b605789ab1cce201497f402381d245747b4803d004643bc353808900da03bc05789ab0d62127433e843d0cb64bfc6f58e011942200c159871881df3da401e80e9004643bc044915d0d4e1bb420980ef016e127409e8e2681df137c7b4803d0ba6104c97f880b101a1e94385811d0a4a096c0c6834280db25d44bb88330141008e0748f69007a008c4bc897519f60282011c0e91ed201b47b4842f00460cb4084406d807a03bc7ed89af085e008c6f2834100da3a0c6c040ef81de02bc04f80790bae097415e40ef81de0c944a440ef8ba60c94536894c81d31bb426f803901d227347f689a481d300e47b4803d0cb626d426f90ef138212747c189a4816719fc37a8eec805302cc01440ad943a14dc028c0511a962e5c6a7405180a238cc2338e1c80a32e5c7fc4023935e37f2009c013032a31b2009c17924a201340a380230c7e193432a8647002609c2011d251219605b402684ab0a9214f42988147099a0144320864f0c9203cc0c78271054604042c981a3027e18f4056847916e2227401181c516ee250a028d2510a7a15246578370800f1af4028800681af055406c400b8016035a073c00b0251038600580e881bf002c9a540dd8016288206cc00b05c903560058f6481a7002c42a40cb8016214205ec00b0e0102de00589c2815f002c4db40a18016260a04fc00b139d027600589968137002c4f34095801625b2043c00b09b9020e00589a680f3002c4ab407180162782037c165061d018e005820700621b7c29b8701016e4a1a02dc14702f23c94943405984f640bc865920e808f0d84226805a80770a145494039801627aa019c5510336154a017c187031603fc04e4027805e3bbc1c384fd01c1008e0118cc3043232f2011c21f043a364a010c17b02da1342008c1611f59003e00589ee801b0b1c0a1856480170084005800d10fa2552005c00f00720ffc006802100462534308800b001e003401080390d6a00447c28f99085e01bc26f8c9b128e252400ac0a323d90046377800e8017002c010800d1295003e006802100462534007800d004200e401e894706260cbc05e903d1289003e006802112b10036006800f00460c5c4c6400f9ef6003443e903d0042008c087800f16322a7c15c85d701e1003e006903d10fa043c01180390bc6003c5ba80f51561003e006903d10fa043c01189cd004617d412e811e801b003481e8014801b003421f8121001e0c4c27292a10f7a20641978f171326161c2c4803b01dd003e0198999002a00cc0088121001a003c2c78136801f07f40078587026d003e007843f13da178c1db86b504ba039c5458c7d172a12cc01387ba80230c5c00a800d024200440198998802319a421f86b906261394950832b065e1ef400880de8067311c00a401984ba07f40734015801a048400a8019008e00cc03c868310be27b412e89e9082a178c1db86b50be62e3c073861703f207f43f48ee30f1612e492383d507a2054c04c8365200a1ae457f8ad9249a23942ee81b900c6001a019c047002a048400683b7087e002c3778119205a16c42f58f9709be12cc98587bb0f4a00cc5b38b690be60372019c6ef007240b42d88f970cfe1b9c08c8ca7085e01c426f86ef0cda02bc147800b209211dc24581750065011e00a80592492005402c827d001a048400c866900f2161c09c815309721ee43d089e3008e286c0d48103190101e600589c480b30034090801500e2162400c858700b201e418b8b0280f30edc20a8b8e8033002c00c8083087e4a843de881909ca0c4c03c885f1a7101e62c4868100f1020e21f92a10f7a206427287b71df225f203cc32b00f204d4197930b01dd01e61988aae803310fc95087bd103213942f5809f205a3c5c37c8f36802b048400a84e5001a0c4c01d8019013e360c085403b89ca4c2a00cc33112f9005600c8121001a002c19080790dde00545358ca714c600ec05040158cfe00542c7896680f3032c2c78a8c80e30c5c0124059862e2bfa00cc019026e097430880210dde000c71d860d01a5006600c85eb0dde15aa00cc32112dd0036006800b133a00640908f7b13521a0c332843f01360164137828305160a2451a867718e60564527865f009229542f585a280b3020c03c81530129006601c803d001a002c4ce887d0d06199403889a91e6a269407d832b00f20a0c4b9400d862e261a005c87d00160034010801906422562013c021082a3c8c2f98587064228c2006c0190242002c006849d09c2008401380591f66251c270849d004e01647d9807181aa269202cc02106422542013c67f0cc61274147844109c21ad422d802100461ae42f585910b0e009c190836500b23cec986826f141a48bc3d1401980320484005800d00e2163c04340cb801e2a1a043c95f093a13847d9896680e30484005801900e2003424e84e1010e295c7d980a19cfe2a0a043c01f12bd01c601c86ef0df2045c0508a8c8033006437781210016003433280190196368c24e8021010e007c15c807101b2000c17b824125a2340c70b8cd8803f1274270801e810f39fc24e84e1010e2692065cda308b602244d2845b0dde39fc044849d09c2021e7d989de8033116c01c80191b6a116c00c81210016)) (q (ReplayFast.packedGroup 6 0x5c0098045005a3684288828707de2c92016c0450026005c0088029005a00cc1038031064600fc0148011002e004c191808713fe2a0453882b1004a1ff201fc1db010e299c71c403384d207dc693403184d63d1a016c02d005f098c018402d8bd2081c3288da10a221a0c1438f3d07f2036c3ae871b10dd00a601480170646258c009832312be3ae40a9830e805349240094011802602cc009802f00be09f428b832300524714008802d006606540b8816d02de24ec047804d007e40f469680c703ea38d41c88d510262225439d84530f0e385424f855f015900ce0168013005e09f401480111fb6005c02c805f0082363c027834d000609840d98033047a01fc8e3842104021452016c02f002609f400b805901ee00a4021804f00b61afc334805f207a159413e80111fb6078c1308243047a01348e38201005a1a9c494402da38e00b41108225253601241ae82d30a2a014402b8976808709f40088fdb238a078c02f86bf00c605b449d8243020e06d40fa80c48053004c017805904fa145c192802901be03dc021820d207a40144a1808f1fe206c42c582f521be204c38490aa8087004c81e8043202d013e17b808d009d010e0098325008605cc35388ca80871afc334805f0aca250c021805b80b60d343538f0280b735a41a586a71b6d010e0499047047a1a9c02d834b0086332a02dcd711ac634ba021c34b1a6a186c6774029802600bc02c8323064a010c02080671b1e0bdc1a6800301264b44014404380b2017c13e86690d7e0654106903d200a15940b8816d02de023c6a88d2d0182337401f80430256000c1c8858b018629bc58681dd1b65016637f8001208e083400e9004809f3c0c1a591fe805f0c8c022896f0026081c191802512be196c96185df1de211444b4858712cd0096195833121b2256a00bc323005e257c2ef801302ca013c017802502aa050425f81230646196c961880b0fa601645408e43150e3b0c2c785f1002e25aa02cc06f0025013e017804586460ad2017d24100250096009924106460c944a0801302aa05940a084bf09be048c35f8323064a4cdc7d6832b050611f4012931110261c2496192ff14ad00968e28a39146a196c02280cd147a015451b401381b200945ad831900260164017804f13a23fb44c3404f8ffa01140348aec808b0a5c97f402f805e016400980d9004a2d6c18c804f05b20114574865b09e22b4c02d8af5145e3f7c4c98efd152d016e85f858915e6391c4c9404585b20114272865b00b601a685f858915d6415c4c9405b817a01b4814827b05e2409c77e80a2809f00943a14045820a01a2017cb5b01b2013c17b82f905e201640128045005e1a0c353805b00ea010417d8ebc805f2d6c0128059009e004c01782f10d4e01aa036ca951fbe2bb2035c05b00ea0cec176405b86763822022c2f7021a12ac02681b1014e4a6c130822c805f0c6406c8013009e01640128b5b0cd2016c81382f705f206740d2806b00da0104039833b16b238246358695008a0e6c01782a30452113c1b0835f047646ba039c0b1043501b617b89870bbe06c42c5865b13263bc44cc406b834a1a0c25184fd01763ee40d8405b863203644c3804f00b200945ad81a9037a196c7c5880b0fa6196c17c82f1033a4114035404f809e016c0208b5b02f614f40dd8e9a80b7013c039805b00cf3ddc6c7405b804a013c5ad8059064a382419d824100da00a2027cb5b004a036403b8349009e0d2c462851700b2004c18c898700b60cec6bc854b0a9214dc7f98de51c02381c69b839d010a355c167816f22ee0dd4033404f81ee098c027407796b6016406c802500ee01ec03a853b0a7e150c153821a80f7376c19d8263237640bc6db8179240101de02c802501ee016c19d8dda80b72d6c06c831904f6409c7d281a9130e1ca44c8405981b200945ad831906560d0419f833d113a09ec81c82f1216241747d290cb03aa196c4c9805b012228fc02c405b85e240e4101807700b602f422c40779aca01dc6ba40298052341a03bc2630179016656f8b028053001466e401381b200945ad8013067e0cac35e8029019e22741778304805300a419580bd01fa2272014c6bd00b21a9c462802880b3098c0014013804a0c644cc865b00260c644c38ef7107d00a6097847c80431af41778076802703640128b5b0cd2008400980e1017a1a9c01488c5025e045470f82ef01f1004e35e801305ee0bc42d94021804a03645ad808900260bc419d8b5b004a036404480130d7a0c9469d802100b20a74325406b95f625f47ef8afe80b31af402c829b0c95016668e82f105f23a246cd827f03d236a487e806b21f6077a010cb5b004a036418c801306460164355802080b3112c323865509623a2468e81b5112a039405f80070e62356403d815a80432d6c17882f90632009406c89870222424432d80211af62aa405c8acd01d62be457a8fdf152d00860f2817b02f2095a009c669118a04bc02c8ddf06960d246bd800302260d6474d80210026465a02cc33b04f61684813902900b2028e7d28e0e81131af406c802516b6038405e86a7118a04bc08a853701120cec13d863d204e1a1417084c7049a088c0c34089a486376a012c319130e0c64012406d82f240ba013c425004d005e00b8f8a80473da4011808701d2457437684df1ed200f48778089027a) (ReplayFast.packedGroup 5 0x8bc00c8e808053071c12d820314c2012c812400fa54a003a013c027001d0096048800e80470514007401fa54e003a00ec51d001d006e2c7800e8033162400740178bd2003a00ac263001d004e1b680e6801f000401c400d800a003a004c00100f1001600b809d0d6e004c01c8083000a1f9437a803d082a38fc26f8339001249e4284800d013e004404d855d0029002600980050fca00e404186f5007a38fc05b80190a0e002200cc0b70072020c01e8011170e1f1c9744017a07a0016009803901061834002867f01660cdc00e803d0046442c05b8009803e027a002c0a10106183400980390d7602740028abf007a10540048011076a0c5c03c80dd240e2e3c0384009802600e4041860d014202740028abf007a105433f8f850a1245ac00d809b001201c400b809f076e006403c807d01b9006635b85d50031005e009803901061834050809d000a2afc01e84150cfe3e148b585090036026c00480710d76005a002c2790d6e020c306801300721aec05b867d087a001401e849d003e18dc04f80710b0e026c2e48011002f0f047758016800b10f400980390106175430686f500ca4d1c7cc8011013e137c2088f43101e1eec3ca80d1062e001200ec60d00260cdc845903d0045004e12f80131eaa02740eb8017862e01e2009c0131f0202da009c083002600f42c7808b00e24be400840139882027c2c7919f00e2137c985808280230004057400d8fca07543bb82a0800717b41038289042206dc1578cce8003000c000801100260c8c0158153001a00a41038025002e0ac4387801d14ad005e19180170006258a015c02b0053000c01487388057000c00b832312c6004c0068e550656000c000801106460ac44af801d81c62aec53e400d808a000e0099017002200a400080bd002e000c043850a8007004c1928017002200a400080bd001a000c64081610d0602a40fa832b0055000e043816d02e633746c78341069a38240018241000a341a006c05f0d7e1a141789039204e40a401b83b1007612bc0998161040100060068013207a4c54009800d04fa00a400880170d7e411c106901702ba0074000802b0bd211f41318fd9006500ae0098029202e054c00b8325128600ac4e88eb9142500ae0088017064a19dc4a682b10f91003602280290022005c009800d006200ba006c02d0d4a00a40088017001a021c0d0400d8026005c0088029005a00c435f868304c600ac7f08e5500aa0744320800d055900ae13191bb0d7e11f42f481e3040e05cc0bb8b59060e00cc015858f06ea34541a688468067051402e861f055900c610385e903c61afc288814507f60322016c0290022))) (q (q (ReplayFast.packedGroup 4 0x240088094801f004c0128083003e003c0508011801a0cc401e83132482027a007c013000601c400f80a1001a0cc404a8009087e027c91d803d24ee020c00885db23323aec94e4009801a19dc3598ba30642204c0048017001d004e00680a10cee0cc476488170fa6000c0388e430105000e00d800300f2003441d80a0801f003419890df0f8217f4008801d07820354002800d06621f0436a80e70016009c04d40038026007c33780950bda081c35f800501420034198867703c6000c0418023002217f476388150eda2edc0078123013e002c939400f801a028433b83310bfa3b1c40b8795076a00f420780b5015600540e3801f040e003a009c01f0142003419886770bea3b2440b88190f1a1e94385800301061754009803d256a105412d834d2526026491e809f02ca486c0a040138cde020c2ea81e3000a003433b83311d92206c38688170f1a025417485ed0d7e048c04f83b700520d4412d92930132014c1ea84df0026002c20680608053175433b8331069a2f6200fc02f000a003405086770662007c764809d102e1e944218009102a1db413c833b069200a415d402f8142007c06e800d0cee0cc476488170f4a210c0048203005a01c42e88bd8805b00342fa90c10baa020a015c0190135007e06c8017000a0cec101801f002a) (ReplayFast.packedGroup 3 0x3c04e8283040e3f9408d8310801f00240028025007a027c006832f0626020a005c00d0012001401280d50032026c78b88131dc6205c2fc855d00f200f404f80d30196020c35983b72542178c18b8f110f6603b42218034800b000c0028079062e40f404e400580060014532809c800b080c006832f0106175404f83b70012001400186b3087e1c940058efd01361b5440b881510261e94771831509720254040802d0cbe01c2004c09f00120edc0414009816e027c00692eb1f7e17e40154003801a028433b80050662003c0418003013e039c93940038006048c00f40038142007c00180710026003c05b8083087a)) (q (ReplayFast.packedGroup 1 0x112c752803b017e001c023824b048e025c0bf80a501ad0026147800905fa0372004c09d000a05941868002800b000c006809f00120014012803d0016) (ReplayFast.packedGroup 0 0x1000a1af4001868500120254178827b0c4a008474d902705c2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26729 : (runProg 6 (evenMask 217) (s26729,get4 s26729 0) p26729).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6655 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h42 h46 h64 h78 h79 h87 h96 h102 h106 h116 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u94 := (R u30 Z1500 30)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s26729 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3868,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1044 u23 23),Z5107,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2024,Z6234,Z2024,Z2024⟩,⟨(R u117 Z2835 117),(R Z7787 u46 46),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u1 Z186 1),Z4182,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u121 Z1271 121),Z5402,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2226,(R Z6628 u64 64),Z2226,Z2226⟩,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨Z436,Z4604,Z436,Z436⟩,⟨(R u30 Z1453 30),Z5579,(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨Z2435,Z7028,Z2435,Z2435⟩,(R Z3314 u96 96)⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R (R Z4962 u15 15) u79 79),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1788,Z5831,Z1788,Z1788⟩,⟨Z2659,(R Z7475 u46 46),Z2659,Z2659⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3914,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1103,Z5164,Z1103,Z1103⟩,⟨Z2061,(R Z6348 u64 64),Z2061,Z2061⟩,⟨(R u116 Z2897 116),(R Z7827 u46 46),(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R Z254 u14 14),Z4308,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1328,(R Z5447 u102 102),Z1328,Z1328⟩,⟨Z2273,(R Z6673 u46 46),Z2273,Z2273⟩,(R u124 (R u116 Z3092 116) 124)⟩,⟨⟨(R Z541 u79 79),Z4670,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u32 (R u30 Z1511 30) 32),(R Z5691 u102 102),(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7157 u64 64),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3375⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4995 u15 15) u79 79) u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1851 68),Z5970,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2726 53),Z7554,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3696⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4096 u15 15) u79 79),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u87 Z1163 87),(R Z5328 u102 102),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R u57 Z2095 57),(R Z6448 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u4 Z345 4),Z4386,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1369,Z5508,Z1369,Z1369⟩,⟨Z2325,(R Z6805 u64 64),Z2325,Z2325⟩,Z3158⟩,⟨⟨(R u68 Z577 68),(R (R Z4905 u15 15) u79 79),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 (R u30 Z1609 30) 32),Z5730,(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨Z2495,Z7275,Z2495,Z2495⟩,Z3425⟩,⟨⟨Z913,(R (R Z5025 u15 15) u79 79),Z913,Z913⟩,⟨(R u117 Z1911 117),Z6074,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2745 117),Z7661,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4128,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u87 Z1211 87),Z5366,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2196,(R Z6530 u64 64),Z2196,Z2196⟩,(R u57 Z2955 57)⟩,⟨⟨Z384,(R Z4496 u102 102),Z384,Z384⟩,⟨Z1391,Z5554,Z1391,Z1391⟩,⟨Z2402,Z6914,Z2402,Z2402⟩,Z3256⟩,⟨⟨(R u78 Z633 78),(R (R Z4943 u15 15) u79 79),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u65 Z1703 65),Z5798,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7394 u46 46) u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3493⟩,⟨⟨(R u4 Z984 4),(R (R Z5045 u15 15) u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1985,(R Z6154 u46 46),Z1985,Z1985⟩,⟨(R u53 Z2762 53),(R Z7708 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3876,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1059 117),(R Z5130 u102 102),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2028,(R Z6290 u64 64),Z2028,Z2028⟩,⟨(R u117 (R u87 Z2845 87) 117),(R (R Z7793 u46 46) u64 64),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4266 u102 102),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1279 121),Z5410,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2233,Z6642,Z2233,Z2233⟩,(R u121 Z3037 121)⟩,⟨⟨(R u78 Z472 78),Z4624,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1487,(R Z5656 u102 102),Z1487,Z1487⟩,⟨Z2444,(R Z7035 u64 64),Z2444,Z2444⟩,Z3331⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R (R Z4968 u15 15) u79 79),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1813,Z5842,Z1813,Z1813⟩,⟨(R u124 (R u116 Z2697 116) 124),Z7480,(R u124 (R u116 Z2697 116) 124),(R u124 (R u116 Z2697 116) 124)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4064 u15 15) u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1118,Z5174,Z1118,Z1118⟩,⟨Z2066,Z6372,Z2066,Z2066⟩,⟨(R u116 Z2903 116),Z7834,(R u116 Z2903 116),(R u116 Z2903 116)⟩⟩,⟨⟨(R Z277 u102 102),(R Z4324 u102 102),(R Z277 u102 102),(R Z277 u102 102)⟩,⟨(R Z1337 u94 94),Z5474,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u124 Z2278 124),(R Z6688 u64 64),(R u124 Z2278 124),(R u124 Z2278 124)⟩,(R u124 Z3097 124)⟩,⟨⟨Z546,Z4686,Z546,Z546⟩,⟨(R u30 (R Z1525 u14 14) 30),(R Z5701 u102 102),(R u30 (R Z1525 u14 14) 30),(R u30 (R Z1525 u14 14) 30)⟩,⟨Z2482,(R Z7166 u64 64),Z2482,Z2482⟩,Z3382⟩,⟨⟨Z864,(R (R (R Z5001 u15 15) u79 79) u102 102),Z864,Z864⟩,⟨(R u68 Z1859 68),Z6000,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2732 53),(R Z7604 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3713⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4103 u15 15) u79 79),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u87 Z1169 87),Z5334,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨(R u121 Z2125 121),Z6474,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u4 Z352 4),Z4402,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1374,(R Z5526 u102 102),Z1374,Z1374⟩,⟨Z2336,(R Z6828 u64 64),Z2336,Z2336⟩,(R Z3206 u94 94)⟩,⟨⟨(R u68 Z586 68),(R (R Z4910 u15 15) u79 79),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 (R u30 Z1617 30) 32),Z5737,(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨Z2499,(R Z7282 u64 64),Z2499,Z2499⟩,Z3441⟩,⟨⟨Z932,(R (R Z5030 u15 15) u79 79),Z932,Z932⟩,⟨(R Z1919 u102 102),Z6090,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u117 Z2750 117),(R Z7672 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4142 u102 102),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1221,Z5383,Z1221,Z1221⟩,⟨Z2208,Z6582,Z2208,Z2208⟩,(R u124 (R u121 Z2976 121) 124)⟩,⟨⟨(R u1 Z398 1),(R Z4512 u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1395 32),Z5559,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2407,(R Z6970 u64 64),Z2407,Z2407⟩,Z3260⟩,⟨⟨Z645,(R (R Z4947 u15 15) u79 79),Z645,Z645⟩,⟨(R u42 Z1729 42),Z5803,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2560,(R Z7430 u46 46),Z2560,Z2560⟩,Z3505⟩,⟨⟨(R u68 Z1004 68),(R (R Z5050 u15 15) u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1998,Z6178,Z1998,Z1998⟩,⟨(R u117 Z2783 117),(R Z7722 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3881,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1067 117),(R Z5136 u102 102),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2033,Z6306,Z2033,Z2033⟩,⟨Z2859,(R Z7807 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z214 65),Z4286,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u30 Z1294 30),(R Z5419 u102 102),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2237,Z6654,Z2237,Z2237⟩,(R u121 Z3041 121)⟩,⟨⟨(R Z514 u15 15),Z4636,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R Z1498 u94 94),(R Z5662 u102 102),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2451 u79 79),Z7087,(R Z2451 u79 79),(R Z2451 u79 79)⟩,Z3351⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z4973 u15 15) u79 79),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1818,Z5852,Z1818,Z1818⟩,⟨(R u124 (R u116 Z2706 116) 124),(R Z7487 u64 64),(R u124 (R u116 Z2706 116) 124),(R u124 (R u116 Z2706 116) 124)⟩,Z3682⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z4076 u15 15) u79 79) u102 102),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1125,Z5186,Z1125,Z1125⟩,⟨(R Z2078 u102 102),(R Z6398 u64 64),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u57 Z2914 57),(R Z7841 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u87 Z317 87),Z4356,(R u87 Z317 87),(R u87 Z317 87)⟩,⟨Z1341,Z5481,Z1341,Z1341⟩,⟨Z2295,(R Z6706 u64 64),Z2295,Z2295⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u4 Z555 4),Z4704,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1560 32),Z5717,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2487,(R Z7201 u64 64),Z2487,Z2487⟩,Z3412⟩,⟨⟨Z888,(R (R Z5006 u15 15) u79 79),Z888,Z888⟩,⟨(R u116 (R u68 Z1864 68) 116),(R Z6014 u46 46),(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,⟨(R u117 Z2737 117),(R Z7627 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3729⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z4113 u15 15) u79 79),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u87 Z1177 87),(R Z5355 u102 102),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u42 Z2150 42),(R Z6491 u64 64),(R u42 Z2150 42),(R u42 Z2150 42)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u68 Z366 68),Z4416,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1379,Z5534,Z1379,Z1379⟩,⟨Z2346,(R Z6855 u64 64),Z2346,Z2346⟩,Z3211⟩,⟨⟨(R u68 Z592 68),(R (R Z4915 u15 15) u79 79),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R u32 Z1631 32) u64 64),Z5749,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2503,(R (R Z7289 u46 46) u64 64),Z2503,Z2503⟩,Z3469⟩,⟨⟨(R u87 Z956 87),(R (R Z5035 u15 15) u79 79),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R Z1945 u46 46),Z6114,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2754 53),(R Z7681 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4156,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u57 Z1239 57),Z5390,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2217,(R Z6598 u64 64),Z2217,Z2217⟩,Z2999⟩,⟨⟨(R u65 Z418 65),Z4532,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u124 Z1424 124),Z5565,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2415,(R Z6991 u64 64),Z2415,Z2415⟩,Z3292⟩,⟨⟨(R u78 Z682 78),(R (R Z4952 u15 15) u79 79),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R Z1761 u102 102),Z5816,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u116 Z2599 116),(R Z7440 u46 46),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3586⟩,⟨⟨(R u116 (R u68 Z1012 68) 116),Z5074,(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨Z2007,Z6198,Z2007,Z2007⟩,⟨Z2806,(R (R Z7729 u46 46) u64 64),Z2806,Z2806⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3885,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u30 Z1087 30),Z5146,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2052,Z6326,Z2052,Z2052⟩,⟨(R (R Z2884 u52 52) u64 64),Z7820,(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨Z228,Z4296,Z228,Z228⟩,⟨(R u30 Z1305 30),Z5425,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2241,Z6662,Z2241,Z2241⟩,(R u124 (R u116 Z3087 116) 124)⟩,⟨⟨Z523,Z4652,Z523,Z523⟩,⟨(R u32 (R u30 Z1504 30) 32),(R Z5683 u102 102),(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨Z2459,Z7122,Z2459,Z2459⟩,Z3357⟩,⟨⟨(R u1 Z814 1),(R (R Z4978 u15 15) u79 79),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1831 4),Z5871,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u116 Z2715 116),Z7516,(R u116 Z2715 116),(R u116 Z2715 116)⟩,Z3689⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4088 u15 15) u79 79),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u87 Z1157 87),Z5320,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨(R Z2082 u102 102),Z6422,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u121 Z2930 121),(R (R Z7850 u46 46) u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4373 u102 102),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1358,Z5492,Z1358,Z1358⟩,⟨(R Z2320 u46 46),Z6779,(R Z2320 u46 46),(R Z2320 u46 46)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u4 Z563 4),Z4720,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u87 Z1597 87),Z5725,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2491,Z7262,Z2491,Z2491⟩,Z3418⟩,⟨⟨Z899,(R (R Z5011 u15 15) u79 79),Z899,Z899⟩,⟨(R u53 Z1885 53),Z6030,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2741 117),Z7640,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3737⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4118 u15 15) u79 79),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u87 Z1181 87),(R Z5361 u102 102),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R (R u42 Z2161 42) u46 46),Z6506,(R (R u42 Z2161 42) u46 46),(R (R u42 Z2161 42) u46 46)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u68 Z373 68),(R Z4480 u102 102),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1387,Z5541,Z1387,Z1387⟩,⟨(R u78 Z2384 78),(R Z6877 u64 64),(R u78 Z2384 78),(R u78 Z2384 78)⟩,(R Z3235 u64 64)⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4920 u15 15) u79 79),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u65 Z1692 65),Z5792,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2507,(R Z7369 u64 64),Z2507,Z2507⟩,Z3475⟩,⟨⟨Z970,(R (R Z5040 u15 15) u79 79),Z970,Z970⟩,⟨(R Z1950 u46 46),Z6138,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2758 53),Z7699,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4164,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u57 Z1248 57),Z5397,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2222,Z6610,Z2222,Z2222⟩,(R u57 Z3013 57)⟩,⟨⟨(R u65 Z427 65),Z4552,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u124 Z1436 124),Z5571,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2429,(R Z7021 u64 64),Z2429,Z2429⟩,(R u124 Z3301 124)⟩,⟨⟨(R u78 Z689 78),(R (R Z4958 u15 15) u79 79),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1765,Z5822,Z1765,Z1765⟩,⟨(R Z2634 u52 52),(R Z7457 u46 46),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3619⟩,⟨⟨Z1023,Z5087,Z1023,Z1023⟩,⟨Z2014,Z6214,Z2014,Z2014⟩,⟨(R u53 Z2817 53),(R Z7778 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3873,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z5109,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z2025,Z6262,Z2025,Z2025⟩,⟨(R u117 (R u87 Z2836 87) 117),Z7788,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u1 Z187 1),Z4184,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R u121 Z1274 121),Z5404,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2228,Z6630,Z2228,Z2228⟩,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨Z440,Z4608,Z440,Z440⟩,⟨Z1464,Z5583,Z1464,Z1464⟩,⟨Z2438,(R Z7030 u64 64),Z2438,Z2438⟩,Z3319⟩,⟨⟨(R u78 Z700 78),(R (R Z4964 u15 15) u79 79),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1796,Z5834,Z1796,Z1796⟩,⟨Z2665,Z7476,Z2665,Z2665⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4052 u15 15) u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1108,Z5165,Z1108,Z1108⟩,⟨Z2062,Z6354,Z2062,Z2062⟩,⟨(R u116 Z2898 116),(R (R Z7829 u46 46) u64 64),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z257,Z4310,Z257,Z257⟩,⟨Z1330,(R Z5448 u102 102),Z1330,Z1330⟩,⟨(R u124 Z2274 124),(R Z6674 u46 46),(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R u124 (R u116 Z3093 116) 124)⟩,⟨⟨Z543,Z4671,Z543,Z543⟩,⟨(R u32 (R u30 Z1513 30) 32),(R Z5692 u102 102),(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7159 u46 46),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3376⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4996 u15 15) u79 79) u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1853 68),Z5982,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2727 53),(R Z7556 u64 64),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3707⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4098 u15 15) u79 79),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u87 Z1164 87),Z5331,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨(R u57 Z2100 57),Z6450,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u4 Z346 4),Z4390,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1370,(R Z5521 u102 102),Z1370,Z1370⟩,⟨Z2328,Z6820,Z2328,Z2328⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u68 Z580 68),(R (R Z4906 u15 15) u79 79),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1611 32),Z5731,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2496,(R Z7277 u64 64),Z2496,Z2496⟩,Z3427⟩,⟨⟨Z914,(R (R Z5027 u15 15) u79 79),Z914,Z914⟩,⟨(R u117 Z1913 117),Z6078,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2747 117),(R Z7663 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3758⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4130,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u87 Z1212 87),Z5369,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2198,(R Z6532 u64 64),Z2198,Z2198⟩,(R u57 (R u42 Z2956 42) 57)⟩,⟨⟨Z387,(R Z4500 u102 102),Z387,Z387⟩,⟨Z1392,Z5555,Z1392,Z1392⟩,⟨Z2403,(R Z6916 u64 64),Z2403,Z2403⟩,Z3257⟩,⟨⟨(R u78 Z634 78),(R (R Z4944 u15 15) u79 79),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1706,Z5800,Z1706,Z1706⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7419 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3495⟩,⟨⟨(R u4 Z987 4),(R (R Z5046 u15 15) u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1986,(R Z6166 u64 64),Z1986,Z1986⟩,⟨(R u53 Z2763 53),(R Z7717 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3877,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z5131 u102 102),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z2029,Z6294,Z2029,Z2029⟩,⟨(R u117 Z2846 117),(R Z7795 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4268 u102 102),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 Z1280 121),Z5411,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2234,(R Z6650 u64 64),Z2234,Z2234⟩,(R u121 Z3038 121)⟩,⟨⟨(R u78 Z478 78),Z4626,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1495 u94 94),(R Z5657 u102 102),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2448,(R Z7078 u46 46),Z2448,Z2448⟩,Z3337⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R (R Z4970 u15 15) u79 79),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1814,Z5845,Z1814,Z1814⟩,⟨(R u124 (R u116 Z2700 116) 124),(R Z7482 u64 64),(R u124 (R u116 Z2700 116) 124),(R u124 (R u116 Z2700 116) 124)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4066 u15 15) u79 79),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1121,Z5177,Z1121,Z1121⟩,⟨Z2073,Z6378,Z2073,Z2073⟩,⟨(R u116 Z2904 116),(R Z7836 u64 64),(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨Z281,Z4328,Z281,Z281⟩,⟨Z1338,Z5475,Z1338,Z1338⟩,⟨(R u124 Z2285 124),(R Z6690 u46 46),(R u124 Z2285 124),(R u124 Z2285 124)⟩,(R u124 (R u116 Z3098 116) 124)⟩,⟨⟨(R u4 Z548 4),Z4688,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1553,(R Z5703 u102 102),Z1553,Z1553⟩,⟨Z2483,(R Z7167 u46 46),Z2483,Z2483⟩,Z3384⟩,⟨⟨Z879,(R (R Z5003 u15 15) u79 79),Z879,Z879⟩,⟨(R u116 (R u68 Z1860 68) 116),Z6002,(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨(R u53 Z2734 53),(R Z7617 u64 64),(R u53 Z2734 53),(R u53 Z2734 53)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4104 u15 15) u79 79),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u87 Z1172 87),Z5338,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨(R u121 Z2126 121),(R Z6478 u46 46),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u4 Z353 4),Z4406,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1375,(R Z5528 u102 102),Z1375,Z1375⟩,⟨Z2342,(R Z6835 u46 46),Z2342,Z2342⟩,(R Z3207 u94 94)⟩,⟨⟨(R u68 Z587 68),(R (R Z4912 u15 15) u79 79),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 (R u30 Z1618 30) 32),Z5742,(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨Z2500,(R Z7283 u46 46),Z2500,Z2500⟩,Z3443⟩,⟨⟨(R Z938 u23 23),(R (R Z5031 u15 15) u79 79),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1925,(R Z6098 u64 64),Z1925,Z1925⟩,⟨(R u117 Z2751 117),Z7675,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4146,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1224,Z5386,Z1224,Z1224⟩,⟨Z2210,(R Z6588 u46 46),Z2210,Z2210⟩,(R u121 Z2977 121)⟩,⟨⟨(R u1 Z404 1),Z4520,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1396,Z5560,Z1396,Z1396⟩,⟨Z2409,Z6979,Z2409,Z2409⟩,Z3261⟩,⟨⟨(R Z651 u79 79),(R (R Z4948 u15 15) u79 79),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1735,Z5806,Z1735,Z1735⟩,⟨(R Z2581 u52 52),Z7431,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3521⟩,⟨⟨(R u116 (R u68 Z1006 68) 116),(R (R Z5052 u15 15) u79 79),(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨Z2001,Z6182,Z2001,Z2001⟩,⟨(R u117 Z2784 117),(R Z7723 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3882,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1069 117),(R Z5137 u102 102),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2038,Z6314,Z2038,Z2038⟩,⟨(R (R Z2880 u52 52) u64 64),(R Z7811 u64 64),(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z218 65),Z4288,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u30 Z1299 30),Z5420,(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2238,Z6655,Z2238,Z2238⟩,(R u124 (R u116 Z3083 116) 124)⟩,⟨⟨(R Z515 u15 15),Z4644,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1499,(R Z5678 u102 102),Z1499,Z1499⟩,⟨(R Z2452 u79 79),Z7089,(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3352⟩,⟨⟨(R u78 Z797 78),(R (R Z4974 u15 15) u79 79),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u4 Z1822 4),Z5855,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u124 (R u116 Z2707 116) 124),Z7503,(R u124 (R u116 Z2707 116) 124),(R u124 (R u116 Z2707 116) 124)⟩,Z3683⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4078 u15 15) u79 79),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1126 u94 94),Z5192,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2079 u102 102),Z6406,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u57 Z2917 57),(R Z7843 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u87 Z323 87),Z4362,(R u87 Z323 87),(R u87 Z323 87)⟩,⟨Z1342,Z5482,Z1342,Z1342⟩,⟨(R Z2316 u46 46),(R Z6708 u64 64),(R Z2316 u46 46),(R Z2316 u46 46)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u4 Z557 4),Z4708,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1566,Z5718,Z1566,Z1566⟩,⟨Z2488,(R Z7237 u64 64),Z2488,Z2488⟩,Z3413⟩,⟨⟨Z892,(R (R Z5007 u15 15) u79 79),Z892,Z892⟩,⟨Z1871,Z6018,Z1871,Z1871⟩,⟨(R u117 Z2738 117),(R (R Z7629 u46 46) u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3732⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4114 u15 15) u79 79),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u87 Z1178 87),(R Z5356 u102 102),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u42 Z2151 42),(R Z6492 u64 64),(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u68 Z367 68),Z4418,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1381,Z5535,Z1381,Z1381⟩,⟨Z2347,(R Z6868 u64 64),Z2347,Z2347⟩,(R Z3232 u64 64)⟩,⟨⟨Z599,(R (R Z4916 u15 15) u79 79),Z599,Z599⟩,⟨(R u1 Z1663 1),Z5752,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2504,(R Z7291 u64 64),Z2504,Z2504⟩,Z3470⟩,⟨⟨Z958,(R (R Z5036 u15 15) u79 79),Z958,Z958⟩,⟨(R Z1946 u46 46),Z6122,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2755 53),(R Z7682 u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4158,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u57 Z1242 57),Z5391,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2219,(R Z6600 u64 64),Z2219,Z2219⟩,(R u57 Z3010 57)⟩,⟨⟨(R u65 Z421 65),Z4536,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u124 Z1429 124),Z5566,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2418,(R Z7005 u46 46),Z2418,Z2418⟩,(R u124 Z3295 124)⟩,⟨⟨(R u78 Z683 78),(R (R (R Z4954 u15 15) u79 79) u102 102),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1762 u106 106),Z5817,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u116 Z2602 116),Z7441,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3591⟩,⟨⟨(R u68 Z1013 68),(R Z5076 u102 102),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2008,Z6202,Z2008,Z2008⟩,⟨(R u53 Z2807 53),(R Z7731 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3886,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1088,Z5147,Z1088,Z1088⟩,⟨Z2053,Z6330,Z2053,Z2053⟩,⟨(R (R Z2885 u52 52) u64 64),(R Z7822 u64 64),(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨(R Z249 u14 14),Z4298,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1316,Z5427,Z1316,Z1316⟩,⟨Z2242,(R Z6669 u64 64),Z2242,Z2242⟩,(R u124 Z3088 124)⟩,⟨⟨Z529,Z4656,Z529,Z529⟩,⟨(R u30 Z1505 30),(R Z5686 u102 102),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2461,(R Z7124 u46 46),Z2461,Z2461⟩,Z3359⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4991 u15 15) u79 79) u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u4 Z1833 4),Z5954,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2721 53),(R Z7538 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3690⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4090 u15 15) u79 79),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u87 Z1158 87),Z5321,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2083,Z6430,Z2083,Z2083⟩,(R u121 Z2931 121)⟩,⟨⟨(R u4 Z339 4),(R Z4374 u102 102),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1363,Z5498,Z1363,Z1363⟩,⟨Z2321,(R Z6789 u46 46),Z2321,Z2321⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u4 Z564 4),Z4730,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5726,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2492,(R Z7264 u64 64),Z2492,Z2492⟩,Z3420⟩,⟨⟨Z901,(R (R Z5021 u15 15) u79 79),Z901,Z901⟩,⟨(R u53 Z1888 53),Z6042,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2742 117),(R Z7642 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3738⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4119 u15 15) u79 79),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1182,(R Z5362 u102 102),Z1182,Z1182⟩,⟨Z2189,Z6510,Z2189,Z2189⟩,(R u57 (R u42 Z2952 42) 57)⟩,⟨⟨(R u68 Z377 68),(R Z4488 u102 102),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1388,Z5551,Z1388,Z1388⟩,⟨(R u78 Z2390 78),(R Z6878 u46 46),(R u78 Z2390 78),(R u78 Z2390 78)⟩,Z3237⟩,⟨⟨(R Z624 u14 14),(R (R Z4937 u15 15) u79 79),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨(R u65 Z1694 65),Z5794,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7376 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3488⟩,⟨⟨(R u4 Z973 4),(R (R Z5041 u15 15) u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1977,Z6140,Z1977,Z1977⟩,⟨(R u53 Z2759 53),(R Z7701 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3789⟩⟩,⟨⟨⟨Z175,Z4166,Z175,Z175⟩,⟨(R u121 Z1265 121),Z5398,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2223,(R Z6614 u46 46),Z2223,Z2223⟩,(R u57 Z3014 57)⟩,⟨⟨(R u65 Z428 65),Z4592,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1441 u96 96),Z5573,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2430,(R Z7023 u46 46),Z2430,Z2430⟩,(R u124 Z3302 124)⟩,⟨⟨(R u78 Z691 78),(R (R Z4959 u15 15) u79 79),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1777,Z5823,Z1777,Z1777⟩,⟨(R Z2635 u52 52),(R Z7460 u64 64),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3629⟩,⟨⟨(R u53 Z1030 53),(R Z5090 u102 102),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z2018,(R Z6218 u46 46),Z2018,Z2018⟩,⟨(R u53 Z2818 53),(R Z7781 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3874,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u117 Z1056 117),Z5114,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2026,Z6270,Z2026,Z2026⟩,⟨(R u117 Z2843 117),(R Z7790 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z192 1),Z4186,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u121 Z1276 121),Z5406,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2230,Z6634,Z2230,Z2230⟩,(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨(R u42 Z450 42),Z4616,(R u42 Z450 42),(R u42 Z450 42)⟩,⟨Z1473,Z5586,Z1473,Z1473⟩,⟨Z2439,(R Z7031 u46 46),Z2439,Z2439⟩,Z3321⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R (R Z4965 u15 15) u79 79),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1802,Z5837,Z1802,Z1802⟩,⟨(R u116 Z2693 116),(R Z7478 u64 64),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4058 u15 15) u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1114,Z5168,Z1114,Z1114⟩,⟨Z2064,Z6358,Z2064,Z2064⟩,⟨Z2901,(R Z7831 u64 64),Z2901,Z2901⟩⟩,⟨⟨(R u78 Z262 78),Z4312,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R Z1335 u94 94),(R Z5453 u102 102),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2275,Z6678,Z2275,Z2275⟩,(R u124 (R u116 Z3095 116) 124)⟩,⟨⟨(R Z544 u79 79),Z4672,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u32 (R u30 Z1515 30) 32),(R Z5696 u102 102),(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7160,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3378⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4998 u15 15) u79 79) u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u116 (R u68 Z1854 68) 116),Z5986,(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R u53 Z2728 53),(R (R Z7563 u46 46) u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3710⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4100 u15 15) u79 79),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u87 Z1165 87),Z5332,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨(R u121 Z2121 121),Z6462,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u4 Z347 4),Z4398,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1372,(R Z5524 u102 102),Z1372,Z1372⟩,⟨Z2330,Z6821,Z2330,Z2330⟩,Z3196⟩,⟨⟨(R u68 Z581 68),(R (R Z4907 u15 15) u79 79),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1612 32),Z5732,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2497,(R Z7279 u46 46),Z2497,Z2497⟩,Z3428⟩,⟨⟨Z916,(R (R Z5028 u15 15) u79 79),Z916,Z916⟩,⟨(R u117 Z1914 117),Z6082,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2748 117),(R Z7666 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4134,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u87 Z1215 87),Z5372,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2202,Z6570,Z2202,Z2202⟩,(R u124 (R u121 Z2973 121) 124)⟩,⟨⟨(R u1 Z389 1),(R Z4506 u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1393,Z5557,Z1393,Z1393⟩,⟨Z2404,(R Z6945 u64 64),Z2404,Z2404⟩,Z3258⟩,⟨⟨(R u78 Z635 78),(R (R Z4945 u15 15) u79 79),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1712,Z5801,Z1712,Z1712⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7423,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3498⟩,⟨⟨(R u68 Z999 68),(R (R Z5047 u15 15) u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1990,(R Z6168 u64 64),Z1990,Z1990⟩,⟨(R u117 Z2780 117),(R Z7719 u46 46),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3878,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R Z5133 u102 102),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z2030,Z6298,Z2030,Z2030⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z7799 u46 46),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u65 Z208 65),Z4272,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1282,Z5414,Z1282,Z1282⟩,⟨Z2235,(R Z6652 u64 64),Z2235,Z2235⟩,(R u121 Z3039 121)⟩,⟨⟨(R Z490 u106 106),Z4628,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1496 u94 94),(R Z5659 u102 102),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2449 u79 79),Z7079,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3339⟩,⟨⟨Z758,(R (R Z4971 u15 15) u79 79),Z758,Z758⟩,⟨Z1815,Z5846,Z1815,Z1815⟩,⟨(R u124 (R u116 Z2701 116) 124),(R Z7483 u46 46),(R u124 (R u116 Z2701 116) 124),(R u124 (R u116 Z2701 116) 124)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4068 u15 15) u79 79),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1123 u94 94),Z5181,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2076,Z6382,Z2076,Z2076⟩,⟨Z2905,(R Z7837 u46 46),Z2905,Z2905⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z4340,(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨(R Z1339 u94 94),Z5476,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u124 Z2287 124),(R (R Z6698 u46 46) u64 64),(R u124 Z2287 124),(R u124 Z2287 124)⟩,(R u124 Z3101 124)⟩,⟨⟨(R u4 Z551 4),Z4692,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1554 32),(R Z5704 u102 102),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2484,(R (R Z7169 u46 46) u64 64),Z2484,Z2484⟩,Z3385⟩,⟨⟨Z882,(R (R Z5004 u15 15) u79 79),Z882,Z882⟩,⟨(R u68 Z1862 68),Z6006,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2735 53),(R Z7619 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3725⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4106 u15 15) u79 79),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u87 Z1173 87),Z5339,(R u87 Z1173 87),(R u87 Z1173 87)⟩,⟨(R u121 Z2128 121),(R Z6489 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u68 Z361 68),Z4408,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1377,(R Z5530 u102 102),Z1377,Z1377⟩,⟨Z2344,(R Z6838 u64 64),Z2344,Z2344⟩,(R Z3208 u94 94)⟩,⟨⟨(R u68 Z589 68),(R (R Z4913 u15 15) u79 79),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 (R u30 Z1620 30) 32),Z5745,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨Z2501,(R Z7286 u64 64),Z2501,Z2501⟩,Z3445⟩,⟨⟨(R Z943 u23 23),(R (R Z5032 u15 15) u79 79),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1936,(R Z6100 u64 64),Z1936,Z1936⟩,⟨(R u117 Z2752 117),(R Z7677 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3775⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4148,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1234 u96 96),Z5388,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2212,Z6590,Z2212,Z2212⟩,(R u121 Z2979 121)⟩,⟨⟨(R u1 Z405 1),Z4524,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1418 u60 60),Z5562,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2412,(R Z6981 u64 64),Z2412,Z2412⟩,Z3263⟩,⟨⟨(R u78 Z679 78),(R (R Z4950 u15 15) u79 79),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1741,Z5807,Z1741,Z1741⟩,⟨(R Z2582 u52 52),(R Z7433 u64 64),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3575⟩,⟨⟨(R u68 Z1008 68),(R (R Z5053 u15 15) u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2004,Z6186,Z2004,Z2004⟩,⟨(R u117 Z2786 117),Z7724,(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3883,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1076,Z5141,Z1076,Z1076⟩,⟨Z2044,Z6318,Z2044,Z2044⟩,⟨(R (R Z2881 u52 52) u64 64),(R (R Z7814 u46 46) u64 64),(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z219 65),Z4290,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u30 Z1300 30),Z5423,(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2239,(R Z6658 u46 46),Z2239,Z2239⟩,(R u124 Z3085 124)⟩,⟨⟨Z517,Z4646,Z517,Z517⟩,⟨(R u32 (R u30 Z1501 30) 32),(R Z5680 u102 102),(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨(R Z2453 u79 79),(R Z7114 u46 46),(R Z2453 u79 79),(R Z2453 u79 79)⟩,Z3353⟩,⟨⟨(R u78 Z799 78),(R (R Z4975 u15 15) u79 79),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u4 Z1825 4),Z5856,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u124 (R u116 Z2709 116) 124),Z7509,(R u124 (R u116 Z2709 116) 124),(R u124 (R u116 Z2709 116) 124)⟩,Z3684⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4080 u15 15) u79 79),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1127 u94 94),(R Z5315 u102 102),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2080 u102 102),Z6414,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u57 Z2921 57),(R (R Z7845 u46 46) u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z329 u79 79),Z4364,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1346,Z5483,Z1346,Z1346⟩,⟨(R Z2318 u46 46),(R Z6730 u64 64),(R Z2318 u46 46),(R Z2318 u46 46)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u4 Z560 4),Z4714,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u87 Z1590 87),Z5723,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2489,(R Z7244 u46 46),Z2489,Z2489⟩,Z3415⟩,⟨⟨Z895,(R (R Z5008 u15 15) u79 79),Z895,Z895⟩,⟨(R u53 Z1874 53),(R Z6026 u64 64),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2739 117),Z7637,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3733⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4115 u15 15) u79 79),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u87 Z1179 87),(R Z5357 u102 102),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R (R u42 Z2157 42) u46 46),Z6498,(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u68 Z371 68),Z4420,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1384,Z5538,Z1384,Z1384⟩,⟨Z2377,Z6871,Z2377,Z2377⟩,(R Z3233 u64 64)⟩,⟨⟨Z618,(R (R Z4917 u15 15) u79 79),Z618,Z618⟩,⟨Z1680,Z5789,Z1680,Z1680⟩,⟨Z2505,(R Z7342 u64 64),Z2505,Z2505⟩,Z3471⟩,⟨⟨(R u87 Z961 87),(R (R Z5037 u15 15) u79 79),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R Z1948 u46 46),Z6126,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2756 53),(R (R Z7684 u46 46) u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3782⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4160,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u57 Z1244 57),Z5393,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2220,Z6602,Z2220,Z2220⟩,(R u57 Z3011 57)⟩,⟨⟨(R u65 Z422 65),Z4540,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u124 Z1430 124),Z5568,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R Z2426 u15 15),(R Z7015 u64 64),(R Z2426 u15 15),(R Z2426 u15 15)⟩,(R u124 Z3296 124)⟩,⟨⟨(R u78 Z685 78),(R (R Z4955 u15 15) u79 79),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5819,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2611,(R Z7443 u64 64),Z2611,Z2611⟩,Z3603⟩,⟨⟨(R u116 (R u68 Z1015 68) 116),Z5080,(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,⟨Z2010,Z6206,Z2010,Z2010⟩,⟨(R u53 Z2808 53),(R Z7772 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3898 u15 15) u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u30 Z1090 30),Z5157,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2055,(R Z6334 u46 46),Z2055,Z2055⟩,⟨(R u116 Z2891 116),(R Z7823 u46 46),(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R Z250 u14 14),Z4300,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1317,Z5429,Z1317,Z1317⟩,⟨(R u42 Z2243 42),(R Z6670 u64 64),(R u42 Z2243 42),(R u42 Z2243 42)⟩,(R u124 (R u116 Z3089 116) 124)⟩,⟨⟨Z535,Z4660,Z535,Z535⟩,⟨(R u30 Z1507 30),(R Z5687 u102 102),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2463,(R Z7144 u64 64),Z2463,Z2463⟩,Z3372⟩,⟨⟨(R u1 Z828 1),(R (R (R Z4993 u15 15) u79 79) u102 102),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u4 Z1836 4),Z5958,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2722 53),(R Z7542 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3691⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4092 u15 15) u79 79),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u87 Z1160 87),Z5323,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z6434 u46 46),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u4 Z340 4),(R Z4375 u102 102),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1364,Z5502,Z1364,Z1364⟩,⟨Z2322,Z6797,Z2322,Z2322⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u4 Z566 4),Z4731,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 (R u30 Z1607 30) 32),Z5727,(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨Z2493,(R Z7271 u64 64),Z2493,Z2493⟩,Z3422⟩,⟨⟨Z908,(R (R Z5022 u15 15) u79 79),Z908,Z908⟩,⟨(R u53 Z1891 53),Z6054,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2743 117),(R Z7656 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4120 u15 15) u79 79),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u32 Z1197 32),Z5364,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2194,Z6514,Z2194,Z2194⟩,(R u57 Z2953 57)⟩,⟨⟨(R u68 Z378 68),(R Z4492 u102 102),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1389,Z5552,Z1389,Z1389⟩,⟨(R (R Z2395 u102 102) u106 106),(R (R Z6880 u46 46) u64 64),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,Z3246⟩,⟨⟨(R u78 Z631 78),(R (R Z4938 u15 15) u79 79),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u65 Z1698 65),Z5795,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7382 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3489⟩,⟨⟨(R u4 Z976 4),(R (R Z5042 u15 15) u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1982,Z6146,Z1982,Z1982⟩,⟨(R u53 Z2760 53),Z7702,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4170,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1268 121),Z5399,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2224,Z6618,Z2224,Z2224⟩,(R u57 Z3015 57)⟩,⟨⟨(R u65 Z430 65),Z4596,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1447,Z5575,Z1447,Z1447⟩,⟨Z2432,Z7024,Z2432,Z2432⟩,Z3304⟩,⟨⟨(R u78 Z693 78),(R (R Z4960 u15 15) u79 79),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1782,Z5824,Z1782,Z1782⟩,⟨Z2639,(R Z7464 u46 46),Z2639,Z2639⟩,Z3641⟩,⟨⟨(R u53 Z1032 53),Z5101,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2021,Z6222,Z2021,Z2021⟩,⟨(R u53 Z2820 53),(R Z7783 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3875,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1058 117),(R Z5127 u102 102),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2027,Z6274,Z2027,Z2027⟩,⟨(R u117 Z2844 117),(R Z7791 u46 46),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z202 65),Z4188,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1277 121),Z5407,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2232,(R Z6638 u46 46),Z2232,Z2232⟩,(R u121 Z3036 121)⟩,⟨⟨(R Z461 u14 14),Z4620,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1485,(R Z5655 u102 102),Z1485,Z1485⟩,⟨Z2441,(R (R Z7033 u46 46) u64 64),Z2441,Z2441⟩,Z3323⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R (R (R Z4967 u15 15) u79 79) u102 102),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1808,Z5839,Z1808,Z1808⟩,⟨(R u124 (R u116 Z2694 116) 124),(R Z7479 u46 46),(R u124 (R u116 Z2694 116) 124),(R u124 (R u116 Z2694 116) 124)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4060 u15 15) u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1115,Z5171,Z1115,Z1115⟩,⟨Z2065,Z6370,Z2065,Z2065⟩,⟨(R u116 Z2902 116),(R Z7833 u46 46),(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨(R u78 Z268 78),Z4314,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R Z1336 u94 94),Z5457,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u124 Z2276 124),(R Z6686 u64 64),(R u124 Z2276 124),(R u124 Z2276 124)⟩,(R u124 (R u116 Z3096 116) 124)⟩,⟨⟨(R Z545 u79 79),Z4676,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u30 Z1518 30),(R Z5697 u102 102),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2481,(R Z7162 u64 64),Z2481,Z2481⟩,Z3380⟩,⟨⟨Z859,(R (R (R Z5000 u15 15) u79 79) u102 102),Z859,Z859⟩,⟨(R u68 Z1857 68),Z5998,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2731 53),Z7602,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3712⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4102 u15 15) u79 79),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u87 Z1166 87),Z5333,(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨(R u121 Z2123 121),Z6470,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u4 Z351 4),Z4400,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1373,(R Z5525 u102 102),Z1373,Z1373⟩,⟨Z2334,Z6826,Z2334,Z2334⟩,Z3205⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4909 u15 15) u79 79) u102 102),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1614 32),Z5736,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2498,Z7280,Z2498,Z2498⟩,Z3430⟩,⟨⟨Z917,(R (R Z5029 u15 15) u79 79),Z917,Z917⟩,⟨(R u117 Z1917 117),(R Z6086 u46 46),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2749 117),Z7670,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3761⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4136,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u87 Z1218 87),Z5382,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2207,Z6578,Z2207,Z2207⟩,(R u124 (R u121 Z2974 121) 124)⟩,⟨⟨(R u1 Z392 1),(R Z4508 u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1394,Z5558,Z1394,Z1394⟩,⟨Z2406,(R Z6958 u64 64),Z2406,Z2406⟩,Z3259⟩,⟨⟨Z644,(R (R Z4946 u15 15) u79 79),Z644,Z644⟩,⟨(R u42 Z1717 42),Z5802,(R u42 Z1717 42),(R u42 Z1717 42)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7428,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3501⟩,⟨⟨(R u68 Z1002 68),(R (R Z5049 u15 15) u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1995,Z6174,Z1995,Z1995⟩,⟨(R u117 Z2781 117),Z7720,(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3880,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z5134 u102 102),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z2032,Z6302,Z2032,Z2032⟩,⟨(R u117 (R u87 Z2848 87) 117),(R Z7804 u46 46),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4280,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1288,Z5417,Z1288,Z1288⟩,⟨Z2236,Z6653,Z2236,Z2236⟩,(R u121 Z3040 121)⟩,⟨⟨Z493,Z4632,Z493,Z493⟩,⟨(R Z1497 u94 94),(R Z5661 u102 102),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2450 u79 79),(R Z7081 u64 64),(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3341⟩,⟨⟨(R u32 Z778 32),(R (R Z4972 u15 15) u79 79),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1816,Z5849,Z1816,Z1816⟩,⟨(R u124 (R u116 Z2703 116) 124),(R (R Z7485 u46 46) u64 64),(R u124 (R u116 Z2703 116) 124),(R u124 (R u116 Z2703 116) 124)⟩,Z3677⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z4074 u15 15) u79 79) u102 102),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1124 u94 94),Z5183,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2077 u102 102),(R Z6386 u46 46),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z2909,(R (R Z7839 u46 46) u64 64),Z2909,Z2909⟩⟩,⟨⟨(R Z303 u15 15),Z4344,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R Z1340 u94 94),Z5477,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2290 u106 106),(R (R Z6700 u46 46) u64 64),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3105⟩,⟨⟨(R u4 Z554 4),Z4696,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1557 32),(R Z5707 u102 102),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2485,(R Z7198 u46 46),Z2485,Z2485⟩,Z3386⟩,⟨⟨Z885,(R (R Z5005 u15 15) u79 79),Z885,Z885⟩,⟨(R u116 (R u68 Z1863 68) 116),Z6010,(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,⟨(R u53 Z2736 53),(R Z7622 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4108 u15 15) u79 79),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u87 Z1176 87),(R Z5352 u102 102),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R Z2131 u106 106),(R Z6490 u64 64),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u68 Z365 68),Z4414,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1378,(R Z5531 u102 102),Z1378,Z1378⟩,⟨Z2345,(R Z6852 u46 46),Z2345,Z2345⟩,(R Z3209 u94 94)⟩,⟨⟨(R u68 Z590 68),(R (R Z4914 u15 15) u79 79),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1623 32),Z5746,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2502,(R Z7287 u46 46),Z2502,Z2502⟩,Z3446⟩,⟨⟨(R u87 Z954 87),(R (R Z5034 u15 15) u79 79),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨Z1937,Z6110,Z1937,Z1937⟩,⟨Z2753,(R Z7678 u46 46),Z2753,Z2753⟩,Z3776⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4154,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1235,Z5389,Z1235,Z1235⟩,⟨Z2216,(R Z6597 u64 64),Z2216,Z2216⟩,(R u121 Z2981 121)⟩,⟨⟨(R u65 Z415 65),Z4528,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1423,Z5564,Z1423,Z1423⟩,⟨Z2413,(R Z6988 u46 46),Z2413,Z2413⟩,(R u124 Z3291 124)⟩,⟨⟨(R u78 Z680 78),(R (R Z4951 u15 15) u79 79),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5809,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2585,Z7438,Z2585,Z2585⟩,Z3585⟩,⟨⟨(R u68 Z1010 68),(R (R Z5056 u15 15) u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2005,Z6190,Z2005,Z2005⟩,⟨(R u117 Z2788 117),(R Z7727 u46 46),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3884,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1079,Z5144,Z1079,Z1079⟩,⟨Z2045,Z6322,Z2045,Z2045⟩,⟨(R Z2883 u64 64),(R Z7819 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z225,Z4292,Z225,Z225⟩,⟨Z1302,Z5424,Z1302,Z1302⟩,⟨Z2240,Z6661,Z2240,Z2240⟩,(R u124 (R u116 Z3086 116) 124)⟩,⟨⟨Z522,Z4648,Z522,Z522⟩,⟨(R u32 (R u30 Z1502 30) 32),(R Z5681 u102 102),(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨Z2454,(R Z7117 u64 64),Z2454,Z2454⟩,Z3355⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z4977 u15 15) u79 79),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u4 Z1827 4),Z5862,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u124 (R u116 Z2710 116) 124),(R Z7511 u64 64),(R u124 (R u116 Z2710 116) 124),(R u124 (R u116 Z2710 116) 124)⟩,Z3686⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4086 u15 15) u79 79),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1128 u94 94),Z5316,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2081,Z6418,Z2081,Z2081⟩,⟨(R u57 Z2929 57),(R Z7847 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z334,Z4368,Z334,Z334⟩,⟨Z1349,Z5488,Z1349,Z1349⟩,⟨(R Z2319 u46 46),(R Z6747 u64 64),(R Z2319 u46 46),(R Z2319 u46 46)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u4 Z561 4),Z4719,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u87 Z1594 87),Z5724,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2490,(R Z7261 u46 46),Z2490,Z2490⟩,Z3417⟩,⟨⟨Z897,(R (R Z5010 u15 15) u79 79),Z897,Z897⟩,⟨(R u53 Z1879 53),(R Z6028 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2740 117),(R Z7639 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3735⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4116 u15 15) u79 79),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u87 Z1180 87),(R Z5359 u102 102),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R (R u42 Z2159 42) u46 46),Z6502,(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u68 Z372 68),(R Z4472 u102 102),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1386,Z5540,Z1386,Z1386⟩,⟨(R u78 Z2378 78),(R Z6873 u64 64),(R u78 Z2378 78),(R u78 Z2378 78)⟩,(R Z3234 u64 64)⟩,⟨⟨Z619,(R (R Z4919 u15 15) u79 79),Z619,Z619⟩,⟨(R u65 Z1689 65),Z5790,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2506,(R Z7366 u46 46),Z2506,Z2506⟩,Z3472⟩,⟨⟨Z967,(R (R Z5038 u15 15) u79 79),Z967,Z967⟩,⟨(R Z1949 u46 46),Z6134,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2757 53),(R Z7686 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3786⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4162,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u57 Z1245 57),Z5396,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2221,Z6606,Z2221,Z2221⟩,(R u57 Z3012 57)⟩,⟨⟨(R u65 Z424 65),Z4548,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u124 Z1435 124),Z5570,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2428,(R Z7018 u46 46),Z2428,Z2428⟩,Z3298⟩,⟨⟨(R u78 Z687 78),(R (R Z4957 u15 15) u79 79),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R (R Z1764 u102 102) u106 106),Z5821,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2613,Z7455,Z2613,Z2613⟩,Z3613⟩,⟨⟨(R u116 (R u68 Z1016 68) 116),Z5084,(R u116 (R u68 Z1016 68) 116),(R u116 (R u68 Z1016 68) 116)⟩,⟨Z2012,Z6210,Z2012,Z2012⟩,⟨(R u53 Z2809 53),(R Z7775 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3910,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u30 Z1093 30),Z5158,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2056,(R Z6346 u64 64),Z2056,Z2056⟩,⟨Z2895,Z7824,Z2895,Z2895⟩⟩,⟨⟨(R Z253 u14 14),Z4306,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1322,(R Z5446 u102 102),Z1322,Z1322⟩,⟨(R Z2267 u60 60),(R Z6672 u64 64),(R Z2267 u60 60),(R Z2267 u60 60)⟩,(R u124 Z3091 124)⟩,⟨⟨(R Z540 u79 79),Z4668,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u30 Z1509 30),(R Z5689 u102 102),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2472,(R Z7151 u64 64),Z2472,Z2472⟩,Z3373⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4994 u15 15) u79 79) u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1848 68),Z5962,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2724 53),(R Z7545 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3692⟩⟩,⟨⟨⟨Z88,(R (R Z4094 u15 15) u79 79),Z88,Z88⟩,⟨(R u87 Z1161 87),Z5326,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z6446 u64 64),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u4 Z341 4),Z4380,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1368,Z5505,Z1368,Z1368⟩,⟨Z2323,Z6803,Z2323,Z2323⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u68 Z574 68),Z4732,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 (R u30 Z1608 30) 32),Z5728,(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨Z2494,(R Z7274 u46 46),Z2494,Z2494⟩,Z3424⟩,⟨⟨Z911,(R (R Z5023 u15 15) u79 79),Z911,Z911⟩,⟨(R u117 Z1909 117),Z6070,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2744 117),(R Z7659 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3750⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4126,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u87 Z1209 87),Z5365,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2195,(R Z6518 u46 46),Z2195,Z2195⟩,(R u57 (R u42 Z2954 42) 57)⟩,⟨⟨(R u68 Z379 68),(R Z4494 u102 102),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1390,Z5553,Z1390,Z1390⟩,⟨Z2401,(R Z6900 u64 64),Z2401,Z2401⟩,Z3247⟩,⟨⟨(R u78 Z632 78),(R (R (R Z4940 u15 15) u79 79) u102 102),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u65 Z1700 65),Z5796,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7387 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3491⟩,⟨⟨(R u4 Z978 4),(R (R Z5043 u15 15) u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1984,Z6150,Z1984,Z1984⟩,⟨(R u53 Z2761 53),(R Z7704 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4174,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 Z1270 121),Z5401,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2225,(R Z6626 u64 64),Z2225,Z2225⟩,(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨(R u65 Z431 65),Z4600,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u30 Z1450 30),Z5576,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2433,(R Z7026 u64 64),Z2433,Z2433⟩,(R u124 Z3307 124)⟩,⟨⟨(R u78 Z696 78),(R (R Z4961 u15 15) u79 79),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1787,Z5827,Z1787,Z1787⟩,⟨(R u116 Z2649 116),(R Z7473 u64 64),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3642⟩,⟨⟨(R u53 Z1041 53),Z5106,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2023,(R Z6232 u64 64),Z2023,Z2023⟩,⟨(R u117 Z2834 117),(R Z7786 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26729 ok26729)
