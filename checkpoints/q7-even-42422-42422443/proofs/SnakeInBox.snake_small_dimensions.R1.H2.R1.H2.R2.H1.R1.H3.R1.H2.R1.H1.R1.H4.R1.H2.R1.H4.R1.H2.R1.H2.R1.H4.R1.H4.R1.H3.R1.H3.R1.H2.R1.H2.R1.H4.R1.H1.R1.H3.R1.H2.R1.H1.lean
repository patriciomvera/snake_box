import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s37245 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3277079) (lf 8560117997202043240474) (lf 155653)) (node (lf 10805829785) (lf 963872583899070522) (lf 10805829785) (lf 10805829785)) (node (lf 1144019321196232862) (lf 918829989012013102) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1876069) (lf 1022439174492110918) (lf 1876069) (lf 1876069))) (node (node (lf 1646745) (lf 3408215) (lf 999887084515459104) (lf 1646745)) (node (lf 1400875) (lf 125353251962980) (lf 1400875) (lf 1400875)) (node (lf 14564335817) (lf 963872582355566650) (lf 14564335817) (lf 14564335817)) (node (lf 2056429) (lf 8560226075896518934540) (lf 2056429) (lf 2056429))) (node (node (lf 1204243) (lf 3359103) (lf 1153035865627951152) (lf 1204243)) (node (lf 7583703081) (lf 8043591150937750011934) (lf 7583703081) (lf 7583703081)) (node (lf 12396716465226405969936) (lf 1144034160576233562) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2023651) (lf 720658405899026452) (lf 2023651) (lf 2023651))) (node (node (lf 102815008776339) (lf 7516553223) (lf 140750642446404) (lf 102815008776339)) (node (lf 8120639541) (lf 98963563118636) (lf 8120639541) (lf 8120639541)) (node (lf 1794139) (lf 1022421579084578838) (lf 1794139) (lf 1794139)) (node (lf 1153060609606910140) (lf 7305631311597431685142) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 1204359) (lf 3375405) (lf 1153011675298037792) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 1144016568860000314) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4765294659) (lf 7527109350565335220276) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 7674485122781442850828) (lf 1892455) (lf 1892455))) (node (node (lf 11476885643) (lf 3490145) (lf 8560226089090658467876) (lf 11476885643)) (node (lf 33538393350157) (lf 126452897874022) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535388921869) (lf 9371981919621785370682) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584194637) (lf 7969669057857863204878) (lf 7584194637) (lf 7584194637))) (node (node (lf 1243022086067363844) (lf 810734803271188510) (lf 855785090444673080) (lf 1243022086067363844)) (node (lf 12148170899) (lf 7896125284738862252062) (lf 12148170899) (lf 12148170899)) (node (lf 14698569923) (lf 139646433427568) (lf 14698569923) (lf 14698569923)) (node (lf 7852564533) (lf 1044925280483049492) (lf 7852564533) (lf 7852564533))) (node (node (lf 18144022421519) (lf 981880385204600878) (lf 999913472794525776) (lf 18144022421519)) (node (lf 105016045559979) (lf 1035940071326973996) (lf 105016045559979) (lf 105016045559979)) (node (lf 9224371956382669815962) (lf 140754333941786) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304358756543) (lf 7674638250666331865110) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1351813) (lf 3309881) (lf 7969822190140798730272) (lf 1351813)) (node (lf 88859811084653856798556166) (lf 112159246712908) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15369609413) (lf 963869283820683316) (lf 15369609413) (lf 15369609413)) (node (lf 62129454243941) (lf 8559964867118130970636) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 9961376916589078724614) (lf 3391851) (lf 1153035864956862502) (lf 9961376916589078724614)) (node (lf 91277957880799342247591950) (lf 138547391594616) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 130306155323533) (lf 1035940071998275660) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735143) (lf 8560009904213916385294) (lf 8523735143) (lf 8523735143))) (node (node (lf 2214797335) (lf 86870344990750) (lf 8560289150480558047288) (lf 2214797335)) (node (lf 93091568025196665124454420) (lf 981871588239163422) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103367511432038939215151126) (lf 1044959917515800588) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2089207) (lf 936852081955274772) (lf 2089207) (lf 2089207))) (node (node (lf 88521357615255) (lf 1144009971790233646) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723570860077) (lf 1035953265466703916) (lf 68723570860077) (lf 68723570860077)) (node (lf 14967070935) (lf 1022418281489170468) (lf 14967070935) (lf 14967070935)) (node (lf 3416479) (lf 1153025968278323222) (lf 3416479) (lf 3416479)))) (node (node (node (lf 598041) (lf 3195205) (lf 8560172043696106668064) (lf 598041)) (node (lf 3288670245) (lf 1026940570734198874) (lf 3288670245) (lf 3288670245)) (node (lf 4899528773) (lf 1135006070466281524) (lf 4899528773) (lf 4899528773)) (node (lf 1049465172316979368) (lf 7674638245168773726220) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 2214731789) (lf 3375481) (lf 1153024870511509552) (lf 2214731789)) (node (lf 131403384938639) (lf 86869472018462) (lf 131403384938639) (lf 131403384938639)) (node (lf 13624729743) (lf 117655798153302) (lf 13624729743) (lf 13624729743)) (node (lf 974965) (lf 855762000700489742) (lf 974965) (lf 974965))) (node (node (lf 50029859659795) (lf 102263641554988) (lf 140750105575484) (lf 50029859659795)) (node (lf 16577405079) (lf 1144001175227400222) (lf 16577405079) (lf 16577405079)) (node (lf 8191327264458147414166) (lf 124805307432980) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056411) (lf 127550328897556) (lf 2056411) (lf 2056411))) (node (node (lf 122606218043535) (lf 98964972896308) (lf 122606218043535) (lf 122606218043535)) (node (lf 8523341855) (lf 7527082325669036064814) (lf 8523341855) (lf 8523341855)) (node (lf 6376005665) (lf 1044959919931719728) (lf 6376005665) (lf 6376005665)) (node (lf 3326221) (lf 1153043560464629782) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 286727) (lf 3277083) (lf 855768597770256410) (lf 286727)) (node (lf 2617548835) (lf 1026922978682372154) (lf 2617548835) (lf 2617548835)) (node (lf 4228325425) (lf 9371909855430677545006) (lf 4228325425) (lf 4228325425)) (node (lf 107598382910851810972958756) (lf 1130531063778312272) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 1006739467) (lf 3277145) (lf 1153049058693939232) (lf 1006739467)) (node (lf 3020251147) (lf 125352379449351) (lf 3020251147) (lf 3020251147)) (node (lf 6107537483) (lf 8486484160886587736122) (lf 6107537483) (lf 6107537483)) (node (lf 2056431) (lf 1153043559793541132) (lf 2056431) (lf 2056431))) (node (node (lf 1812127763) (lf 3473791) (lf 1153040263674527792) (lf 1812127763)) (node (lf 11879694504) (lf 810734802398773278) (lf 11879694504) (lf 11879694504)) (node (lf 6107619411) (lf 9371981942711529554020) (lf 6107619411) (lf 6107619411)) (node (lf 2056403) (lf 140747554865172) (lf 2056403) (lf 2056403))) (node (node (lf 12684894363) (lf 138547391594540) (lf 936857580318883910) (lf 12684894363)) (node (lf 12416622761) (lf 918836583665713196) (lf 12416622761) (lf 12416622761)) (node (lf 104576584825608357357961290) (lf 1022439171270885398) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 69826975096895) (lf 8191075027137100775446) (lf 69826975096895) (lf 69826975096895)))) (node (node (node (lf 1335435) (lf 3522861) (lf 1153012774809681952) (lf 1335435)) (node (lf 125905424130211) (lf 963882479503720524) (lf 125905424130211) (lf 125905424130211)) (node (lf 8338874188302428700867) (lf 8486340042399976734772) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563297027211302) (lf 738667307118788620) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 9887652990688889487364) (lf 3391845) (lf 140748494962724) (lf 9887652990688889487364)) (node (lf 90673421184014633310388236) (lf 1144040758115811430) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 51132727140421) (lf 1144016568390189114) (lf 51132727140421) (lf 51132727140421)) (node (lf 7315693613) (lf 5903651735997144842254) (lf 7315693613) (lf 7315693613))) (node (node (lf 10256524826167014998022) (lf 918821194462494750) (lf 8560172056890246201400) (lf 10256524826167014998022)) (node (lf 12550824099) (lf 918821192918990878) (lf 12550824099) (lf 12550824099)) (node (lf 134154915823812) (lf 1022399588180606988) (lf 134154915823812) (lf 134154915823812)) (node (lf 2007269) (lf 140748628738068) (lf 2007269) (lf 2007269))) (node (node (lf 52229017165839) (lf 1026916379263352839) (lf 1153043564356943952) (lf 52229017165839)) (node (lf 105015911211163) (lf 1144026463994478636) (lf 105015911211163) (lf 105015911211163)) (node (lf 8389369933) (lf 1022418281220735008) (lf 8389369933) (lf 8389369933)) (node (lf 9445881521099733975230) (lf 7674674279463350894614) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 188423) (lf 3440955) (lf 1153022670414479392) (lf 188423)) (node (lf 11745435815) (lf 1144026464598868044) (lf 11745435815) (lf 11745435815)) (node (lf 56630687883331) (lf 8486484157588052852788) (lf 56630687883331) (lf 56630687883331)) (node (lf 62129454243881) (lf 6789122472035066576908) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10671497359) (lf 3375473) (lf 1153043561538371622) (lf 10671497359)) (node (lf 105015240155307) (lf 139647037456504) (lf 105015240155307) (lf 105015240155307)) (node (lf 8707800064226900869260) (lf 1144026463994773580) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958119) (lf 1153011674090078222) (lf 1958119) (lf 1958119))) (node (node (lf 3825410069) (lf 1134993976442454046) (lf 855787289467928636) (lf 3825410069)) (node (lf 846777897163571364) (lf 1026907583976079390) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 119311441748119) (lf 1022405085873045518) (lf 119311441748119) (lf 119311441748119)) (node (lf 66527500640313) (lf 1044939574134423572) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 88521357582479) (lf 918833288956182580) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723570810925) (lf 1144039658134208556) (lf 68723570810925) (lf 68723570810925)) (node (lf 14967070879) (lf 1022439172210409508) (lf 14967070879) (lf 14967070879)) (node (lf 3383707) (lf 1153030366324899862) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1187975) (lf 3162439) (lf 891800693324169248) (lf 1187975)) (node (lf 7046832169) (lf 1035947770123173978) (lf 7046832169) (lf 7046832169)) (node (lf 5436416069) (lf 9372080995515052818484) (lf 5436416069) (lf 5436416069)) (node (lf 909421) (lf 1153018271025725452) (lf 909421) (lf 909421))) (node (node (lf 5436088337) (lf 3473785) (lf 8560145030894435418160) (lf 5436088337)) (node (lf 8781505959783715651726) (lf 7527055295275178770462) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16040845455) (lf 9372081014206750490710) (lf 16040845455) (lf 16040845455)) (node (lf 974947) (lf 936826793993306126) (lf 974947) (lf 974947))) (node (node (lf 50031738707979) (lf 119852807585797) (lf 1153030369009254462) (lf 50031738707979)) (node (lf 16577454247) (lf 918829986595848236) (lf 16577454247) (lf 16577454247)) (node (lf 9076798001593970114710) (lf 124806918242324) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329235005) (lf 140753058463764) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 8191075032088930599054) (lf 98964972961844) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 69823216607263) (lf 810743598491795502) (lf 69823216607263) (lf 69823216607263)) (node (lf 5973352481) (lf 124806918537272) (lf 5973352481) (lf 5973352481)) (node (lf 3260687) (lf 720660608948895770) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 548875) (lf 3227941) (lf 1153040262198132762) (lf 548875)) (node (lf 11476983971) (lf 102262098051077) (lf 11476983971) (lf 11476983971)) (node (lf 4094107681) (lf 9298185929530488422446) (lf 4094107681) (lf 4094107681)) (node (lf 134705812644037) (lf 124809468690524) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 2885902347) (lf 3473755) (lf 1153018272636338212) (lf 2885902347)) (node (lf 12550791339) (lf 1135032459483644004) (lf 12550791339) (lf 12550791339)) (node (lf 14698520779) (lf 8486529196882861523002) (lf 14698520779) (lf 14698520779)) (node (lf 1859755) (lf 1044913185855012878) (lf 1859755) (lf 1859755))) (node (node (lf 14161207443) (lf 126452897726469) (lf 1153043562209460272) (lf 14161207443)) (node (lf 1466419) (lf 7896044219945569435678) (lf 1466419) (lf 1466419)) (node (lf 6107586579) (lf 1144039658134372452) (lf 6107586579) (lf 6107586579)) (node (lf 1728691) (lf 792721498568917012) (lf 1728691) (lf 1728691))) (node (node (lf 12617777306) (lf 139647037456428) (lf 1044943972181180486) (lf 12617777306)) (node (lf 34638710399003) (lf 1035930175722176556) (lf 34638710399003) (lf 34638710399003)) (node (lf 104576584825607806998102042) (lf 1022405086678351898) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14093884496544902398014) (lf 8560027923010472411158) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1597603) (lf 3211569) (lf 7231916398394055458848) (lf 1597603)) (node (lf 1026913085091496068) (lf 1026932874287022156) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 11953940559313576148996) (lf 9371783757939645825076) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 128108608413863) (lf 76971988123660) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 9731940491) (lf 3539301) (lf 1153018272770555942) (lf 9731940491)) (node (lf 1433647) (lf 9060679792) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947140) (lf 963882477960216652) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16980484325) (lf 1153006176531857422) (lf 16980484325) (lf 16980484325))) (node (node (lf 10671562903) (lf 963857190736281630) (lf 8560226100085774745656) (lf 10671562903)) (node (lf 33538930286629) (lf 8486466131094915432478) (lf 33538930286629) (lf 33538930286629)) (node (lf 16376283332) (lf 1022408384273760268) (lf 16376283332) (lf 16376283332)) (node (lf 8523817079) (lf 936845484885409812) (lf 8523817079) (lf 8523817079))) (node (node (lf 52228882915351) (lf 95666438012974) (lf 140751984623704) (lf 52228882915351)) (node (lf 9224218816401005428890) (lf 117655261069356) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6376087583) (lf 1022431475360464928) (lf 6376087583) (lf 6376087583)) (node (lf 17249059068) (lf 1153022669743390742) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 1237127) (lf 3244351) (lf 846764697050382368) (lf 1237127)) (node (lf 15503515811) (lf 1035945571099918422) (lf 15503515811) (lf 15503515811)) (node (lf 14430052551) (lf 8486529193584326639668) (lf 14430052551) (lf 14430052551)) (node (lf 66527500738633) (lf 8560009903114404757516) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11745222795) (lf 3482023) (lf 828759094633889840) (lf 11745222795)) (node (lf 131403519221927) (lf 810734797835304990) (lf 131403519221927) (lf 131403519221927)) (node (lf 14966989003) (lf 981902374027870294) (lf 14966989003) (lf 14966989003)) (node (lf 1958063) (lf 7969786151448175050766) (lf 1958063) (lf 1958063))) (node (node (lf 5973155865) (lf 95666437472300) (lf 1153030368875036732) (lf 5973155865)) (node (lf 1098981675520925860) (lf 1035914783230836766) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 135804250415303) (lf 1022431474152505358) (lf 135804250415303) (lf 135804250415303)) (node (lf 13872496543862660726840) (lf 972886377069330452) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 122606352326799) (lf 981883683739484212) (lf 122606352326799) (lf 122606352326799)) (node (lf 16980091061) (lf 1144040757645852716) (lf 16980091061) (lf 16980091061)) (node (lf 140202699579551) (lf 1022425978204897318) (lf 140202699579551) (lf 140202699579551)) (node (lf 3260681) (lf 1153035863883120662) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1187973) (lf 3375437) (lf 936836689597956128) (lf 1187973)) (node (lf 12416524455) (lf 119855828107354) (lf 12416524455) (lf 12416524455)) (node (lf 7047159881) (lf 8486421110491804434490) (lf 7047159881) (lf 7047159881)) (node (lf 1007727) (lf 7674692288364302270476) (lf 1007727) (lf 1007727))) (node (node (lf 11879456911) (lf 3219847) (lf 8560172052492199690288) (lf 11879456911)) (node (lf 3288719405) (lf 8486285987109820284958) (lf 3288719405) (lf 3288719405)) (node (lf 1071978771065159822) (lf 9298185953719744233562) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 811059) (lf 8560262105793049591822) (lf 811059) (lf 811059))) (node (node (lf 10671579275) (lf 125353251864620) (lf 972881979291402302) (lf 10671579275)) (node (lf 1107989974287270054) (lf 95665565057068) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 5973401625) (lf 15234465812) (lf 5973401625) (lf 5973401625)) (node (lf 14020088513050138345532) (lf 8191048005539336503318) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 8191210140077751713934) (lf 1135006071204577332) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325179) (lf 8043618181331607306286) (lf 17114325179) (lf 17114325179)) (node (lf 1585318751787155488) (lf 1022431477239513148) (lf 1585318751787155488) (lf 1585318751787155488)) (node (lf 3195157) (lf 1153011674895384602) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1138821) (lf 3227943) (lf 7674584212968361459744) (lf 1138821)) (node (lf 1351717) (lf 102263507845178) (lf 1351717) (lf 1351717)) (node (lf 1441185969646010400) (lf 95665565597742) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 9003074085041039229124) (lf 140753059471464) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 13624254603) (lf 3375457) (lf 846766896073637924) (lf 13624254603)) (node (lf 837765199679471754) (lf 126451354222599) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1663115) (lf 9371972912422530613306) (lf 1663115) (lf 1663115)) (node (lf 9224444023323630321834) (lf 6493929531958414721038) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10182836929063844724740) (lf 86864371630087) (lf 7969840217733447778360) (lf 10182836929063844724740)) (node (lf 3959840787) (lf 837756399626174494) (lf 3959840787) (lf 3959840787)) (node (lf 1728659) (lf 1135033558257041510) (lf 1728659) (lf 1728659)) (node (lf 8121131109) (lf 87967104499732) (lf 8121131109) (lf 8121131109))) (node (node (lf 18144022454295) (lf 837765197262700590) (lf 972891874896052304) (lf 18144022454295)) (node (lf 94905178124558541550600218) (lf 1144016568389681196) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1126021967331868874) (lf 124804905271322) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 141304358953183) (lf 6789194535126662774806) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 172037) (lf 3391797) (lf 8191147090228696973344) (lf 172037)) (node (lf 1368103) (lf 112159112429644) (lf 1368103) (lf 1368103)) (node (lf 15369543875) (lf 918833287546896436) (lf 15369543875) (lf 15369543875)) (node (lf 8781695141208057757862) (lf 6493929530858903093260) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1171471) (lf 3178857) (lf 1153024869840420902) (lf 1171471)) (node (lf 25841409253391) (lf 138547525812336) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912724082829) (lf 981896876469731404) (lf 114912724082829) (lf 114912724082829)) (node (lf 1957999) (lf 7010483402019495477262) (lf 1957999) (lf 1957999))) (node (node (lf 14429708439) (lf 1035914784640122910) (lf 1153040264211398712) (lf 14429708439)) (node (lf 33538661720085) (lf 9371909846634584522782) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232775720983) (lf 1022421578413490188) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523800663) (lf 140749299908628) (lf 8523800663) (lf 8523800663))) (node (node (lf 52228882882575) (lf 95665565057031) (lf 1044957166320730204) (lf 52228882882575)) (node (lf 4094124077) (lf 1035947767908483116) (lf 4094124077) (lf 4094124077)) (node (lf 69825364451415) (lf 1044959918857977888) (lf 69825364451415) (lf 69825364451415)) (node (lf 2105596) (lf 7674701301061115166742) (lf 2105596) (lf 2105596)))) (node (node (node (lf 335879) (lf 3440961) (lf 7969849211738563002400) (lf 335879)) (node (lf 2751782949) (lf 117656670634070) (lf 2751782949) (lf 2751782949)) (node (lf 127008023044291) (lf 1035926877858742324) (lf 127008023044291) (lf 127008023044291)) (node (lf 108807456308923179341512744) (lf 6494001588452941152268) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1140973581) (lf 3424627) (lf 7010609521500759752752) (lf 1140973581)) (node (lf 105015105904807) (lf 981871586225520670) (lf 105015105904807) (lf 105015105904807)) (node (lf 14027382927) (lf 1035945569556414550) (lf 14027382927) (lf 14027382927)) (node (lf 13577312605488510992432) (lf 1153022669206519822) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12416458905) (lf 98965106622508) (lf 1153035866433257532) (lf 12416458905)) (node (lf 12819308695) (lf 86869472575518) (lf 12819308695) (lf 12819308695)) (node (lf 118211661586583) (lf 140752723230734) (lf 118211661586583) (lf 118211661586583)) (node (lf 1007707) (lf 1044949469739221012) (lf 1007707) (lf 1007707))) (node (node (lf 105014032031887) (lf 1026919677798285319) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228341791) (lf 138546787581996) (lf 4228341791) (lf 4228341791)) (node (lf 6376104017) (lf 140754334040102) (lf 6376104017) (lf 6376104017)) (node (lf 3195149) (lf 999881586957320214) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1253521) (lf 3539277) (lf 972865486616985632) (lf 1253521)) (node (lf 15637749925) (lf 1035953265466703877) (lf 15637749925) (lf 15637749925)) (node (lf 15638012103) (lf 9371864826031473524794) (lf 15638012103) (lf 15638012103)) (node (lf 614443) (lf 1153025967607234572) (lf 614443) (lf 614443))) (node (node (lf 14026940557) (lf 3441021) (lf 7969930285327948841008) (lf 14026940557)) (node (lf 7583703087) (lf 9371729702649489375262) (lf 7583703087) (lf 7583703087)) (node (lf 5436448841) (lf 9371981937213971415130) (lf 5436448841) (lf 5436448841)) (node (lf 2007267) (lf 140747018567694) (lf 2007267) (lf 2007267))) (node (node (lf 14698111123) (lf 126452763508780) (lf 1153043563148984382) (lf 14698111123)) (node (lf 1107989973884518550) (lf 918833285130780716) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 12691900403601495359512) (lf 17181925396) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 141304224653501) (lf 6125039690877872898070) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 2214846481) (lf 918836587491065914) (lf 2214846481) (lf 2214846481)) (node (lf 12819226783) (lf 837765196256067630) (lf 12819226783) (lf 12819226783)) (node (lf 1876195) (lf 124807321190462) (lf 1876195) (lf 1876195)) (node (lf 3326229) (lf 7010555466210603302938) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 548869) (lf 3293463) (lf 1153022670011826202) (lf 548869)) (node (lf 10805829777) (lf 981886982274367546) (lf 10805829777) (lf 10805829777)) (node (lf 4228358201) (lf 918829989548884014) (lf 4228358201) (lf 4228358201)) (node (lf 57731139018789) (lf 124808529150032) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1646761) (lf 3424599) (lf 1044923081460252704) (lf 1646761)) (node (lf 3154485291) (lf 125351842578439) (lf 3154485291) (lf 3154485291)) (node (lf 15638077641) (lf 963872582892437562) (lf 15638077641) (lf 15638077641)) (node (lf 1941707) (lf 1153035863212032012) (lf 1941707) (lf 1941707))) (node (node (lf 1543675923) (lf 3383707) (lf 972874282710007856) (lf 1543675923)) (node (lf 7583703057) (lf 8412526032412612132894) (lf 7583703057) (lf 7583703057)) (node (lf 14027432081) (lf 9372081016405773746266) (lf 14027432081) (lf 14027432081)) (node (lf 2023635) (lf 828744798566531092) (lf 2023635) (lf 2023635))) (node (node (lf 120409073901723) (lf 9060614188) (lf 1153043563551637572) (lf 120409073901723)) (node (lf 8120639529) (lf 98964099989548) (lf 8120639529) (lf 8120639529)) (node (lf 52233044189259) (lf 1022425977131155478) (lf 52233044189259) (lf 52233044189259)) (node (lf 1139548161054703804) (lf 7674566193072293806102) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1335431) (lf 3391789) (lf 6494001599448057430048) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 1144016568994218042) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13356277955) (lf 7896044232040197341236) (lf 13356277955) (lf 13356277955)) (node (lf 57731273252903) (lf 8559928838321111941132) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 13624369291) (lf 3514795) (lf 1153035864822644772) (lf 13624369291)) (node (lf 33538124849165) (lf 1135033558256893957) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132458688581) (lf 102262635364410) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584194605) (lf 675618015605342222) (lf 7584194605) (lf 7584194605))) (node (node (lf 1237015) (lf 810734803405406238) (lf 8560145035292481929272) (lf 1237015)) (node (lf 1532083) (lf 8043699237328807100446) (lf 1532083) (lf 1532083)) (node (lf 14698569875) (lf 1144052852273938544) (lf 14698569875) (lf 14698569875)) (node (lf 16980549861) (lf 140748494503956) (lf 16980549861) (lf 16980549861))) (node (node (lf 34636831121431) (lf 981880385338818606) (lf 1044949469739319376) (lf 34636831121431)) (node (lf 105016045559963) (lf 112157702848556) (lf 105016045559963) (lf 105016045559963)) (node (lf 6241869901) (lf 1022407286104293408) (lf 6241869901) (lf 6241869901)) (node (lf 140204310257855) (lf 7969786155846221561878) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1613957) (lf 3326265) (lf 828750298540867616) (lf 1613957)) (node (lf 10847144904496058220550) (lf 1135019265209892940) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8412634141899923931268) (lf 963869284357554228) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500755045) (lf 1153003977374351372) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 9961448974183116652550) (lf 3457387) (lf 1153040263003439142) (lf 9961448974183116652550)) (node (lf 91277957943850287122169870) (lf 138547525812344) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130305886822541) (lf 1035940072535146572) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449927727) (lf 1153009475066789902) (lf 7449927727) (lf 7449927727))) (node (node (lf 3825410071) (lf 86868935032839) (lf 1153043562746331192) (lf 3825410071)) (node (lf 93091568025198314593222676) (lf 9298140884738121613342) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 103367511405016791359471638) (lf 140754333827084) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577781975) (lf 1044938474622779412) (lf 16577781975) (lf 16577781975))) (node (node (lf 88521357615247) (lf 1144009971924451374) (lf 88521357615247) (lf 88521357615247)) (node (lf 4094074925) (lf 125351842578476) (lf 4094074925) (lf 4094074925)) (node (lf 140202699612375) (lf 1022420480512458788) (lf 140202699612375) (lf 140202699612375)) (node (lf 3482023) (lf 7674728322658879438870) (lf 3482023) (lf 3482023)))) (node (node (node (lf 598057) (lf 3227973) (lf 1153029267484344352) (lf 598057)) (node (lf 3825541157) (lf 1026940570868416602) (lf 3825541157) (lf 3825541157)) (node (lf 5436416071) (lf 1144013269855240244) (lf 5436416071) (lf 5436416071)) (node (lf 1049465172316979368) (lf 7969786150348663422988) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 3288473613) (lf 3408249) (lf 7305766433879904206896) (lf 3288473613)) (node (lf 7010555477762724118670) (lf 1134993975837818910) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14966939791) (lf 1135024762163953750) (lf 14966939791) (lf 14966939791)) (node (lf 958563) (lf 1153025967741452302) (lf 958563) (lf 958563))) (node (node (lf 50029859659787) (lf 112155286667271) (lf 1153043563014766652) (lf 50029859659787)) (node (lf 12819259543) (lf 9372080983420424912926) (lf 12819259543) (lf 12819259543)) (node (lf 9076798002144061571222) (lf 124805575901204) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056379) (lf 17180622868) (lf 2056379) (lf 2056379))) (node (node (lf 122608365592727) (lf 98963563118599) (lf 122608365592727) (lf 122608365592727)) (node (lf 34638576082975) (lf 8043591159733843034158) (lf 34638576082975) (lf 34638576082975)) (node (lf 6241853521) (lf 140754334122032) (lf 6241853521) (lf 6241853521)) (node (lf 3162383) (lf 1153049058022850582) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 548871) (lf 3490079) (lf 8560145018799807512602) (lf 548871)) (node (lf 11208532131) (lf 1035930177802911802) (lf 11208532131) (lf 11208532131)) (node (lf 4228325409) (lf 8412697177994545545262) (lf 4228325409) (lf 4228325409)) (node (lf 107598678076771388835266596) (lf 140751447810128) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1812045835) (lf 3359067) (lf 8560036937906308562980) (lf 1812045835)) (node (lf 3959808043) (lf 125353386246244) (lf 3959808043) (lf 3959808043)) (node (lf 6107521091) (lf 981886980865081402) (lf 6107521091) (lf 6107521091)) (node (lf 1958091) (lf 1153049057351761932) (lf 1958091) (lf 1958091))) (node (node (lf 3422740499) (lf 3506559) (lf 999895880608481328) (lf 3422740499)) (node (lf 11879694480) (lf 9297969747952281223198) (lf 11879694480) (lf 11879694480)) (node (lf 5839151171) (lf 125352379547748) (lf 5839151171) (lf 5839151171)) (node (lf 2056371) (lf 1044919782924828692) (lf 2056371) (lf 2056371))) (node (node (lf 12684845197) (lf 138547525812268) (lf 1153035867104346182) (lf 12684845197)) (node (lf 12416622745) (lf 963872580610506796) (lf 12416622745) (lf 12416622745)) (node (lf 104576584825608357357961242) (lf 1130525562327777302) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 69826438225983) (lf 8560009908611962896406) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1597579) (lf 3359023) (lf 6789194540624220913696) (lf 1597579)) (node (lf 125906229436579) (lf 981896877879017548) (lf 125906229436579) (lf 125906229436579)) (node (lf 1613893) (lf 837768494254080052) (lf 1613893) (lf 1613893)) (node (lf 131407277777095) (lf 792710503452540940) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 9887797105876965343236) (lf 3424613) (lf 1153049058962374692) (lf 9887797105876965343236)) (node (lf 90673421238059478307651596) (lf 1144040758250029158) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535388872717) (lf 8043744298613848326220) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389501005) (lf 6493947546356924235790) (lf 8389501005) (lf 8389501005))) (node (node (lf 84023517438318590189256710) (lf 963857187447488517) (lf 1153029269094957112) (lf 84023517438318590189256710)) (node (lf 12550824083) (lf 918821193455861790) (lf 12550824083) (lf 12550824083)) (node (lf 14497235140) (lf 1022401787203895308) (lf 14497235140) (lf 14497235140)) (node (lf 16443547829) (lf 828759092217905172) (lf 16443547829) (lf 16443547829))) (node (node (lf 52231030448159) (lf 1026916381612605486) (lf 1153049061915164752) (lf 52231030448159)) (node (lf 9224227824150620029098) (lf 981902372551442476) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1826911) (lf 1022420480244023328) (lf 1826911) (lf 1826911)) (node (lf 9445881521099197104318) (lf 828744800982728726) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 319495) (lf 3473723) (lf 7010609512704666730528) (lf 319495)) (node (lf 15503532199) (lf 981902375437156438) (lf 15503532199) (lf 15503532199)) (node (lf 12027664485213765386246) (lf 981883682330198068) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 66528037642341) (lf 7674566187574735667212) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11745239183) (lf 3408241) (lf 1153049059096592422) (lf 11745239183)) (node (lf 97318524510351) (lf 1144052852743716988) (lf 97318524510351) (lf 97318524510351)) (node (lf 1062963875027697804) (lf 1135019264605880396) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16040911023) (lf 1153012773601722382) (lf 16040911023) (lf 16040911023))) (node (node (lf 5972893717) (lf 1134993976576671774) (lf 1153025970828460092) (lf 5972893717)) (node (lf 1098981675520925874) (lf 1026907584512950302) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 122610110881991) (lf 1022408384407977998) (lf 122610110881991) (lf 122610110881991)) (node (lf 13872496543863466164312) (lf 140750239547412) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 105014166282391) (lf 918833285130780679) (lf 105014166282391) (lf 105014166282391)) (node (lf 12685107381) (lf 126451354222636) (lf 12685107381) (lf 12685107381)) (node (lf 140202699612319) (lf 1044959919126413348) (lf 140202699612319) (lf 140202699612319)) (node (lf 3178761) (lf 936831192039817238) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1253511) (lf 3211591) (lf 8560181050895361425440) (lf 1253511)) (node (lf 7046897705) (lf 119855693824090) (lf 7046897705) (lf 7046897705)) (node (lf 7047028805) (lf 7896125300132025040954) (lf 7047028805) (lf 7047028805)) (node (lf 893003) (lf 8191183108030599725068) (lf 893003) (lf 893003))) (node (node (lf 5436219409) (lf 3506553) (lf 1153025970023153712) (lf 5436219409)) (node (lf 8781505959783715618958) (lf 7895990176750040891422) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1071978771065159878) (lf 8486529214475047567450) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 974931) (lf 8560226076996030562318) (lf 974931) (lf 974931))) (node (node (lf 10404224882845061103626) (lf 119852807585799) (lf 7969930293024530235454) (lf 10404224882845061103626)) (node (lf 16577454231) (lf 963865983540641836) (lf 16577454231) (lf 16577454231)) (node (lf 1777753) (lf 124807186710548) (lf 1777753) (lf 1777753)) (node (lf 14020088513050675347548) (lf 5903651740395191353366) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8191210140627843104918) (lf 98964099989511) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11732696719070832476190) (lf 9371756733043346669614) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1585318752055656528) (lf 1044959920468590648) (lf 1585318752055656528) (lf 1585318752055656528)) (node (lf 3293455) (lf 8191075029336124031002) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 286739) (lf 3260709) (lf 1153043560733065242) (lf 286739)) (node (lf 12013854883) (lf 102263507779642) (lf 12013854883) (lf 12013854883)) (node (lf 4094042145) (lf 9371972905825460846638) (lf 4094042145) (lf 4094042145)) (node (lf 134705812644005) (lf 127558583386204) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 9597722763) (lf 3490139) (lf 828752497564123172) (lf 9597722763)) (node (lf 11745452171) (lf 1144039658604183652) (lf 11745452171) (lf 11745452171)) (node (lf 13758980235) (lf 1026922977138868282) (lf 13758980235) (lf 13758980235)) (node (lf 2056395) (lf 140747017977870) (lf 2056395) (lf 2056395))) (node (node (lf 12013756563) (lf 8926396423) (lf 1153049059767681072) (lf 12013756563)) (node (lf 3959857203) (lf 8043618172535514284062) (lf 3959857203) (lf 3959857203)) (node (lf 1761491) (lf 126451891175526) (lf 1761491) (lf 1761491)) (node (lf 9224480056518695862450) (lf 828750296124751892) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12617728140) (lf 810743599364210734) (lf 140750776664134) (lf 12617728140)) (node (lf 34638576115739) (lf 102262098051116) (lf 34638576115739) (lf 34638576115739)) (node (lf 122610245066955) (lf 1022407285701640218) (lf 122610245066955) (lf 122610245066955)) (node (lf 14093884496544365527102) (lf 8191102048734865047574) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 7158066364012550996100) (lf 3260721) (lf 7674638256163890004000) (lf 7158066364012550996100)) (node (lf 8412526037914533249156) (lf 1035940071326973957) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13490495683) (lf 7896125296833490157620) (lf 13490495683) (lf 13490495683)) (node (lf 135805189808295) (lf 1044912086343385100) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 13758472331) (lf 3359079) (lf 8560118003799113007142) (lf 13758472331)) (node (lf 34637904994343) (lf 138546787516421) (lf 34637904994343) (lf 34637904994343)) (node (lf 100344237589254090412032012) (lf 963882478497087564) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906676941) (lf 6125039686479826386958) (lf 15906676941) (lf 15906676941))) (node (node (lf 10671546515) (lf 981871589111578654) (lf 1153035866164822072) (lf 10671546515)) (node (lf 33538930286613) (lf 963857189192777758) (lf 33538930286613) (lf 33538930286613)) (node (lf 16376332484) (lf 1022413881831981068) (lf 16376332484) (lf 16376332484)) (node (lf 8121147495) (lf 972874282441244692) (lf 8121147495) (lf 8121147495))) (node (node (lf 34636696870927) (lf 95665028186119) (lf 8560289168072744091736) (lf 34636696870927)) (node (lf 9224227823600260169882) (lf 117655797940268) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8523604055) (lf 1022435873407041568) (lf 8523604055) (lf 8523604055)) (node (lf 17249059068) (lf 8191201127926667378710) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 1368199) (lf 3350935) (lf 8560136014899087638560) (lf 1368199)) (node (lf 15503581351) (lf 117656670568534) (lf 15503581351) (lf 15503581351)) (node (lf 15503794375) (lf 1026919678603984948) (lf 15503794375) (lf 15503794375)) (node (lf 66527500738601) (lf 1153009474932572172) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 11745353871) (lf 3539313) (lf 8191183127821809025072) (lf 11745353871)) (node (lf 105015240155279) (lf 837756396002181150) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027415695) (lf 9298140915524447191126) (lf 14027415695) (lf 14027415695)) (node (lf 62129856913457) (lf 792711605917188110) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10805780631) (lf 95666571690028) (lf 7969930291925018607676) (lf 10805780631)) (node (lf 12819308723) (lf 1035914783767707678) (lf 12819308723) (lf 12819308723)) (node (lf 119311441649815) (lf 124804099964942) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872496542763149099064) (lf 1044943972181000212) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 122608365609119) (lf 981883683873701940) (lf 122608365609119) (lf 122608365609119)) (node (lf 138551150198964) (lf 8053981228) (lf 138551150198964) (lf 138551150198964)) (node (lf 17114587295) (lf 1022431475763118118) (lf 17114587295) (lf 17114587295)) (node (lf 3293449) (lf 8191327228716233981974) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1253509) (lf 3440973) (lf 8191291205416773091360) (lf 1253509)) (node (lf 15637749927) (lf 1135026961925505114) (lf 15637749927) (lf 15637749927)) (node (lf 13490512069) (lf 918836586081779770) (lf 13490512069) (lf 13490512069)) (node (lf 909387) (lf 1153024868095590412) (lf 909387) (lf 909387))) (node (node (lf 14026940559) (lf 3375485) (lf 1153029268558086192) (lf 14026940559)) (node (lf 62125695688749) (lf 783713204097630238) (lf 62125695688749) (lf 62125695688749)) (node (lf 1071978771065127054) (lf 9371972930014716657754) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 679987) (lf 1153040261392826382) (lf 679987) (lf 679987))) (node (node (lf 12550660251) (lf 125351036813319) (lf 1153040264614051902) (lf 12550660251)) (node (lf 1107989974287270038) (lf 1135002771930857516) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 66526426882121) (lf 124809468690452) (lf 66526426882121) (lf 66526426882121)) (node (lf 114852565098911132447113276) (lf 8559982887014198624278) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1318945) (lf 1144013269854748677) (lf 1318945) (lf 1318945)) (node (lf 105015911243935) (lf 8412553062806469427246) (lf 105015911243935) (lf 105015911243935)) (node (lf 827491) (lf 1044959920737026108) (lf 827491) (lf 827491)) (node (lf 3227925) (lf 8560036932408750424090) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1204357) (lf 3260711) (lf 7969732118148251156512) (lf 1204357)) (node (lf 29140078370853) (lf 102263642062906) (lf 29140078370853) (lf 29140078370853)) (node (lf 1441185969645944864) (lf 1135002771931398190) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 9003074085041039229092) (lf 140754334580840) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 10403045515) (lf 3408225) (lf 1153024869706203172) (lf 10403045515)) (node (lf 24741897609229) (lf 126452897808486) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698504387) (lf 1035930176393625658) (lf 14698504387) (lf 14698504387)) (node (lf 1941613) (lf 7010438366023221690382) (lf 1941613) (lf 1941613))) (node (node (lf 1243006692703223812) (lf 86870478651422) (lf 8560136028093227171896) (lf 1243006692703223812)) (node (lf 1482931) (lf 837756400163045406) (lf 1482931) (lf 1482931)) (node (lf 14698602707) (lf 1144040757646000230) (lf 14698602707) (lf 14698602707)) (node (lf 8121131061) (lf 1044923081459761172) (lf 8121131061) (lf 8121131061))) (node (node (lf 18144022454287) (lf 918829990421299246) (lf 8191327260602071187536) (lf 18144022454287)) (node (lf 94905178115550791936065562) (lf 963882476215304236) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1126021967331868826) (lf 1022439171539320858) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 141304358953151) (lf 6936768487716607623190) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 303109) (lf 3424565) (lf 8560081971703559094304) (lf 303109)) (node (lf 56628003282983) (lf 112157702848519) (lf 56628003282983) (lf 56628003282983)) (node (lf 13758963909) (lf 918833288083767348) (lf 13758963909) (lf 13758963909)) (node (lf 9076843046387410583718) (lf 7305586270103599759372) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 25840603766799) (lf 3309929) (lf 1153025969352065062) (lf 25840603766799)) (node (lf 34637770711055) (lf 139646903238768) (lf 34637770711055) (lf 34637770711055)) (node (lf 112713566560397) (lf 981896877006602316) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584211047) (lf 7674566188674247294990) (lf 7584211047) (lf 7584211047))) (node (node (lf 7895918115861830975622) (lf 1035914782559158279) (lf 999900278654992440) (lf 7895918115861830975622)) (node (lf 93089501971846011145191444) (lf 8412697169198452523038) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 48934106488855) (lf 1022425976460066828) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798679) (lf 936849882931986452) (lf 7986798679) (lf 7986798679))) (node (node (lf 52231030431767) (lf 95666572296238) (lf 140752387293276) (lf 52231030431767)) (node (lf 8389107771) (lf 119854284357676) (lf 8389107771) (lf 8389107771)) (node (lf 52232909938719) (lf 140754333990944) (lf 52232909938719) (lf 52232909938719)) (node (lf 3162371) (lf 855766398747000854) (lf 3162371) (lf 3162371)))) (node (node (node (lf 204817) (lf 3473729) (lf 855771896305139744) (lf 204817)) (node (lf 3288670247) (lf 117656804851798) (lf 3288670247) (lf 3288670247)) (node (lf 15503909063) (lf 1035926878395613236) (lf 15503909063) (lf 15503909063)) (node (lf 108807751456828358694338600) (lf 8560036924712169029644) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 2214731791) (lf 3506547) (lf 7674692308155511570480) (lf 2214731791)) (node (lf 96218744414351) (lf 1026907583170314270) (lf 96218744414351) (lf 96218744414351)) (node (lf 16040845521) (lf 1035945570093285462) (lf 16040845521) (lf 16040845521)) (node (lf 13577312605488510795824) (lf 7674692289463813898254) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14563942553) (lf 102258474057733) (lf 972880879779774524) (lf 14563942553)) (node (lf 16577454265) (lf 1134993975838375966) (lf 16577454265) (lf 16577454265)) (node (lf 122609976533143) (lf 140754333843470) (lf 122609976533143) (lf 122609976533143)) (node (lf 1007675) (lf 140751447654420) (lf 1007675) (lf 1007675))) (node (node (lf 122606218076303) (lf 1035926877187244037) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523341883) (lf 139646433427500) (lf 8523341883) (lf 8523341883)) (node (lf 6376103969) (lf 1022431476434206768) (lf 6376103969) (lf 6376103969)) (node (lf 3244301) (lf 1044917583902113814) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1384593) (lf 3244369) (lf 8191327234213792120864) (lf 1384593)) (node (lf 12416589993) (lf 1035953267547095140) (lf 12416589993) (lf 12416589993)) (node (lf 14027399365) (lf 8043744288718243676218) (lf 14027399365) (lf 14027399365)) (node (lf 109412288176133264657432618) (lf 1153029266142167052) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11879587985) (lf 3473789) (lf 936845485690978352) (lf 11879587985)) (node (lf 3288703017) (lf 6862999530218191224862) (lf 3288703017) (lf 3288703017)) (node (lf 7583965261) (lf 119854821408858) (lf 7583965261) (lf 7583965261)) (node (lf 2007251) (lf 8560289127390813863950) (lf 2007251) (lf 2007251))) (node (node (lf 12550627467) (lf 126450682658823) (lf 1153049060707205182) (lf 12550627467)) (node (lf 1515577) (lf 963869282075574316) (lf 1515577) (lf 1515577)) (node (lf 14564384969) (lf 1022405086409916438) (lf 14564384969) (lf 14564384969)) (node (lf 1153060609606975724) (lf 6493974572352735019030) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 270367) (lf 918836583665713159) (lf 270367) (lf 270367)) (node (lf 17114325167) (lf 9297996778346138517550) (lf 17114325167) (lf 17114325167)) (node (lf 1892579) (lf 140754334236734) (lf 1892579) (lf 1892579)) (node (lf 3162391) (lf 7674638252865355120666) (lf 3162391) (lf 3162391)))))) (node (node (node (node (node (lf 90119) (lf 3162395) (lf 7674692296060883664922) (lf 90119)) (node (lf 88521290481808) (lf 981886982408585274) (lf 88521290481808) (lf 88521290481808)) (node (lf 4228358193) (lf 9371864819434403758126) (lf 4228358193) (lf 4228358193)) (node (lf 107598678076773038304280644) (lf 1022439175163199568) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 7379454317793767374980) (lf 3473751) (lf 140748226527264) (lf 7379454317793767374980)) (node (lf 3020251171) (lf 125353386180708) (lf 3020251171) (lf 3020251171)) (node (lf 15638143177) (lf 9371909862027747311674) (lf 15638143177) (lf 15638143177)) (node (lf 1941675) (lf 8560262104693537964044) (lf 1941675) (lf 1941675))) (node (node (lf 1812111379) (lf 3408255) (lf 8191327243009885143088) (lf 1812111379)) (node (lf 91882494582086001678942224) (lf 8486313008707584557086) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 114912656949392) (lf 1035953266674679908) (lf 114912656949392) (lf 114912656949392)) (node (lf 2023603) (lf 972859988789870612) (lf 2023603) (lf 2023603))) (node (node (lf 8043618172539877081226) (lf 8926461996) (lf 1153049061109858372) (lf 8043618172539877081226)) (node (lf 8120639513) (lf 1135006070465789996) (lf 8120639513) (lf 8120639513)) (node (lf 52233044189211) (lf 1022431474689376278) (lf 52233044189211) (lf 52233044189211)) (node (lf 2089087) (lf 7969714098252183502870) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597575) (lf 3440941) (lf 7674593220167616217120) (lf 1597575)) (node (lf 88255274414891845003001860) (lf 963882476215304197) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13624713411) (lf 8043618184630142189620) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798918) (lf 1152999579327774732) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 7453250302387237781643) (lf 3539297) (lf 999889283538714660) (lf 7453250302387237781643)) (node (lf 90671650296583557193433100) (lf 1135033558861054054) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 42336231399437) (lf 1135009369001164858) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389501029) (lf 8191029986742780477454) (lf 8389501029) (lf 8389501029))) (node (node (lf 47830836387863) (lf 837756396002066439) (lf 1153025970560024632) (lf 47830836387863)) (node (lf 1466531) (lf 8412634118803669221406) (lf 1466531) (lf 1466531)) (node (lf 14564352197) (lf 1022395190134030348) (lf 14564352197) (lf 14564352197)) (node (lf 2072821) (lf 972868784883023892) (lf 2072821) (lf 2072821))) (node (node (lf 52229017165847) (lf 1026916379263352837) (lf 140751447752784) (lf 52229017165847)) (node (lf 103916399648923) (lf 112158239719468) (lf 103916399648923) (lf 103916399648923)) (node (lf 8389369947) (lf 1022408385615937568) (lf 8389369947) (lf 8389369947)) (node (lf 9445881521099734106334) (lf 8191147084731138834454) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1105927) (lf 3359035) (lf 8191183119025716002848) (lf 1105927)) (node (lf 10847144907794660253702) (lf 1135019265344110668) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1630279) (lf 9371909858729212428340) (lf 1630279) (lf 1630279)) (node (lf 66528037642343) (lf 6493947545257412608012) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9961448981879765196806) (lf 3506539) (lf 999890383050342438) (lf 9961448981879765196806)) (node (lf 91277957943850287122137102) (lf 139646903238776) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1062963875027697860) (lf 112158240014412) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8523735087) (lf 7969732108252646506510) (lf 8523735087) (lf 8523735087))) (node (node (lf 5972893719) (lf 86870479208478) (lf 1153049060304551992) (lf 5972893719)) (node (lf 103916265447603) (lf 9371927861033094037534) (lf 103916265447603) (lf 103916265447603)) (node (lf 103367511432038389123694614) (lf 124804099375118) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023655) (lf 140750105313300) (lf 2023655) (lf 2023655))) (node (node (lf 105014166282395) (lf 837768490630152199) (lf 105014166282395) (lf 105014166282395)) (node (lf 8389107765) (lf 125352379449388) (lf 8389107765) (lf 8389107765)) (node (lf 122610245099679) (lf 1022431475628900388) (lf 122610245099679) (lf 122610245099679)) (node (lf 3514795) (lf 8191237156723686408214) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79791760605869320014184452) (lf 3260741) (lf 7674737335355692335136) (lf 79791760605869320014184452)) (node (lf 7046766629) (lf 1035947767908483077) (lf 7046766629) (lf 7046766629)) (node (lf 5973286983) (lf 1135006070466347060) (lf 5973286983) (lf 5973286983)) (node (lf 128108541313192) (lf 792710506405560332) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 5435957261) (lf 3424633) (lf 7969849220534656024624) (lf 5435957261)) (node (lf 8781505959783715651750) (lf 1144001175226777630) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14966907023) (lf 1144031961552912470) (lf 14966907023) (lf 14966907023)) (node (lf 958547) (lf 1153029266276384782) (lf 958547) (lf 958547))) (node (node (lf 50031738740763) (lf 112159246352428) (lf 1153049060572987452) (lf 50031738740763)) (node (lf 12013854871) (lf 810743593928343596) (lf 12013854871) (lf 12013854871)) (node (lf 9076770979996205891734) (lf 124805710135316) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2072701) (lf 1044957166320730132) (lf 2072701) (lf 2072701))) (node (node (lf 122608365592719) (lf 98965107114036) (lf 122608365592719) (lf 122608365592719)) (node (lf 69823216705583) (lf 8412526041208705155118) (lf 69823216705583) (lf 69823216705583)) (node (lf 6241853473) (lf 1022420481854636088) (lf 6241853473) (lf 6241853473)) (node (lf 3211535) (lf 6493974574551758274586) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 155659) (lf 3178789) (lf 1153025968546758682) (lf 155659)) (node (lf 11476967587) (lf 1035930175722176519) (lf 11476967587) (lf 11476967587)) (node (lf 4228259873) (lf 981880383795314734) (lf 4228259873) (lf 4228259873)) (node (lf 130307766132933) (lf 140754334384208) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 5033271307) (lf 3391835) (lf 6789194542823244169252) (lf 5033271307)) (node (lf 3959775267) (lf 1135032459349426276) (lf 3959775267) (lf 3959775267)) (node (lf 1679563) (lf 981886981401952314) (lf 1679563) (lf 1679563)) (node (lf 1958059) (lf 720654007852498958) (lf 1958059) (lf 1958059))) (node (node (lf 10403111059) (lf 3539327) (lf 1044931877553274928) (lf 10403111059)) (node (lf 97318457376912) (lf 9371756724247253647390) (lf 97318457376912) (lf 97318457376912)) (node (lf 5839151123) (lf 1144039658134306916) (lf 5839151123) (lf 5839151123)) (node (lf 1859795) (lf 140747823333396) (lf 1859795) (lf 1859795))) (node (node (lf 12684894349) (lf 139646903238700) (lf 1153040265150922822) (lf 12684894349)) (node (lf 101716906541208) (lf 981886979388424236) (lf 101716906541208) (lf 101716906541208)) (node (lf 104576584825608357357895706) (lf 1044959918186889238) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14093884496544902529118) (lf 1153009475603660822) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1335443) (lf 3408175) (lf 6936768493214165762080) (lf 1335443)) (node (lf 125906229469349) (lf 981896878013235276) (lf 125906229469349) (lf 125906229469349)) (node (lf 11953832472922519257092) (lf 837768494790950964) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 131407277777063) (lf 936825693675880460) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 9887797121270128132100) (lf 3457381) (lf 6789194543922755797030) (lf 9887797121270128132100)) (node (lf 90673421238057828838834188) (lf 8926462064) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 51132727140365) (lf 8412679180088710447180) (lf 51132727140365) (lf 51132727140365)) (node (lf 8389500973) (lf 7010456380421731205134) (lf 8389500973) (lf 8389500973))) (node (node (lf 10256777027746147745798) (lf 963857190602063902) (lf 7969930289725995352120) (lf 10256777027746147745798)) (node (lf 1482805) (lf 9298077834343338311710) (lf 1482805) (lf 1482805)) (node (lf 16376332498) (lf 1022405085738827788) (lf 16376332498) (lf 16376332498)) (node (lf 2007221) (lf 855780690384781332) (lf 2007221) (lf 2007221))) (node (node (lf 17044242358287) (lf 1035923578652311557) (lf 999917870841036888) (lf 17044242358287)) (node (lf 9224227824150620029082) (lf 1026938369496236076) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6376087639) (lf 1022421579755667488) (lf 6376087639) (lf 6376087639)) (node (lf 9408965512754617893054) (lf 8191183113528157863958) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 581639) (lf 3506491) (lf 7674692299359418548256) (lf 581639)) (node (lf 11745419427) (lf 981902375571374166) (lf 11745419427) (lf 11745419427)) (node (lf 12027736542807803314182) (lf 981883682867068980) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 62129454227529) (lf 7969714092754625363980) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 96217938911371) (lf 3441009) (lf 7674674293757002055728) (lf 96217938911371)) (node (lf 105015240155303) (lf 1144052852877934716) (lf 105015240155303) (lf 105015240155303)) (node (lf 1062962225558880396) (lf 1144026463994839116) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2089199) (lf 7010555459613533536270) (lf 2089199) (lf 2089199))) (node (node (lf 3825475609) (lf 1144001175697211422) (lf 1153029269363392572) (lf 3825475609)) (node (lf 1098979476296319140) (lf 9298185920734395400222) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 135804653084887) (lf 1022418280012775438) (lf 135804653084887) (lf 135804653084887)) (node (lf 13872496543863466164280) (lf 936856480001851412) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 122606352326807) (lf 918833289090400308) (lf 122606352326807) (lf 122606352326807)) (node (lf 139100906021045) (lf 126451891093548) (lf 139100906021045) (lf 139100906021045)) (node (lf 17114587351) (lf 140754334023716) (lf 17114587351) (lf 17114587351)) (node (lf 3211529) (lf 8191291199919214952470) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1384583) (lf 3260743) (lf 1153030366995988512) (lf 1384583)) (node (lf 11342766245) (lf 119855828041818) (lf 11342766245) (lf 11342766245)) (node (lf 5973352521) (lf 8043699252721969889338) (lf 5973352521) (lf 5973352521)) (node (lf 892971) (lf 8560117989505461846028) (lf 892971) (lf 892971))) (node (node (lf 9731956877) (lf 3539321) (lf 7674728336952530599984) (lf 9731956877)) (node (lf 8781505959233624260750) (lf 8043564129339985739806) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 999913480043151502) (lf 1026940569324912730) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 974899) (lf 1153035863346249742) (lf 974899) (lf 974899))) (node (node (lf 10404368998033136959498) (lf 119855827861548) (lf 936853182272372798) (lf 10404368998033136959498)) (node (lf 16577257623) (lf 981880382318559276) (lf 16577257623) (lf 16577257623)) (node (lf 5973401673) (lf 124807857881108) (lf 5973401673) (lf 5973401673)) (node (lf 14020088513050675347516) (lf 6493947550754970746902) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 8191210140627843104910) (lf 98965107179572) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819325103) (lf 7527109347266800336942) (lf 12819325103) (lf 12819325103)) (node (lf 1585318752055656480) (lf 1130531062167699512) (lf 1585318752055656480) (lf 1585318752055656480)) (node (lf 3326223) (lf 1153009475872096282) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 548883) (lf 3309861) (lf 1153049058291286042) (lf 548883)) (node (lf 12013887651) (lf 102262098051079) (lf 12013887651) (lf 12013887651)) (node (lf 3825606689) (lf 1035923579323858990) (lf 3825606689) (lf 3825606689)) (node (lf 128108474179749) (lf 17181925468) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 10403029131) (lf 3539291) (lf 8191183121224739258404) (lf 10403029131)) (node (lf 12550758563) (lf 1144039658738401380) (lf 12550758563) (lf 12550758563)) (node (lf 1663171) (lf 1026922977675739194) (lf 1663171) (lf 1663171)) (node (lf 2056363) (lf 5682272792713718054926) (lf 2056363) (lf 2056363))) (node (node (lf 14161240211) (lf 139647037456389) (lf 7010609525898806263864) (lf 14161240211)) (node (lf 3557187603) (lf 8412553054010376405022) (lf 3557187603) (lf 3557187603)) (node (lf 1794259) (lf 1135033558256975974) (lf 1794259) (lf 1794259)) (node (lf 2007157) (lf 936836688792256532) (lf 2007157) (lf 2007157))) (node (node (lf 12617777292) (lf 810743599498428462) (lf 1153043563685855302) (lf 12617777292)) (node (lf 94905178124558541550665770) (lf 102262634922028) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122610245066907) (lf 1022425977399590938) (lf 122610245066907) (lf 122610245066907)) (node (lf 115457101795695841518534718) (lf 8560036930209727168534) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1089541) (lf 3309873) (lf 7969786161343779700768) (lf 1089541)) (node (lf 1026919682161262724) (lf 1035940073407561804) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13758931139) (lf 8043699249423435006004) (lf 13758931139) (lf 13758931139)) (node (lf 9076870068535266394310) (lf 140746883760140) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 13758505101) (lf 3424615) (lf 1153022670817132582) (lf 13758505101)) (node (lf 26941189316623) (lf 138547391594608) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939107644646129676) (lf 9298122895628379537484) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16980484301) (lf 6493974567954688507918) (lf 16980484301) (lf 16980484301))) (node (node (lf 118208171532435) (lf 981871589245796382) (lf 972878680756518968) (lf 118208171532435)) (node (lf 31339638464533) (lf 963857189729648670) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 1130500272888872972) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 96763197653012) (lf 8121147479) (lf 8121147479))) (node (node (lf 52228882915343) (lf 95666572230702) (lf 1153043564893814872) (lf 52228882915343)) (node (lf 1548349) (lf 1144031961552699436) (lf 1548349) (lf 1548349)) (node (lf 6376054815) (lf 124805307924512) (lf 6376054815) (lf 6376054815)) (node (lf 17249059068) (lf 8560136009401529499670) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 1630343) (lf 3375425) (lf 1153024869437767712) (lf 1630343)) (node (lf 8486285992611741450374) (lf 117655261069319) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14430036163) (lf 1026919679140855860) (lf 14430036163) (lf 14430036163)) (node (lf 66528037642313) (lf 6493992581253686394892) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 6420178585566483398790) (lf 3359091) (lf 8560118009296671146032) (lf 6420178585566483398790)) (node (lf 131404458762415) (lf 918821190502809630) (lf 131404458762415) (lf 131404458762415)) (node (lf 14966988999) (lf 9371927891819419615318) (lf 14966988999) (lf 14966988999)) (node (lf 62129454063665) (lf 1153018271159943182) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12416393367) (lf 98959536521221) (lf 936852082760745020) (lf 12416393367)) (node (lf 12416606359) (lf 9298194927933650157598) (lf 12416606359) (lf 12416606359)) (node (lf 135804250415255) (lf 1022439170734014478) (lf 135804250415255) (lf 135804250415255)) (node (lf 1024123) (lf 140750776483860) (lf 1024123) (lf 1024123))) (node (node (lf 87421577519247) (lf 1026919677798285317) (lf 87421577519247) (lf 87421577519247)) (node (lf 1564735) (lf 138546787516460) (lf 1564735) (lf 1564735)) (node (lf 1144036915530088606) (lf 124805710577702) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3326217) (lf 8560262110191096102934) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1384581) (lf 3457357) (lf 8560226086891635212320) (lf 1384581)) (node (lf 11879653541) (lf 1144034161046044762) (lf 11879653541) (lf 11879653541)) (node (lf 14027399367) (lf 918836586618650682) (lf 14027399367) (lf 14027399367)) (node (lf 909355) (lf 855760901188861964) (lf 909355) (lf 909355))) (node (node (lf 10805715085) (lf 3391869) (lf 7674737344151785357360) (lf 10805715085)) (node (lf 3288719401) (lf 783713204634501150) (lf 3288719401) (lf 3288719401)) (node (lf 1071978770662473870) (lf 1035947768579670106) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 111830139851395718072385586) (lf 999877188910809102) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14698143899) (lf 125353386082348) (lf 999903577189875774) (lf 14698143899)) (node (lf 1107986675349635222) (lf 1144009971319816236) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 8120901705) (lf 127558583386132) (lf 8120901705) (lf 8120901705)) (node (lf 141304224719085) (lf 1153006177068728342) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 2214846489) (lf 1144013270325116980) (lf 2214846489) (lf 2214846489)) (node (lf 140200551866543) (lf 8486340039101441851438) (lf 140200551866543) (lf 140200551866543)) (node (lf 843875) (lf 140754334220348) (lf 843875) (lf 843875)) (node (lf 3277077) (lf 6789194537325686030362) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597573) (lf 3309863) (lf 738678305993293856) (lf 1597573)) (node (lf 55528894308389) (lf 1135009369605242938) (lf 55528894308389) (lf 55528894308389)) (node (lf 1441185969377509408) (lf 1144009971320356910) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 9003056068993060733092) (lf 5903597691702104670220) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 11476787339) (lf 3440993) (lf 1153025969217847332) (lf 11476787339)) (node (lf 33538393350181) (lf 126451891093509) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698504331) (lf 1035930176930496570) (lf 14698504331) (lf 14698504331)) (node (lf 7584194661) (lf 7305586271203111387150) (lf 7584194661) (lf 7584194661))) (node (node (lf 10182836929063844724740) (lf 783713205506916382) (lf 1153024871048380472) (lf 10182836929063844724740)) (node (lf 12550840499) (lf 9297996769550045495326) (lf 12550840499) (lf 12550840499)) (node (lf 14430134467) (lf 9372081023002843512934) (lf 14430134467) (lf 14430134467)) (node (lf 8389566565) (lf 140748226035732) (lf 8389566565) (lf 8389566565))) (node (node (lf 34636831121435) (lf 918829990555516974) (lf 8560262142076933308496) (lf 34636831121435)) (node (lf 94905178124557991190806554) (lf 981896874993221676) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1126021967331803290) (lf 1044959918455324698) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 141304358887647) (lf 7010555464011580047382) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 565253) (lf 3473717) (lf 1153018272367902752) (lf 565253)) (node (lf 56628003266595) (lf 112159246647372) (lf 56628003266595) (lf 56628003266595)) (node (lf 125907840344261) (lf 9371864822732938641460) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870067985174806694) (lf 7674521151578461880332) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 25840603750411) (lf 3342697) (lf 936839988132839462) (lf 25840603750411)) (node (lf 91276186993368266130636814) (lf 139646433361927) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130306155323589) (lf 9371927886321861476428) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523751535) (lf 720654011879129102) (lf 8523751535) (lf 8523751535))) (node (node (lf 1253401) (lf 1035914784774340638) (lf 1044936275599786040) (lf 1253401)) (node (lf 93091568025198314593337380) (lf 8486484145493424947230) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 52232641372183) (lf 124803965747212) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114783975) (lf 1044936275599491092) (lf 17114783975) (lf 17114783975))) (node (node (lf 52231030431759) (lf 1135002772535476270) (lf 140753058463836) (lf 52231030431759)) (node (lf 33539064504365) (lf 119854821228588) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825364451359) (lf 1022408385884373028) (lf 69825364451359) (lf 69825364451359)) (node (lf 3195139) (lf 8191210135125922136086) (lf 3195139) (lf 3195139)))) (node (node (node (lf 335889) (lf 3522881) (lf 1153025968949411872) (lf 335889)) (node (lf 3825541159) (lf 1135024762902249558) (lf 3825541159) (lf 3825541159)) (node (lf 8486466154191170060422) (lf 9371981916323250487348) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108541542600) (lf 7010555458514021908492) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 3288473615) (lf 3539315) (lf 846773493143404592) (lf 3288473615)) (node (lf 105015105904783) (lf 1035914782559272990) (lf 105015105904783) (lf 105015105904783)) (node (lf 14966988943) (lf 9298194958719975735382) (lf 14966988943) (lf 14966988943)) (node (lf 13577312605488242360368) (lf 1153024868229808142) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14564139161) (lf 102263507337260) (lf 1153040264479834172) (lf 14564139161)) (node (lf 12416508055) (lf 1144001175227334686) (lf 12416508055) (lf 12416508055)) (node (lf 135804116066455) (lf 124804636262420) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072827) (lf 1044953867785797652) (lf 2072827) (lf 2072827))) (node (node (lf 122608365592731) (lf 1035926879402246196) (lf 122608365592731) (lf 122608365592731)) (node (lf 4228243487) (lf 1144052852273938476) (lf 4228243487) (lf 4228243487)) (node (lf 6376071249) (lf 96763667775536) (lf 6376071249) (lf 6376071249)) (node (lf 3260685) (lf 140747555438614) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1646737) (lf 3342673) (lf 8560262115688654241824) (lf 1646737)) (node (lf 15637815465) (lf 1035953265466703879) (lf 15637815465) (lf 15637815465)) (node (lf 14564270277) (lf 8412679170193105797178) (lf 14564270277) (lf 14564270277)) (node (lf 1958125) (lf 8560181039900245147660) (lf 1958125) (lf 1958125))) (node (node (lf 14027071633) (lf 3506557) (lf 8191291214212866113584) (lf 14027071633)) (node (lf 3288702993) (lf 7527082316872943042590) (lf 3288702993) (lf 3288702993)) (node (lf 7583965257) (lf 1135026961187209306) (lf 7583965257) (lf 7583965257)) (node (lf 2007219) (lf 1153043559927758862) (lf 2007219) (lf 2007219))) (node (node (lf 14698111115) (lf 126452897726508) (lf 8560226106682844512324) (lf 14698111115)) (node (lf 3825639465) (lf 981883680853491756) (lf 3825639465) (lf 3825639465)) (node (lf 14564384921) (lf 1022407285433204758) (lf 14564384921) (lf 14564384921)) (node (lf 9445872513900345131196) (lf 6789122477532624715798) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 270361) (lf 918836587625283642) (lf 270361) (lf 270361)) (node (lf 17114325151) (lf 9371783754641110941742) (lf 17114325151) (lf 17114325151)) (node (lf 1859779) (lf 1022431477910601798) (lf 1859779) (lf 1859779)) (node (lf 3211543) (lf 1153018271965249562) (lf 3211543) (lf 3211543)))))) (node (node (node (node (node (lf 155655) (lf 3244315) (lf 1153024869035114522) (lf 155655)) (node (lf 1335331) (lf 1026922978548154426) (lf 1335331) (lf 1335331)) (node (lf 4228358177) (lf 963865985285799982) (lf 4228358177) (lf 4228358177)) (node (lf 107598678076773038304280612) (lf 1044959922079203408) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1138699) (lf 3490135) (lf 1153043561135718432) (lf 1138699)) (node (lf 3959791659) (lf 125353252028516) (lf 3959791659) (lf 3959791659)) (node (lf 1663051) (lf 8412697184591615311930) (lf 1663051) (lf 1663051)) (node (lf 1958115) (lf 140746884349964) (lf 1958115) (lf 1958115))) (node (node (lf 5570207763) (lf 3441023) (lf 8560262124484747264048) (lf 5570207763)) (node (lf 97318457376912) (lf 810734801861902366) (lf 97318457376912) (lf 97318457376912)) (node (lf 1728595) (lf 9298194966416557129828) (lf 1728595) (lf 1728595)) (node (lf 2056419) (lf 1044917583901540372) (lf 2056419) (lf 2056419))) (node (node (lf 10805797005) (lf 8053424135) (lf 7969930297422576746566) (lf 10805797005)) (node (lf 11511308765289616048152) (lf 1144013269854748716) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 51133398212635) (lf 124804636835862) (lf 51133398212635) (lf 51133398212635)) (node (lf 69826975227967) (lf 720658409925640214) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 1204363) (lf 3457325) (lf 8560036935707285307424) (lf 1204363)) (node (lf 88255274414894044227608580) (lf 963882476215304199) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 14161600707) (lf 8412553066105004310580) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798886) (lf 720652908340871180) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1155085) (lf 3375461) (lf 1044925280483508260) (lf 1155085)) (node (lf 90673421238059478307651620) (lf 1135033558995271782) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 51132458688525) (lf 1144016568390123578) (lf 51132458688525) (lf 51132458688525)) (node (lf 7315693645) (lf 1153003977508569102) (lf 7315693645) (lf 7315693645))) (node (node (lf 47830836371475) (lf 837756401169678366) (lf 7674728341350577111096) (lf 47830836371475)) (node (lf 1466515) (lf 8486421095098641645598) (lf 1466515) (lf 1466515)) (node (lf 16443449541) (lf 124803965157388) (lf 16443449541) (lf 16443449541)) (node (lf 16980549813) (lf 1044926379994693652) (lf 16980549813) (lf 16980549813))) (node (node (lf 34636831121423) (lf 1026916381478387758) (lf 8560289163674697580624) (lf 34636831121423)) (node (lf 105015911276699) (lf 1135019264605519916) (lf 105015911276699) (lf 105015911276699)) (node (lf 68725718605901) (lf 1022413883174158368) (lf 68725718605901) (lf 68725718605901)) (node (lf 9445881521099734106302) (lf 1153018271696814102) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 122887) (lf 3391803) (lf 8560118000500578123808) (lf 122887)) (node (lf 11342766243) (lf 1144026464464650316) (lf 11342766243) (lf 11342766243)) (node (lf 56630687899719) (lf 8412697181293080428596) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454243913) (lf 6493974566855176880140) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 9961448981879698046982) (lf 3285391) (lf 1044926379995136038) (lf 9961448981879698046982)) (node (lf 91277957943849737030778894) (lf 139646433427463) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 936861435992506508) (lf 1135019264605814860) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17114718439) (lf 8560027918612425900046) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214797333) (lf 86870479274014) (lf 7674701321951836094524) (lf 2214797333)) (node (lf 103916265447589) (lf 8486529181489698734110) (lf 103916265447589) (lf 103916265447589)) (node (lf 122610110882003) (lf 1022399588314824718) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023639) (lf 104459779162132) (lf 2023639) (lf 2023639))) (node (node (lf 122606352326811) (lf 837768495797583924) (lf 122606352326811) (lf 122606352326811)) (node (lf 8389107757) (lf 1135032458745249836) (lf 8389107757) (lf 8389107757)) (node (lf 17114587355) (lf 124805576359972) (lf 17114587355) (lf 17114587355)) (node (lf 3547567) (lf 8191246163922941165590) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1106053) (lf 3342661) (lf 7969885240535582031904) (lf 1106053)) (node (lf 3825606697) (lf 1035947769988956250) (lf 3825606697) (lf 3825606697)) (node (lf 7047028807) (lf 1144013269855305780) (lf 7047028807) (lf 7047028807)) (node (lf 128108407095464) (lf 8560081960708442816524) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 3288604689) (lf 3449251) (lf 855780692398161968) (lf 3288604689)) (node (lf 8781442908838841073806) (lf 6862972508620426952734) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16040648847) (lf 1144031961552978006) (lf 16040648847) (lf 16040648847)) (node (lf 958515) (lf 1153030365788028942) (lf 958515) (lf 958515))) (node (node (lf 50031738707987) (lf 117656670355500) (lf 891817185998585918) (lf 50031738707987)) (node (lf 12819161239) (lf 837765192095219756) (lf 12819161239) (lf 12819161239)) (node (lf 9076798002144061472918) (lf 124806381305876) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727329366109) (lf 140752387293204) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 7010483411371519295630) (lf 98964099989509) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 69823216705567) (lf 810743597954924590) (lf 69823216705567) (lf 69823216705567)) (node (lf 6241787937) (lf 1022431476971077688) (lf 6241787937) (lf 6241787937)) (node (lf 3244303) (lf 7010483408616565243930) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 286731) (lf 3195173) (lf 1153035864151556122) (lf 286731)) (node (lf 12013838499) (lf 1035930177937129530) (lf 12013838499) (lf 12013838499)) (node (lf 4094107697) (lf 981880384332185646) (lf 4094107697) (lf 4094107697)) (node (lf 130307766132901) (lf 999917871176597592) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1812062219) (lf 3440987) (lf 792723700545093668) (lf 1812062219)) (node (lf 11745452195) (lf 1135032458745249799) (lf 11745452195) (lf 11745452195)) (node (lf 13758980291) (lf 9371927876426256826426) (lf 13758980291) (lf 13758980291)) (node (lf 1859787) (lf 792711602964168718) (lf 1859787) (lf 1859787))) (node (node (lf 12013723795) (lf 8925839367) (lf 140749300269104) (lf 12013723795)) (node (lf 11879645328) (lf 7527109338470707314718) (lf 11879645328) (lf 11879645328)) (node (lf 6107586627) (lf 1135032458745413732) (lf 6107586627) (lf 6107586627)) (node (lf 1859763) (lf 738678302235164692) (lf 1859763) (lf 1859763))) (node (node (lf 10738679948) (lf 139646432804871) (lf 999907975236386886) (lf 10738679948)) (node (lf 1531963) (lf 1026922976333217836) (lf 1531963) (lf 1531963)) (node (lf 104576584816600607743361050) (lf 140754333909014) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 14093884496544902529086) (lf 8191093041535610290198) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1597587) (lf 3457327) (lf 7010555469509138186272) (lf 1597587)) (node (lf 810740302977712260) (lf 1026932874152804428) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 97926681079912863791333380) (lf 9297996781644673400884) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805324288167) (lf 972854491231715340) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 9887797121270329483268) (lf 3506533) (lf 8560081975002093977638) (lf 9887797121270329483268)) (node (lf 90673421238059478307602444) (lf 8053981191) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 51132458639373) (lf 8486466156383682871372) (lf 51132458639373) (lf 51132458639373)) (node (lf 7315497005) (lf 8191048001141289992206) (lf 7315497005) (lf 7315497005))) (node (node (lf 10256777031044682629126) (lf 963857187447488519) (lf 936849883737489464) (lf 10256777031044682629126)) (node (lf 33538661834789) (lf 8043744273325080887326) (lf 33538661834789) (lf 33538661834789)) (node (lf 134154915823812) (lf 1022407284762116108) (lf 134154915823812) (lf 134154915823812)) (node (lf 2023543) (lf 882802288551657492) (lf 2023543) (lf 2023543))) (node (node (lf 34636696870935) (lf 1035923580867362862) (lf 1044953867785830488) (lf 34636696870935)) (node (lf 9224227824150619963546) (lf 1035945568885194796) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8523604059) (lf 1022425977802244128) (lf 8523604059) (lf 8523604059)) (node (lf 17249059068) (lf 8560117995003019984918) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 1171591) (lf 3522875) (lf 7969840204539308245024) (lf 1171591)) (node (lf 127005338427555) (lf 1026938371710943318) (lf 127005338427555) (lf 127005338427555)) (node (lf 12027736550504451858438) (lf 9371927873127721943092) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 62129454227497) (lf 720652912367501324) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 10671480971) (lf 3457393) (lf 7969822198936891752496) (lf 10671480971)) (node (lf 97318524477583) (lf 783713199668428830) (lf 97318524477583) (lf 97318524477583)) (node (lf 1062963875027648652) (lf 8412697199984778100822) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 17114718383) (lf 7674638246268285353998) (lf 17114718383) (lf 17114718383))) (node (node (lf 5972959257) (lf 1144001175831429150) (lf 8560181066288524214332) (lf 5972959257)) (node (lf 1098981675319574692) (lf 9371972897029367824414) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 122610110881943) (lf 1022425976594284558) (lf 122610110881943) (lf 122610110881943)) (node (lf 13872496543863466033208) (lf 107758314094612) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 105014166282383) (lf 963869285229969460) (lf 105014166282383) (lf 105014166282383)) (node (lf 16980091067) (lf 1135033558256893996) (lf 16980091067) (lf 16980091067)) (node (lf 14967038111) (lf 1022413883576811558) (lf 14967038111) (lf 14967038111)) (node (lf 3227913) (lf 8560226081394077073430) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1646727) (lf 3342663) (lf 7969930276531855818784) (lf 1646727)) (node (lf 11879653543) (lf 119855693889626) (lf 11879653543) (lf 11879653543)) (node (lf 7047094345) (lf 8412634134196832010298) (lf 7047094345) (lf 7047094345)) (node (lf 909411) (lf 1153022669072302092) (lf 909411) (lf 909411))) (node (node (lf 10805715087) (lf 3187075) (lf 882802290162434096) (lf 10805715087)) (node (lf 1450033) (lf 8412499010814847860766) (lf 1450033) (lf 1450033)) (node (lf 1071971074081079438) (lf 1026940569861783642) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 811091) (lf 8191327224318187470862) (lf 811091) (lf 811091))) (node (node (lf 10671579283) (lf 125351036813317) (lf 1153035866567475262) (lf 10671579283)) (node (lf 855785096216887446) (lf 1026916379263352876) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 8120901719) (lf 124808529051668) (lf 8120901719) (lf 8120901719)) (node (lf 14020088513050675216444) (lf 7010456384819777716246) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 8191210140627843072142) (lf 1135006071070359604) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819325087) (lf 7896044228741662457902) (lf 12819325087) (lf 12819325087)) (node (lf 1585318752055590944) (lf 140754334187576) (lf 1585318752055590944) (lf 1585318752055590944)) (node (lf 3178773) (lf 8560027925209495666714) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162407) (lf 6493992592248802672672) (lf 77978150488493595035746308)) (node (lf 8338730055520019054755) (lf 102263641997370) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1441185969646010416) (lf 9371981913024715604014) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 130307497435301) (lf 1044959923018727518) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 11476770955) (lf 3318163) (lf 8560118002699601379364) (lf 11476770955)) (node (lf 12550758539) (lf 126451354222597) (lf 12550758539) (lf 12550758539)) (node (lf 1794251) (lf 9298185936127558189114) (lf 1794251) (lf 1794251)) (node (lf 1663147) (lf 5903633721598635327502) (lf 1663147) (lf 1663147))) (node (node (lf 945853788618670227) (lf 86864371630085) (lf 7674692312553558081592) (lf 945853788618670227)) (node (lf 3959840803) (lf 8486340030305348829214) (lf 3959840803) (lf 3959840803)) (node (lf 1728707) (lf 1144040757645934694) (lf 1728707) (lf 1728707)) (node (lf 8389599349) (lf 972865486348091412) (lf 8389599349) (lf 8389599349))) (node (node (lf 1302559) (lf 837765197128482862) (lf 1153049061244076102) (lf 1302559)) (node (lf 94905178124558541550665754) (lf 1135009369000722476) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610245001371) (lf 1022431474957811738) (lf 122610245001371) (lf 122610245001371)) (node (lf 141304358953199) (lf 1153012774138593302) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 106501) (lf 3375413) (lf 792721501521838112) (lf 106501)) (node (lf 1026919682362613892) (lf 1035940073541779532) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 125907840311491) (lf 8486421107193269551156) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870068535266394278) (lf 5903633720499123699724) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 918813498284261508) (lf 3457383) (lf 8560136018197622521894) (lf 918813498284261508)) (node (lf 34637904994319) (lf 138546787516423) (lf 34637904994319) (lf 34637904994319)) (node (lf 100344827939109294114897932) (lf 9371909871923351961676) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 138554371768524) (lf 6789122473134578204686) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 14429642899) (lf 1026907585519583262) (lf 8560262128882793775160) (lf 14429642899)) (node (lf 64325255864357) (lf 9298122870339612098590) (lf 64325255864357) (lf 64325255864357)) (node (lf 52232775721031) (lf 1022418279878557708) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800679) (lf 1044931877552914452) (lf 8523800679) (lf 8523800679))) (node (node (lf 34636696838159) (lf 95666438078510) (lf 1153049062452035672) (lf 34636696838159)) (node (lf 4094124085) (lf 1026940568519524396) (lf 4094124085) (lf 4094124085)) (node (lf 8523603999) (lf 1022439171941974048) (lf 8523603999) (lf 8523603999)) (node (lf 2105598) (lf 1153024868766679062) (lf 2105598) (lf 2105598)))) (node (node (node (lf 204807) (lf 3408193) (lf 7674701306558673305632) (lf 204807)) (node (lf 1384489) (lf 117656804786262) (lf 1384489) (lf 1384489)) (node (lf 15503777987) (lf 9371972909123995729972) (lf 15503777987) (lf 15503777987)) (node (lf 66528037642281) (lf 1153011673955860492) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1187857) (lf 3391859) (lf 1153022671488221232) (lf 1187857)) (node (lf 131403519221903) (lf 963857187447603230) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040730823) (lf 9371972927815693402198) (lf 16040730823) (lf 16040730823)) (node (lf 13577312605488510992464) (lf 828740402936217614) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14563877015) (lf 98959536521223) (lf 8560226102284798001212) (lf 14563877015)) (node (lf 12819308711) (lf 9371981904228622581790) (lf 12819308711) (lf 12819308711)) (node (lf 122609976631447) (lf 1044959917650018318) (lf 122609976631447) (lf 122609976631447)) (node (lf 1040507) (lf 114355383959572) (lf 1040507) (lf 1040507))) (node (node (lf 122606218076311) (lf 1026919680013271092) (lf 122606218076311) (lf 122606218076311)) (node (lf 4228341807) (lf 139646433361964) (lf 4228341807) (lf 4228341807)) (node (lf 6376104025) (lf 1044959919260631078) (lf 6376104025) (lf 6376104025)) (node (lf 3178765) (lf 1153040261929697302) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1646725) (lf 3490125) (lf 1153035864554209312) (lf 1646725)) (node (lf 12416524453) (lf 1144034161180262490) (lf 12416524453) (lf 12416524453)) (node (lf 14564270279) (lf 9298077849736501100602) (lf 14564270279) (lf 14564270279)) (node (lf 811051) (lf 8560145011103226118156) (lf 811051) (lf 811051))) (node (node (lf 11879456909) (lf 3416479) (lf 1153030368069730352) (lf 11879456909)) (node (lf 3288719377) (lf 9297942726354516951070) (lf 3288719377) (lf 3288719377)) (node (lf 1712209) (lf 1035947769116541018) (lf 1712209) (lf 1712209)) (node (lf 2023669) (lf 1044913185855602702) (lf 2023669) (lf 2023669))) (node (node (lf 12550627475) (lf 126450682658821) (lf 140750239793214) (lf 12550627475)) (node (lf 1107989974287171734) (lf 837768490630152236) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 8120901657) (lf 138004279394324) (lf 8120901657) (lf 8120901657)) (node (lf 141304224719037) (lf 6051252714582900473878) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 2214846489) (lf 918836583665713157) (lf 2214846489) (lf 2214846489)) (node (lf 140200551866527) (lf 837765195719196718) (lf 140200551866527) (lf 140200551866527)) (node (lf 811075) (lf 972881979761164350) (lf 811075) (lf 811075)) (node (lf 3293461) (lf 6936768489915630878746) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1138823) (lf 3326247) (lf 8560027928508030550048) (lf 1138823)) (node (lf 55528894341157) (lf 1135009369739460666) (lf 55528894341157) (lf 55528894341157)) (node (lf 1441184869865881632) (lf 9372080992216517935150) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 9003074083391570215076) (lf 6493893502061884063756) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 13624270987) (lf 3473761) (lf 1153030367264423972) (lf 13624270987)) (node (lf 26941055082509) (lf 126452763656294) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 9298194943326812946490) (lf 1679437) (lf 1679437)) (node (lf 8389533805) (lf 7674521152677973508110) (lf 8389533805) (lf 8389533805))) (node (node (lf 1243022085866012676) (lf 783713205641134110) (lf 7674701319752812838968) (lf 1243022085866012676)) (node (lf 12148170915) (lf 9371783745845017919518) (lf 12148170915) (lf 12148170915)) (node (lf 14430134419) (lf 138546787582064) (lf 14430134419) (lf 14430134419)) (node (lf 8389566517) (lf 972867685371379732) (lf 8389566517) (lf 8389566517))) (node (node (lf 52229017165851) (lf 963865986829303854) (lf 1153040265822011472) (lf 52229017165851)) (node (lf 105016045559987) (lf 1026932871938015276) (lf 105016045559987) (lf 105016045559987)) (node (lf 1126020317460381850) (lf 1130531060154433562) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 141304358887615) (lf 7231916392896497319958) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1155205) (lf 3522869) (lf 7674674284960909033504) (lf 1155205)) (node (lf 10846892702916925472774) (lf 112159112495180) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 15369576645) (lf 8043744285419708792884) (lf 15369576645) (lf 15369576645)) (node (lf 1908841) (lf 8191029985643268849676) (lf 1908841) (lf 1908841))) (node (node (lf 81604190059559036492267526) (lf 3359083) (lf 8560226090190170095654) (lf 81604190059559036492267526)) (node (lf 91277957943850287122169894) (lf 139647037456496) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912724033677) (lf 9371972922318135263308) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584210991) (lf 8191075022739054264334) (lf 7584210991) (lf 7584210991))) (node (node (lf 1677910037) (lf 86868935032837) (lf 140749837140024) (lf 1677910037)) (node (lf 93091568025198314593337364) (lf 981871587702292510) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215151174) (lf 1022439170599796748) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17114783959) (lf 140749836845076) (lf 17114783959) (lf 17114783959))) (node (node (lf 86441664369572614550798350) (lf 1135002772669693998) (lf 1153049062854688862) (lf 86441664369572614550798350)) (node (lf 68723570860085) (lf 1144034160575987756) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825364418591) (lf 1022413883442593828) (lf 69825364418591) (lf 69825364418591)) (node (lf 3227907) (lf 8560145016600784257046) (lf 3227907) (lf 3227907)))) (node (node (node (lf 598033) (lf 3547567) (lf 7674728328156437577760) (lf 598033)) (node (lf 7046766631) (lf 1144031962157006934) (lf 7046766631) (lf 7046766631)) (node (lf 1646665) (lf 98964100481076) (lf 1646665) (lf 1646665)) (node (lf 128108541542568) (lf 7231916387398939181068) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 5435957263) (lf 3252619) (lf 8191201142220318539824) (lf 5435957263)) (node (lf 105015105872015) (lf 86868935147550) (lf 105015105872015) (lf 105015105872015)) (node (lf 16040730767) (lf 9371981935014948159574) (lf 16040730767) (lf 16040730767)) (node (lf 13577312604388730732592) (lf 7674701296663068655630) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1269787) (lf 102258474057735) (lf 999902477678247996) (lf 1269787)) (node (lf 16577405095) (lf 1134993975838441502) (lf 16577405095) (lf 16577405095)) (node (lf 9076798002144061571270) (lf 124804904730644) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2089211) (lf 140751984590868) (lf 2089211) (lf 2089211))) (node (node (lf 105014031999119) (lf 98963563118597) (lf 105014031999119) (lf 105014031999119)) (node (lf 8523341871) (lf 6862999539014284247086) (lf 8523341871) (lf 8523341871)) (node (lf 6376071201) (lf 124806381666352) (lf 6376071201) (lf 6376071201)) (node (lf 3293453) (lf 8560289131788860375062) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1384601) (lf 3359063) (lf 1153040262600785952) (lf 1384601)) (node (lf 15637881001) (lf 1035953267681312868) (lf 15637881001) (lf 15637881001)) (node (lf 15638012101) (lf 8486466146488078221370) (lf 15638012101) (lf 15638012101)) (node (lf 1941731) (lf 1153030365653811212) (lf 1941731) (lf 1941731))) (node (node (lf 14027202705) (lf 3539325) (lf 8560226095687728234544) (lf 14027202705)) (node (lf 7583703085) (lf 7896017198347805163550) (lf 7583703085) (lf 7583703085)) (node (lf 7583965201) (lf 1144034160576168026) (lf 7583965201) (lf 7583965201)) (node (lf 2056439) (lf 1153049057485979662) (lf 2056439) (lf 2056439))) (node (node (lf 14698373275) (lf 8926396460) (lf 1153035866970128452) (lf 14698373275)) (node (lf 3825639449) (lf 1026919677798285356) (lf 3825639449) (lf 3825639449)) (node (lf 119311374549144) (lf 1022408384944848918) (lf 119311374549144) (lf 119311374549144)) (node (lf 1153060609606975676) (lf 7010483406417541988374) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 270353) (lf 963872583764852794) (lf 270353) (lf 270353)) (node (lf 140200551768223) (lf 7896125293534955274286) (lf 140200551768223) (lf 140200551768223)) (node (lf 1859747) (lf 124807858061382) (lf 1859747) (lf 1859747)) (node (lf 3227927) (lf 828747000005984282) (lf 3227927) (lf 3227927)))))))
set_option maxRecDepth 524288 in
private def p37245 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfbc1d552878a361d1c2e281390ad11e363ab878ca50b1c943bd528382ba0e32940c32324f922e643488b8a4ff0a2c17c82bea4fb05cc1d9527b911649e648188f2a4ef234441742c78eae0a2c1f282c70f2a20bc4688908a4eb231c3e85273864e1c4c0888372a4e3010c04c84bb016d0d46020826d041608ca1a4c3490dfa0d42937c31d075549b63a3813aa4d70c6c1b951c58e8a4712934c5470a9a1c4a933d267205609ac81d526784ce09a48235265841608c2830c72d0695417e82f906108d241d2931c2d90752084414c505f88de11ac82f52618d92123434c502784b609a4813525f84d2099480b525d80a609c4042525b80aa11e40425259a112495e36a9076a4ab40e43d0903ca4a717ec3af873d0e2549460c4834ea49f06341a7480f91e2203a926c159040921a64778868a4971d54422884d0f921f1447988930b161634372866b0ee54926379858ea48f1d7435887230ef949162418084a4871b4427a52419206211291fd2270bd548f64818898a4771f044825239827207c28e3d1c70b41484e06982e8a3eb1d5c1f286c505161e4c90c8398a3e317cc39086a92425330618e834e97971d743c14671979619c468a91f116a233048fa8cf4a46f17e430c4cc199822f2a8fcc3ad075e1bf434287829983345c3388d15198216bc8fc92370f6e458291bcd170ce2345466085af23f21d743db83c30efe1c9c62c522f8ffe237c3f3522d8e8e1c4a8fcc757076a0f3c1e88c9b18b20a1c1ed8313072a211c42687c10f8a241444987910f261bac9164cc18ce234548f88b5123ea33d42d191f91981482e28985cf0ac547d63ae81750b9247d2338c6710f9223cc8f88b511a2e1d5c8ea85a50b5233d46608cd98ec205d42e484910b39305628a87878ec212442cf4671a3e22d4468b8845111624049058d15245e1e1c3388d150f6a0f1c8b147878b5e16cc67a8cd90ec205d48f646719a2e47c45a88d15076a48bc3ab86710dd61ce466c81390f0e1e4c1ea923703e2034c1ef8c14a46f057c0ba8cf50b4a162a3c3c73919b204e437687570cea1b143c38c15072a0fe40698c9b02e607c2338d22f0ce233d491ac76102ea47d624b859c8ce31d5c3c686730f220f542d2858923ea142464d867119b148be3ab85ab0b9233d42d285cf19b21ce4284922ea4571d848f6520b908a345c3ab920b076a0f3c1e88c9b18b20a1c1ed91fea4171d748f88b51245633d40ba923524161e0a91ac75d0d0617242ce520b8eba1bec90552338eba1ad424887830df6167a915c75d23e22d4468b922b198248c635a91d2a45f1e34916c6730b1148ae2d7890111161d5c2d184890b121634375850919b21e441ea91f51936173c1c8915ea3e347c4689485d921a106c3e3c7c710b948a60b2839ca44f475c44c52258ee219b41ca51cd8ec24732907c761241d488e2fc84410c3d488638f86ad07921db290fc763243b0c8c1d5521b8eae486a908c75724221f244799201108e1f04482921b8f221e4c37086690ed948061cb86e724014866482921791ee211a908c757108a24041cb86ed0f21473628d84972399483e28d920b892e167a8ffc313072947c68ff8d150eba345c9058c9b241e47c41ea83e9182a0c8c14883aaa3e3482c64d920f23fe34543ae921118b20c7439392190d0a0eac1d891f1242d486690791ff1a2a1d743db877ca42f05fc67a52158be6484e10f860aa423345c2db87310eae1e4448087c910aa07ec1c0841907862f2a907d1ff079e3452905d1ff1a2a345c39885b70eae0f9c3c889010f92215490583b507a23164906c1fb07021062905cd170b6e1cc43ab83e70f2224143e08847241648340af8399050e2f2a906d1ff1a2a48343db9006a41b1d740b28cf50e4a1e0c34191caa41747fc68a9209076e3162904c72724071d7490152078eba481639292038f6e1dfa8ffcd170e6216dc3ab871723fe16942d48cf519821d8424885150b3e057c0bf8c9b07ce1e4448089050f921f04479884724020f045e55201873219b43b651ff9a2e1cc42db875723fe23cc3e4890107c21e428ffc7171a2e1d5c3b586ad179547f623f8664a3f71d5c445888d0f921f0447989050ed619a43c651f58ec61d5c3c683230ce61b142c68c1502be0a441d951f382ca0a2c8f9858aa3e347c466091f923ea345c2db87310eae0f543c889010f9223cc0cb87b708021d8c8fd8d150e4a1ad43bd51fba3aa2f2a8fcc5a51a2a47de3ae87250d6a1edc3bd51f59a2e16dc398875707aa1e4448287c1111a211c1f68c9b02ca16342c5867923e71bcc1ce51f19a2e16dc398875707aa1e4448287c1111a168c244858d02ca326c1f68d170e620f5460a91eb179547be19183b0a3d71d5c3c889050f82223424486af23d61bbc2c451ed892e146c2d051eb8eae1b14141878f23d319ec8f3c90523cb23dc460478b8e2e1aac3b646718de619d4338878b07760e523c5c5cf0d8a305406986730ce20f543c5813903e2057c8f1c5a50b1947862b7873523bf1c6c1c0874ea3bb1d640b28398a3b70bc436283df082e1e3c8ecc85523af240c48051d58d5a0f1c3b851d38e4a1e0a8e8c3ed0755473e2cf8711076147362e08598a39714542cf51c98b3e471e2908523006547162fd86cb04a618f28e1c7410f59470603c807f061d197e145828716e1197632e80830cbd) (ReplayFast.packedGroup 6 0x1d8c4f689e902ee05fc0bd8c4d256a4ccc8f15337886a00ca999c48725db1b4434c521d879e18645f482910ec64bb490e52ff8c821b62976c61925fd4b4e30c8be905221d8c1f683aea55347048f7c27b071923d635c86c111830bb41298c5a8c331d5c18586c507be4ccc30c83b50d8a1d5c41188c111ea0f3c6328b8305061ab417892d305561db405386e30e3a19ec62a8487094e30ec95984410999186630c92dd0d8a1d5c3b191ef18ca4aa43e088c126714aa61ef86c50eae0c2c97651efa3de18640af83df0d8a0c2c3ab88a10f2547be1ef86c50eae0c2c8f7869b266e31942d38c3b0d662e0c62a871d0f2624043e488f325514cde8f783df0d8a1d5c185933711824cce3e092ed920a1e4a8f7c76323de474c63251efa5de18663b1861918ca474c3b1868523dd186630c933325d94cfe1e3933d85e2106a99dc48d09894c5623f8084a58f223446092c68c334ccc62683df0d8a1d5c185879312021f2446488f3267631949508c3b17061d5c98a86ad0ed61c5438e848d0c32315299dc30b07be1b143ab8793120a1f044609333189a1d8c99cd1d3266f1a6c35a86b118762e0c62a8489050617cc33d53358ee21aac61d849123954cce4f689e925831d8c8e483b1239e0ca419592c0a6631e14902c3cf0ec64812918c3cf2461186635984410c32131431f84f70dae317a918c763246120164778804a4eb49d403251c98ec61a5c14a829723914cbe3ab90a4a65b09e43324841912e2102995c5090a814ca63a087a48f571d8c1fa87aaa64f1f2441052b78d7a4ada992c70507554c8e35e878ca643230c33d531f8a2a166298ec73f0f494c6e3aa87390f21124e3b1871106520cac24985a0a6331f0447a531786464a42950c75909121aac950531586161d8c2fc85fb0d221c3c62a8c5b07621aa439b86c1076a0f3c3c68c6512021c743e488f30ed94b4e35683c725a64292989c2910d314c462478698a6031d8c14883f50d9e1eb438283b2a5fb034c27852f98882131295bc75911424adc8fc52a582e64a92978c6fd0e2214b2970c85508354ade445878d0f921b84479876aa53f240c44550a586164a7c85251f98eb216342c58673256d429618587930f1a0f541f0873916124b8462147838eae1e4a1d0d2f10ec60f3c1d08c4d02fe166c2ce86fb0d061e0a1d0d2f1079e4be4185875925fa30ec2449303214a0e842c6815f23f10e8697c83a126022c22987c4fb261b07ec2f7530b8e72316c984cbe9260f310c982c45b23894c0e1e787630eff1c943bf50a5a5fa30ec244875925e20f3c97c83a116120c2c3b189e9260216340af87250f06457c34286b107622e0c1948235214a0a7488587b707ea0c22980c30b11161f2444c81fb0bde13ec62f52ff87da2fa297ec76325e20f3c91852f9a5e21d8c1e792f902fe31342d1923118754be6978876325f20ec437e87110f06166c35a8c4d25f7168c61d52f98d0a474a8fcc76323f14bc63b18c6525f24bbc97852f98f720c2c8dd52f78eaa1ab41e382f10ee24bd620d92f391ea23dc42b52f18b4a4bac2ce8c4ca5db169462648a18eaa240448287c90f8223cc44692ec8f8b1f1445052ef8b4a4b72976c58d0b1619ac372876aa5d716942d48c4d092230ea1d0c3a125d305cc973c3ef0ec64ae2972c7250a594a263b1832325110e860b983a1254b1d8c19183ef07590e8697283a118ce0a445f4868506160f7c8bc87b30eee4a92972c68d0ec60fdc8e152e38d5a4b4c3c6527d8a2e1464019430ba4fa0a5c14a86970b561d8c4f689e9061631340bf91c686170c2c2d78c66a5c30c8c9575281a4f220aa185d27d0d1a1d8c1f885ab23850c26185807b061149f6970927d092e313293ed2e725c6310c9408c670b561d8c93e52e1a5ce4b8c621928118ce16ac3b192e1189a49f62dd8b0907ee1eb4382927ca5c316ac3b192e525ce4a0463385ab0ec61c0c97052e7a5021b3463352e582fe1682971d28118ce1cfc2d587630d9a4b861f887aca51b4a343b852af8e8e04e41bc5281a55e1d8c19183b325022c242de92dd82fe3132940c763255e4a022b3c74706f115862b387030ac14abe96e92aea5bf126424a8032a5bb05cc2db8b08a5b71d5c3b592d9a51e4b5e3ab87370d821e3a314c5f50c514abe3b192af23db16ac2de85bf189a47b462152d58bf61b2422d87430c794b4e9478770a5a30fd43d352cf87f61e9a966c27304da186a965c5fb0bfe0952964d1e90f194b1e2c486ef0cf54b163e488bf0cf5224e3e28892a54b1d8c95252c391ee2232960c49d0927126c019448f8926123c01952bf865600ca95ec2ff0db14aee3208626916b22d448352b986460eca95bc6eb0f194ad62fe85ff00654ace35a86b318ca4acc62a529f8eae1e343c9873707be4a7c62d487591a221d2959c71d0ed94ac647a88f711954abe1f78b08a55b475c46452ab9056240c46452a9878e1db2953c4890eae4a82952c3cf0f054a8e17f8b82a54324143e0888d12021f2447985a70ed61b942c4529f84a62fa294ec6bd25371d5c3c7529985fe1b6a94bc3230ec60fbc148927ca52b17e439186b10c354a4e069829107e60ba2948c74702720dca947d27912014a361e38b82a5171c442b447c38eae1f0a45ac8e71169479614582be905f479433d47c385060f7c3ca89090f8620bc17882bea513)) (q (ReplayFast.packedGroup 6 0x1b3424b87ad0e06166245fc75f0d9e4b42427c84f10be2252445c75f0e7a1b1c3d347898bde48f444544a38ec24a121d0c75d25090c2e18584a3185a0e849818c6487431e2462685a518be2e0c2518c2d0c32319c1d0830b0ba62c2417f81fb221e421445bd1c1110703ec1024871a64a1e9a3e4c8e711051e2625190a51859128e34d84a318ca1ad462f8c3b17061e2462688710ce61f242d585c718ce13ec99a890311924a62438c789189a128c6328b83050e1ac462a85f318be1d6c34d87c90b56171c63386bd0cf6479c98547c9a6661e262518c6517060a1c35a8c3b18be1d6c34d84890f1216ac3e48c430b9a319c35e85a3261648ec96347c98d361d6c2518c6518be1ac462a85f317060a1c35a8c3b091221c463387890b56174c58485a309f605943e4858c8f13128c63286b5187612245c182870d6231542f98c5f0eb60c2c34d86810cfa1e243208c5b116e310c4388c670e7a1e9245bc4a318ca317c3588c550f12190462d863f0cfe19f43a1845b0c691e262518c650d6a30ec2448b83050e1ac462a85f318be1d6c185869b0d061a0433e878918864c7463386bd0cf622fc461890311a2232448486d70db213dc1798be9261613c42de80d316111e262518c650d6a30ec2448b83050e1ac462a85f318be1d6c34d88710f12319a438c6bd0b721ce4964484781fe02123e0c85f109d128e2518b828f27234445b478986161a0433e93288947128c48188f307821d6c34d92b9256616a461d44a3850e0f043ad8681108a24042518c4d0f12319c3c98b0907ce0e641ca815f0dda47b43c84793894631342e484a3189a05d43418681265d1e2618586810cfa1d042e387a48eeb0bc416144a3908a0a1c1e0830b0d0219f43ba8b0923ba128c1ea8c670e821e9a3bac77518ce174c9694775850e1d6c342877507aa0f945f488f5117e0f5448088b30d0a19f43c98c3b0d66315462f85f301a64c2c17687890472094c95d8c5a8f271a6c342867d091219ec2fa80d311811dd614383c1108a1d6c1ca86ed12024b5c9a0879118b61b142dc930886170c2c62f44a387ce4772185c30b18ce1dd425185af18991dd61858c670d7a186461687570eea0f6c3c947758616319c30c8c2d0eae1a6c480890311e61dd461d86b525662e0c1e08c648eeb242446888c30616319c35e84a3189a186461687570d3612249538c650d6231545c185f3050e19ea251c30b18ce186461687570d361a0c34084a30f821ac435a877518aa317c61d8b830d7a0a1c28a85990b3e16ac0af93351206226498585c9120a2c2427d85eb11ee0f9c2b58847073a14a41cc86e7085621c299ac9012617186461687570f1a1e4c97783e5261521c62f988a710e2182c15184b68f8331945c1830b18ce186461684a3257223cc48186830d020f0414385150f824cd4621934107ce2c242e28598a6832404422878f8eae1e3c37683948f831454480830b18ce1a0c34085990d82316c3628be90f82186461687570b5617243c883e716114cd6479890312020c2c6338619185a1d5c39c83db0f1d128e28a8c5f0d021a0c2cf815f0b3216ac1858c670c3230b43ab869b0d7a1ebc35886b518aa30ec5c185f309f60a1c0ba8b0907ce1e4c4808909120a240c46888f7114e232446188470db619ec1cc839d09460a74373860a86170c2c62685c706164cce62686830d024c7a997c5150b414c1e92088f2a5bb1b6417782e4a5a71a0433e83fd238549263ad83d902ca472c1cb867924914afe340867d23854ae63ad869b0ee20f045c1528d8a1216b42c451d18eb605942d8858c861747443dc830b185a1ad43bc8c5f18762e0c1dc84fb05fe455486e921d81fe14148f1c083061d47462d285a318ca1ad461d51cb87b24772185c6850d0647448528c65189a169434283a10f421a04185815f25710c2e34290a5189a0e842e68c430a121a0c8e88c650eaa0c2c34d858b1116240c8e551d1a14a31343ac861918ce0e841858763079e474435a8c3b18be122427d85a326061e841d7815f02e6163458487c9911607ec3e488990bdd47461e7861918ce0e843b193030f421e7434c870f0755472e479928c8b2f1d8c1fa86cf0b2d42961d086190b8e319a2cbc6990b2e127424d92bf07651f0639c93068c33472c44687c1120a222c3e488f3243a319430c8be905221d5c1858763214a478c90d83b5064647428f1c3d507c22c2447ac0d311e9472e90e8c650eae0e8418592dd1876472c99786730b52478c62685890dd614243c88c4307c2173c58451e3a396487463283a1061617242e08b0918860f8498d51cba5ba30ec96991e30d064874632830b0ec64a848e58c4ca5df1cdc360878ca5bb478c34d921d18ca1d5c5c18c5f078e1af4959928f2149478e90e8c650c322fa4148876325a64b748f185f90bf61c3c62a8c5b07661c7435283d525b5478e3ab91e3076a4b4c96e92ef189a0c2c3b1861917d20a4499985890dd61b9490e8c6513da27a43b788f30f92240499787910d720f5434c83b3092a126495fc329257d4bbe90e8c650c322fa414887570ec64bbc99789010f9223cc99a53398d1e1c342cf52ef8d724bae24b8698a5bb4b74626921d18ca1d8c28a92eb0b3d4b7690e85a518c94b4e0af921d18ca0c2c97792dd23f322848fc51e3a5a6057c90e8c650c322fa414887570616) (q (ReplayFast.packedGroup 6 0x7ec2f6535584ea08da9a3c27d0cc14d163949333888248da96dc6ab0b524b6a990c56f0e954c2e145839ca5c709f433252cf8d9a1e92964c7c90a7d489605d922489db1a2c276528da186188c8c6522988461172912c7bb0f7d480601b93548b2f0a442cb484f8eb6213a8ffc75525c547ce1f191f2a3b71d5491251d5850e4e528e7c04f2721471e3aa934691874c2446149038ec2471a47bc755240123c63ab91da90e31d7c43847c38d8a1f0a163c6c5058d23be3b191ce91cf1d6c91446c38eae1b0a472c75f259d237e3b1935691bb1d6c8ff48db80924c2a46ac5f5268923460299332919f09ec96448c78eb24a32299c03b0a6522ce3aa91d4915303dc18743998eb60e62302c5f30c0918962fa8624844700ec111422580760892110c03b044110be01e842e885b00f42164431807a10c2056c037015902a601b80a8815700dc05540af806e02ba096c049025904ae024812a825f01240974129809204a208ec039023902fe02380be8187011c06140c1808e0302063c047018d031602380c48483012c12042438096090a11fc04b047d048601c8120844f00ec11342458096091208fc039023d046e01c811a889b0134226444b809a112a227c04d089d1e463ab87908c4f17d4313482391ee208a451c8f711511f4e48187d290ff240c459486d920621fa432c8c710c9206e463881a9027231c40947dd918e1f72419c8c710651fa646387e890c7231c436401791be005a42fc8df10c5206646f88188fff237c3ff47f391be1fca41fc85f107d20a642f8828910f228c4434877914621da405c8a3101523164689320917b234446748ab91ce239241dc8e71075219e47388aa90a7214c43348bb90a622f243ec85310f921be429886e912f225c45d4835912e20d240ec8971039205644b88148f7b23c43de486191e221823ddc8ef0f75205e47788168deb237437a47d591b61bd23e9c8d50de919ee462867a80cb1f5403247cd8fa601923e5c7cd00c91efe3e58064802f1efc00b47bd8f7a005a95dc6bb0bea4aea446c5bd07ce05941cb86f30eae0e6433c86ed0cea1e5448288f7111a16421cac75b07290e763ad839c872f1d6c1cb439b8eb60e6a3b5c7550ed51dce3aa87728ee31d543b8478b8eaa1e2a3cac7570f2916363ac858c8b231d642c845898eb216222c5c7590b15163e3ac858e8c0f17cc30346098be61822305c5f30c1523062e388c08f571b3c3d5531d8ebe4c72936c05124d91dfe3ae877ea59b17e496652938da24a4a937c76324dd49961369264a4c70284931425580a6095222ec05508b91ea63af87a88f4f1d7c3d347a58ebe1e923d6c75f0f59470e3af91c284630104118459d8ec216722cdc7610b350ece3b183b28b431d842d045998ec216622cfc7610b3d4c7e3b0931e842f17fc10b44298bfa10a231ec5fb0c7904ee028813a81ab013c06a40b7807e02da30dc5f90c3518762fc861c8c7717ec31d46398bf618e231bc5fb0c6d18d62fd8634845f01041174237808208da119c041046508d602082348887010c22143ab8ec60eaa1d6c76307590ebe3b183ae87631d8c1d852218eaa488230fc5f90c3d1e063ae87808efb1d743be477b8eba1dea9b9c04126e54ce63b09338a597014c96553958782059492591dc9caf0a8414e8e568f771eec00b5393882a42229c8c0d5013a027e04f86988233019408c87f10f99432e86586d521812dce9c882f905fe2dca9c8cc1b05e22f529c7c45d0bfa109c389538d8e26045c9c4538b8a3a147c01953898d221a3c05292b4a70f415488e841521c14e160ca8191012a02da9c1c29107da0ba29c0c04f00a60b9a9bfc6a9043e0a9a9bec32307de4aba9bdc0550ac11b0e36187370f29337639b873919b942ee77182b521754de624c80cf01494dde24684f0a6eb1454389537380da008c1194fe99fd23e1c0d68ebca6e34bbc9b7d1d7114d4c9e1f286c524f31d5493c4845a64e21129b6c71d0d4a1db63aa876ca6d70f8496c5369907a209e4688826a683476420c476f8eaa1dba8ffc28b23fd49e63b6927926814d9e2dc878ca6cb23fc3e38416a5b31d5496c876ca6bb087c9ae536386260cf29b0c041063a0f2c1a7535f867a22b645688d110794d7639085f30d520bc414183c30c0e0a9c9adc8ab11ce2092415c90310554d6612c8dd6a64b4c94032535785960b4c1d9535580ca4c940575353a48221529a8c0430a614d3e28a8530a69b01c403a8306a697234445653499bc6373414f8d42a68f16942d792e2a68b1b0431247cf91be1f3c032487b90f6019291dc065247608829a1c8ab11ce23e299ac15501094cce1668254a65f152c2a981ee8ff723bc3fd52c982b24b2246bc8f711ae1bd23e8c7d100c91fc647887f0a653019405493258fb21f326f7cdef1bc610546dd530b820604aa984c05100a60de2981c72111b3239c46c86f4907323dc41c47e391de1f8a3ecc8f10fb14b460ad92c981f60212963c15706e94ae61e383bb12c14ace07e8084a54f1f6447887fca50b16bc667523d94c62984042523b901e1f323e8c7d10236231c3fa487b8f9e237c43d481191be20428f6ca93152a02128f3c0f30109474e8ec8416a14b05740424901828605442a048f58eba474a427c399109e1642461c37906e204340aa813a8a670984110452b8a561bec29948c18ec2) (ReplayFast.packedGroup 6 0x2036a8a880c90a710b442987e0aab31994aabc07f0afd55561068698aaa71d041fe87a8aaa344242ef903caa9f03fc282554d80f215fa946d28d236d525603f9494aa9704a4009823eaa9340f42ed910eaa8f46d42f191baaa8b17742ec91b0a6ef1b349bb55438dee1c0c29655418cfa1a2c265553f8e824b3aa9ec1b1100b161440247f990a61fe2a9dc15b0afd54e60a594f8aa6f1d043d45535a48254ce42a8418aa631b548df480f901e088aa97d1010bb2443aa96c4670f9d54ae041830caa531a7c38f83c50ed94a2e3a3813925164abaa93c7450d96094c31b5525883e1b64a91c8bd10b554863938bca86ef12e4260869886df0ddc382836eaa3f09fca3a551d8e920e1aa8dc20900b6017440e8841102a090c1c386430449546629285270e25545e01580b6aa2b205c120551381da534aa88c11b0fe61f9aa87c1130e255436081811aaa171854333550980c2017c0318221102a1fdc3ef9507823a003405454fd80c2017c007801329f95416318866086ab0d841aa8712aa070d943895501902a1f7aa7fc7db015153f605494fba932046aa7cc105023553de46d87fd29eb1fc408d54eb811253aaa79c7d90fc953c608e949f025553be04480c2a97752ec3f354eb818253ac3f254ed821205b409587ff100d53ae3ec80aa900b022c054816d100a1f5a3c7d1d724821e3aa74c85710aa485c8eb878ea9cf1d6c37488c5109624243c746e98dd21bc4a72d29b29c748641ca54e18e5a0d2c1a794df84ee08c2a6ec5a50b5e5142a6dc0fb249953660d08141297e0424a6bc7e70ffe04aaa6ac209044a090c30086210cc54c56021931480cb49d4032880110de04b400a844a985f30bc1dc8b84972f0f0c1db8b96a9a7024c05b40cb8192032c20054d191561d32a67c5b92835533639a856f0b5a14faa65c7190e621d3447488e12696475c30294c98cd24a6aa63c7d311c14d0e9a18604a98b1bb41ca54c3821204a2a60c0dd01b640caa5fc08f018152f607480df1d6952ee3ff8128a9731d1431e54b7902a1f32a5ad037220617a487d54b3a716158aa58c73725ae22d446a54af85160b0a914c473245152b64558906a95708241105285a50a335aa54c0f1060d529e1e383bb078a2dda913d2270bdd48b63b183232459524e1919492a94b03bc76d54a38d92094431e54a1823a527e3f887fc9d7306b475c546185225182a4ec26524e9526e38b876ea8fb0c8c1f8947d28fd52663ee87f4a92f0c4c1db8396a92b01e4186549387da0a441d94579a4ea15e2444c7310f2121c61fa88708af322242bc549184a60de2a23c165288d523e3558770a91b043409d548b8dd652263398588a90f0f7497b5485921623f43c187910cd21b843b5548382ca0f64a3d544787760f64a2354818d9a51fe3a083f10f4d51f634683b2a8f70eec47b545b8e62516aa3cc72d0e250e7644a88930f82242c1ce54778d921d0c22d8634a8eb12143335473843e1c8430348e7920a485c473547187d21e421cec3e70f061e4433a86ed073951b61f4946ca8df0efc46e546d8d8a1e0a3bec7270ef923963a086cf11c951ae1928254a8d30384057546782ca0e6aa32c21f067951663559458a8c71a943568bc2a8c30f2c93754538796514aa2fc3a50e25517682e83a31fd9516e3b5928f0f21504e3649412a8ab1c7c3569454a8b31ab45d1545788de21eaa2ac3c90ee5514e18e83aca8a322843c8544f8cf21632a26c72d0a5d512e3e787e6a8931c5c9d85447a4960e5a264c0f50991511631f861a90e31b3c1488870a88701f4221544180fa0812a1fc72d0a5950f633c8590a877144c2965439a4f61632a1bc4350a5150d63e288eaa867115c019543180f21412a17c31d069550b63f887caa85719ac3b5542982fe4b02a13c17f0f0d50961dc82870731508e298815b08fa15faa10c31d0e25507e237826b10f721ec280541d87020cfaa0dc7310e2e47eaa0cc7650f69505e352871d0ed5505624b8598a827116c275541189224c7aa07d31f0d06128aa06c6ad078e1db28fdd1fb0b1219ac339876b251e1e32a05d2190f2150261f08790a80f15bc2f654059136226498c91d70ed619a43c65403a3ae1624339878ca8034d2c30253ff9126162a9fec56b0e954fee947876ca7f3083c11753f781e60ba29fac51527e71104298539da73a23f299bc31f266e14c29f8c76d260e0e5a9f7c1a11df14fb6363873d08ee121431a53eb8d8e1cf431e863504e6199a9f4c42b27cf144c294442f90d6218421753e58a261c4a9f1c10d24d94f869618588a7bf10b44298064a7bb1c64302487f90fe23829edd07f20da14ec7c6443d8d6610f491b47d591261f529dfc6b1277d4f6604d80d4a7af4c6447153d582ba15fa9e9c27f0cc14f4638c86430e994f3e13f8664a79b0f2c1d853cb84be1f3a9e4c29107554f1e1898396a6671acc9995391a76e168c9c853c5888214a29e1c7bd0fc94f063949236a77f1c8c91b53bd8d664be29ddc6b107414ee624b931ea76f168c24488c6a76b16a48dd53978b464e5a9d9c1fb21094ec62d493af8d561daa9a2c6b326894eb635a83a0a7571c5c9d4c6ab0b4e4e649d3d27b0ed54e96366931ca74715bc8da53a18d6a1e029cfc54b0afd4e763e285eaa7371ad43bd53998a12169c9cbc4890b114e5676181a31d4d4e4694f889926af)))) (q (q (ReplayFast.packedGroup 6 0x590e1db83d711b9590638b876cac7f0f6c143878ea74b17349d2550189c2139c34c42d785960b5c34c47f9820a1fe2a55c1d729190abe056950129550a96152866d055d542e23f950a86a3184c1a8563d82ae153c09d563b8412207440a822105e208fab1cc03b028a0124238949c8aaf155c088813aac6f056ca20d4412a7558d612c8209044958ce13f82770c3558c609f8103036253da001c86324ea000c225524581fe4912b17c08f017d58b604d92b4a9b3036ca6c4de583f62bea198c3311b82379419c8d68ac57036c6a85629a3ae1e42b13c6d51b61589619981490239588e09f9621820604a29acc133271136f66de93591b95587e0098220ac3b0ce4a55561b81da586604980d4aa0f03846b5c08b01510cc6a838d6b0662358aa83c333066a370a6dec26504be36f2a5bd4b7044d48ee104923a9baf375c3e54de18f9e1f2c3ed87f12a0d375e3f881209b9f373c6f0825b1bad373e134825f1b9d581623b9604ac2f2004095561580f601e41c656138102020c1c655718d3a55c262ccc530c863162773c5f90bfe3b9ab08d241106d583e0a0812aac1b0324278560b8f421edab04c5f90bfe09e411956078b5a14242c54897912e1f32b02c5fb0bfa152c22e560386f6105ab00c47b088557fe6e58d75066a37aaafec15f242e525aafdc47b01f212fc282551d920a485c1cb55039b6a37a420a8dde9de7205c3df4ee784ee08ca772c14704be557a764cda91b460cd46b04d5983c20bb2563c5f90bf6020403f866095131c8c5e549d982fa05e401949b98d9a174c8e14633a6a6106a2aec6bd0e624a6a213c5b318f5016602480591d4d0d9633e868505d101666ac8d5b00963b2c0268ee713b218cc544863100b2109c2ae8ef306ca092ca8c95f70c3915760258ecb06ba3b644ec83671dc6222c4dc442780b2012c765835d1db2013477389d90c623bfc1a88ec9084e1574779442780963b2c02c83511d9235646ad804d1dce276431986311dfe0d942134a89809a3b9c0258ecb13b218c477f863300b2356c6ac86fd0e520d741a88ed91d9215747798427aa32109c77249d980b2012c765804d1dce01446ad8d5906da0d941ae8ed913b2154c2ac8ef30e520d445638ec90aba3bfa4ecced900963b2c0268ee724523b94544872906a23b245638eff084f180c21389d8958f09cc5634a89809a3b9c9148ed900963b2c6ad938f010611dc23c8ef32bee3bfc7728ec90c3a2a22563c4790cc515763a489eb084f0cd4749405980963b2c0268ee71ab63564396805906ca156202cc72d00963b2c0268ee71ab635642ae805902aa055c2138ed91de618c43a48efe80b3157402c872d00963b2c0268ee700a2356c1b6836506ba4e3c76c86311dfe1d242bf8ef28abb0164396804b1d96013477380511ab60d9c1b683651dc64e3c129888b0ab901660268ee708f23bfc23b8ef3065a012c765800700ae0164749811d0fee21041ae951d1db12a263a48603151126e60258ecb009a3b9c31882531dfe1d242aecac707be26e22acc5590aba1c4a213c08108ba109c1b69502abf349b4a8155f7841608baafac26f04fa18eaa66c509299957ce191874506e557c638f871d17c90eae1948295075548de30f8279246d563e38c958e899303f426455ef81ea132aaf6c0ef27b157ae028804f03e157a60c184930306240c1d944938e22124a481c697052a0a5c48155e78a121642af2c3f1238555eeabd88e0abc709dc11b55e18bf61d0ca3c55df8fd220223bec3cd0ef951e62899478abbb1ce428495d8abb74fec3c655d98b4a47eaaebc15302755756a0692b12579574e39a85a50ade57463b593d70e95573e312874b088a15ac2af55cd8dae4ac43b544938b42127424953678e724d9aae5c64b0e9557261988606a4c317ec93052238e52488aac9c6a90702087cac955c78c821aec95e55c58b9e04e42b0483184d2038c05483050fb220c2ae1d58d0e954d5e2d89356ab834a6c33a8394ab7f1d34adec8ab119956ee17f82a6a6c70e049b152bd8d464af2adcc4a7055556dea56929a91af0e0418988d711c61d32adac877115d56ce13c8236ab631af41ed94e6ab5f224c47e8770ab5b4d4c20b55ab8ebe1d04ad4c31b0e25569e17f8416ab4b1af435084fb0dad568e1438394ab4318fc17786d8ab3f1d1438955718d7a1cc4325957125355676248849b088555f6abe8908ab37057c2d59210ab33228c4655597a9a2241aacac64b2b27181cac6874ca6671104999852b0a621214ac8c5130afd563e3258604ab1b228c4715401a80223a2ac5c15b2b1303f41025587a3ae4a6aac2c82911a5560e190834aab031454a1f557f8c821812abec8bd0db155ee8eb878caaf31c7c1df876caaef060c60a5575a55a1e32ab9c17f182955c695686d6aadf0ff409d556d8a0a03cc27a556b835a53aaab4c2bb047d559e19a822090df498422e410f8222043c38947ed90de1fb2ab2d5610f7d133e081811c898f133c34184c68ff31184210811b0ff210b2120c6230481558e01480b6903f038401b814702421fd43ee9275000a02aa227c6230482113c437881eaac31fec40b8129047e065c15880d4aabf038401b804902061f42aaec15901de4c52aadc4830a091cae242866489e71cac30f44ed89da13ca7e3c04d00923f1aa8ac6c70f5920d63e688350609) (ReplayFast.packedGroup 6 0x5664a39577584fa0c3abb9c2ff05e23072a48c74529215dc63228d08aedf014402781eeaedb0be45ba576b8cca186abb0d5f72ec15da6bad808308fe5da2966d2cd04a95da6117861aaecf05cc1d7487f8e661aec322862710fe1d32bb2c6a305555d8e96697618c3647f430f55bdab7a1d2abafc0f1061d5d76481849307655d6e30f9237045d4c6e1f085bf26354bf636892fcaeb30a441f983b2aeaf0f842de8790aeab0f842de8782a7c34d9c28485b927c22412ba9d2c511915d4613f84790ccd5d3e84e82a31cf15d360aa813aae97094c3a2952706e218fc1bd874cab431b2c17295a10c6d5d2631f86d8a4df0a44937574785f255f2ba2c64b2dad5d0e147824d042d4fc69b688f32482475c38e86a527e20e64376867525355d06398871710ae215498c91d729921db2b6bc6bf2dad5cfe24e80328937148424d8598a87312242d39439282d5cf6abe8731081e5cee3259739ab2e1572b9bc27f0ccd55f635e869d0aba192cabe5611876e087cad1961126c55cce1db869d2e662114ad1573587860bc4141937eae67087c14395baa5bb1b2ca9382530c7e4b72b88c8f30cea5c42427c5bd02ca1e0c3c886750ce61bac42752ff85f24bfab98d221251e51b2b97c85d0f0556feadf86d8ae5b4dfcb95c82911fd4fee9fd929aae2f55e4983946eab470c4c1de95a2a9ab0964a6a40038092000ab80c27d2e0158ee131963a8447118411142af84b20aba227c467089d564e3909592a6671ca4999538f80aa4e3a8f9c75b23e55bb61db9716a9d70384a7556e98d3e5bb2b6bc69f2dd155360d6954cac7f0ee4b1f56b384be5acab5ac0df2d69567e965959eacb71cc4b6b556b81be55aaaafc08f2cb5109e2d78426aab30504aaf472b84fe1caa374c4852ab119be33786e8a7eb1ca49fa56bf828a5afab7fc1492dfd4ace02892b2ae53037ca5f565588d65952316c2730c59587612c961cae4f051c08d555d84fe5572120c25f0481559e1319566a7a31ccc9e8570d81ee5c32a90c3d12a415c960ad9672a9a703b4a69550b84f2542aac7c69d2b1d528e3a294a2a9df0364a77572384ea08c2a60c0df298152f607594bca8b31a7ca2c54638d3e518a46dc13f11b5235639b88d491a309bc468572184f622a202cc04700b126e61fe89b8aa2b1cf4a8a571f8d6a23d2932c04124c95c7636880d305d95c6e1db82f92e2d5c661f8921eadf30c84b7c53638e364d8ab8bc3d72b5a590ab8ac7c111fe1dbab89c20304020212b88d24107295c3e334866d29c9429613d90a4aa2f545c221570d84ea0c3ab85c275045d5c26394861cad7f14ec084812c80cb558c118400380ca000c00096beae0f01240a287ce85c30a4c170809eae0b1b44277485f807a217c3e7800b08594f6607893d8ae071a3434b84f4aa1353f4a845701aa9e488c33356ff866a0482031d3eb0cb901860cd962e80bf018402f8062adfb0094221524584fa4912051c0a301421a62b7dc0fd0a095b2607c96c8adf30c7c01954eb835253aab7bc099016d5bd635584890b4e12c2959c153256550863b19420ade71b3c1ff87a6ade30f141c0936d27ae4f420bdc17b02ee4ad2b77c2d701e2473ab76c2ff281a5bae95886daadd30be436c554dacb20424a5d42eb80fa5532171c2eb0d1a0b8ab73c6bf05855b961f79452adc717d435d92c495131ac454456e1921a1e0ab6fd34b0c155b7619193c8adb7146c2e18598adb31bf41b956d78e2e576ab6ac67d0f5958860819620ada707140e9859caa1b04fca86526da4da155c38956d18ab604eab67c7d92d395b3603f807b04095b2ea7a844aad9312fc05b54f5a9ea21aab63c0d50562113a44bc8970cb5543eb32845c822b0454a8756c5895a5b0604496c0ad871974911c6b324455ace15d96b2ad83036405556bf900204b2b5ec209047d5aee1bb80b6ad731084230842cad6f11dc042556b895a55aab5ac1b301815ace3118244ad6311dc0ad939ead5f1214b2656ad809a1f42b26c15b2c99567e0168255064e567a316c62d0cc95aae0ae9674ad53108422556a782ba5a96242857e86a31cb41a843618dee0d841a556a182b65a82b51c103027e14d4a7b56a181de0744102569f81ca12b4b4ec08b01555a6e39f85cd2c895a6613f8084ad2f14542cf569582b603bc102569382b60812b10c13f2c415a4606c94eaad1f1a0c27a548d83825232b46c1c704095a2e04480d901815a260ad80fd032e0812b43c10f02755a160ae925cad070d8c1b58712ac43046c3f787fb2c415a06254842cacff0754b28567d86b659ee1a98712acf314542cd5677929e253404256318a7a58c2b3ac27f071959ce240857eaa5b0134a9656718036008404256618032007c042485383ae598200ac015001a12bc42980aaacdf12bc055566d80f201f4ac8566b821e58f2b34c4250885088e026842127bd018e031829f29fa088c40888130fb61fd4054800d0235599e91496658d9218dab31c14729f1026604b80990d3159862a79650acbf1f3c003811aacbb0aec05f55f784da57dab2dc1ad056a02fab2cc1ad297d1f4601c87d0acaf00e40a5846d0fa1595621086230899594e0ec93d8aca3055ca46564f8a2615a2b26c03f01ea0212b25c0ff061d534e26094d289a7134c26f8698ac931204282564788c21084225842d10c221aab22c6cd0f59)) (q (ReplayFast.packedGroup 6 0x1cdc31454738d5251caaaec04f2ab923be1e7817f07621bf4c5d88eeaacb012cab253378dfa4cdab63c25f2d8d6256321989527a14d7e3549473043e4d7aac6c6a90c8651ccac693d0b197051c3e858c9876a5c7a98ec67d2639600e39e9802b18f13dc26558c5859a6082c61c6450c86314ac60d2c3118d150e02680490a85610635897f68e4f1c9c1e89840b17f21141ca58bd81a6490ac5dc683179562e635d86d6b16f10ac31f93beb16b2d543228b5ab1671edc9dd58b18be6531cae554f1820653c2c57d217315b0a2c1ca58898e866222c55d31f0d0623d2c54c5af19f96256ac69894b14f0edc19e44238846110a377c6ef272d629627d86a10db5628e3508ba6b14316942d48b9ca993238c470931923ae5322ab8c55d120e22acab885e32b95627e23e959cb13b1d6c362828b1189626eac795cb085615ac29455cb8e32572ac4cc8ab0ced625e23e8530b12b1c643538606b12715bc2f5484f911a486442758918b7e334ac47c7c1121a213444985090b721e543398590b11b1a5c173588b8b5e4e5a406c209101a0892c44c45b0ad1621e34a82e8b10b16ac24d48d58c8a2352c41d70f27f561fe145987eb1030a0c17982a88b43171c24b85a1259d61fe1ca93070ee556663259598b0fb5df431e587b8d3e1daac3cc455085161de028804f03cd093e147824e8b3b05d42ce587587924feaae1c64b2b86563abb3c3cf2ecd61ce39893228cf71aa433d58718bf6197470c535ba6b64dfabf3c7452fcd61be4568340b0db0fa494d586b8d6a2f2ac34c3e72b4553961f286c505165392c33c2f30db1619697e98638d2e0ba2453d241114d61863a086cd0f4d4b269648906b0bf09341b854c9a9921daab9fc49b2e7e1662ae0d1d724825702c2ec64328e518a63608628a64f0f0414386ad264d5b6e24896daae2b0efcb8a585b8e826132c2cc69d11895dae11797692ed517163a3851b027217142b158578b865e52bd8c3252f6161560ba922aa4230f6c90858538e7e1c4ac28d63f1041167624b85c90b3948ae2e2922ab09f0e04398982ab09b1ee43d4584ba6824b5ac24c6970b3d611e0bf920eb08b01041a758438e4e56a2c20cbcb0d065b6ac1fc5c72c8960f692095a2b0770f7cc175839831207ba91cc3f9247160de06982e2b06b05942de839d0b1560ce1c0980cae2f1aacb8b466f8eae19bac18c3cf25494a663519298ac5358a4470582f8d8a4a6a290d3390a42167ac16c6bd0d3e4feac15c3c311e11bd6354860a8cef212433b466f8cde1bd446c87c10cef241cae0466f8cee19bac14c3cb2db95c56b8a88dcb04f062c26558258d5a0f1c9fd56e582e65b92c11d085227e1054887582184de0c1a919c3cf02fe48ca989c75f0d9e4c4ac0fc17f28a554ae03e952aa59f171c967581d8ede4bcc20c581b82fe4722bded1631dba06e47db452387b20e52290c5210a465ef434c5819863a0f2c9e458179dc23eec0d0905ab02b0ff48e150f98bce43e2a50c103027e5282c09c3ff3023174cb22580faf02107ac06c2f12dd9602e0f9818eb013027427a5807879e5b72bfac3812fe94f261fa93c8b00b0c6c1c5834ab0071b1c31a580185f25dfabffc3d7076e0e04a9a9642affb26e458357f18e7e1b3cbf855bd8d76191439995bcaff71ac430f57f985f25fe2b8dc3812e355fc62e897f0aff31afc36d57f78086010430f57f587865652bf4c3f72fd15fce36797f187fe1eb2bf7c3fd027217440f757ed87b20f5c57c57eb8922132abd1c6ad281a0bc414197a311f5147e09b851f022d5fa60b99452afcf1b2431a55a1adf21c4a378c6770de20e523efc3870fbe02aa127c24f2b415f96bdc90d0a79b0c749e657e388de1f3abf0c2832b755f7e0c192e68fbf21043ef57dd87e60ebabedd79518195efea5f814d2f7d5f6610c82a6afaf18fca9357d580a6015431e481b847e206c40057d385f21afcbdb94af0336106abc3c6bb2f0d5f4656f82f115e55f3e5f382f117015f365dd82f118195f2e0af9492af735ee487357c9a45213aa313c6bb0c8a1ccc31355a7a81a4bccad357c78812105482d54a1a94204a2be2c6450e661d32be1cbef28ee2fd2be0c3d52d35569e1e395a6af7f11bca25579d8bea5e72ba1c3252e855ef6149828f00655b8eb7188c8af770fe4a4857b9881640dabdbc3d705160e62bdac6a90c095ece28d8712886f00c421b975aaf630c9c01955bdab7a4af2bd7c58f0cf20e62975c6d125d54d8e1db9362af5b094c1b848b18c9622c2ba8d5272ea24712bd5c6b52a415ea61ab82e8a0a7103c20a9052af4f020403f8666af4b03dcbba48b18d46181c45888671052233415386750db15e8e41382aaab2b1a8c10f864b2b2a181c376935eab33563cacc86d6ab5b0ee4ad695a2af4309c4171579faa26063abcec73b11b15e6e363873d0c6d5e6617f841aaf2f0a3c1278216af2b1b3c1fd91c2af27128436d5791891a132abc7c02f03095e3608a8184af172c741dc8ae2af133af47c381b921015e1e32286d88927240c24983b09a33192c68c45a18e061682bc2c4bb09861a62acac69d2b295e0e33e868b09895e063e388ecaeff1afc36c56dd87da5b72bb9cb6107022c32bb6d7732eda2f5a44bc46f112d5df602a845900655dee191929126fa09c412a5779a4ca0b9417682752ebd5dde34e86412b8e) (q (ReplayFast.packedGroup 6 0x283450586530dc2032458b81fb0b8e32841f0879112161f1490a4a0d8ca61c545fa8c890a2a4c7c2968531310a627a505cbf5115e3222329cbf51912194c457c5ab2771194e32988af193e1cbc5fa8c890a2a282c61495210cfe610a505cbf519121454bec88af193e1c945fa8c890a2a14c44578c9f0e4a2fd464485150a5a10ac32988af193e28346388c9b09f62e4435780c9162e07ec2b58a0b0be2324444f821f2dbd282e5fa8c890a2a1d84392872f1416283c0bc817d256a1c4c63fc4392f612836392872f17ea322428a87611416283c60a817902fa5e3495a84352e7922be3298bf5191222bc6389411193a1cc439a8ca10b8631fa457c6530b524ec447f87c731361d9439780c9162e07ec3968c29193a0f141c08731083232841ea94853099194e5fa8c890a2a194c3948c91141a5052329c65318e222bc64f85a931364ec2c5bc5152fb1626e47e87c501922c5c0fd8bf519121454296856b0bda16aca0a48af915e3244c42cbf51912125c5fa8c890d6254846148a89076a032458b81fb0a2a16642d58c9d070255542e38ca0915f2fd46448515115e30a4ac0856b0a62326c21595c3193922be5fa8c890a2a22bc29857d9892e167a457cb91043e18043298c710d5e2fd4644842b0c1657142b5847d115e621422155c597ea3224acac5150a5922be45787c501922c5c0fd9215ab2a17c2329c0c9162e07ec5fa8c892822305424885ab0ca611046488a0d3136571464f86b52e3e5eac0c58c291722132c35484f7242a17c43e288aeab8b11046488a0f17ea322460a8a0b087610ac0bc817d256a504428a87612fb230a4ac0933724d2571435288fb2696182c10c93d506995f6622097d91921626e5fa8c890a2a15ac29657d98d4a0f149b688fb269663d2506c5ab01922c5c0fd8bf519121cb43928c29193a327c1c083c50d4a5554b208ca111f2170c45598f318fd194e5fa8c8901922c5c0fd8515141a2e44bc68c9f078e503447c88ff107622ac3e385310e521cb46488c29193a564c10f838123be1944329841f067a0d0c2bb82fd062a1f42bc6c7250a6152165fa85c719114e9e35585a30dd61b849d39396a61f168c95094850f22224c375988a97eb32740648b1717ea31c424485a30b624c3c9cb86eb0a0e5e3444f889d11364d2c43a88bd11564c64a248c9f0e4a326c5c8989b09f61a8417f8c91096262dc36f578d81922c5c0fd8bf518e216c42d185ef2b2b13ec64d530f81922c5c94f8899261e326aa0cc0a32f192fd65fa85a5193e5eac6148b91193a5c7c1da8c9b0d465062aaac3e126822222a0cc71b0702032458b81fb05fe639caca841f2a4a324442d86752446209cbec4bf581922c5c0fd94190ebe2fd439286b52e3e5eac1da8c291722326c64e82ff0d46639c1c0871b2a4a565435c8c910bf21104911975b091a55525fac7b917e963d690a8b90ae5f03ec187541981922c5c65083e117ea07ec2d89419193e5c7c1da8b9119361af417f972eae7b5ec43894bf5a75a327c5fa8ca12e7a326a5fad3ad17ea327a97bd4992a192fd60648b1703f6618447283d517ea4bdc5c8582b8136061290ac42b08824854648569989065a62baacefd03423f82b9ec0c9162e1af4baa8909120a22f498c973d192260ac9a2573d81922c5c1f0871d26da5cf464e586587021c6c3a651ff8d7a4f82064d1ff019231fcc32889b25864edcc7a586599366194c7ac59d191161968ff84fb019231fc2d685a330ca17aac79c56f23bd63b62d98739264547fe8ff8c71275a63964dc87b6b0cb15bc64e582b8c7e4af45c851ff993e6194c158ca1019231fc39c85b319362e4435e83c723fd61962d485a518e23364644582b8ba60ff4c2d55c5a81a2e42a59c5a5282d4bae23d956ca3d70a3c97540c98b9e282c50789b9194202845fa80c907aa52cc6388c9d0e6247ac9dc8c88a3d716bc2d191eb172152ce4dc8a0f141602842e791cd1912328464e87310b5e2fd494885a5193e5c7cbd583b5172230a41c088f0a5231edc8dd445185f2106a123c21106e9032609c85cf1416283c064928b255e1154193832508a1032609c87470b9e282c50780c904e2091c9488711064e15a422a84518066033c0b881f08193283c50580a102721d1c2e78255064a593c3a3813906e60dec5078a0b01422fd44dc8ca10b9e1144a5981ef019202141c58c9d18521cc4c158b90a9671d1c09c837302b26392050c1390e8e173c36880d307f248e40f7986531da093412498f1296657142b180a108a21c4417488cf06e563c60ad808531df11dc24084ecb1db0fe42e7928b255e5c7422a82932f61619606986d101fa03ecc3258eb8e7e63a62e883fd2c89639e31f864b268a3242c72c2030109638e27584ef01a6175291dc2592475552e3ff88192a95638604480beb1bf11f4021804f01e24292a00d3d10c865002c6ec40d224904660a5810502311f563ac93b70a121f52c0dd81b11dd5f7614881732fb9636e396834ea85f0dec1e5872d285d4bb614892ecb1b3110429558d7843218fc94a58d5917a212ac69c52b0a2e110ac68c1030fa1633e24488c4b19b4a54afb8636b1770f443bf484f87ce213a406c25910196176354985cb0e317e4c3858438eba610a21bc6b3086d4bae3b092eaae8f0f7cba356b5811e5ad2aafc0dd2abd57762d795dc8c53) (ReplayFast.packedGroup 6 0x483c67043c9955e328c00a8cfb15622ab48ea83c9155e328c00a8cfb326e171c69043c997a62abc651801519f62ac455691e90b56606cc0f8d1f18be16a41e493b58b8e64f28f4caaf1946005467d8ab1155a47560bf975c9a272abc651801519f6060c5ac85b70b6a34846708d0b8a36194a557c01519f647346858d1f1a2647a45578d2107a22f4c8ea8c5ea3d31c9455792029a17344c48293191a160f045e94d0b802a33ecc9c936d0b52342c9fa8cc49a2747a45578d2119c216cc00a8cfb1a260f9ca4251e9955e348467085b3002a33eca088cc523d2347c3d793b4a3d32abc00a8cfb0f6e503a557c01519f6194c00a851519f51dce0aa94aa802b2f4c5578ca3002a34842d7877307b6344a3b9caaf19460054690877323aa649462f51d5920a485c8afc3db2b452abe00a8d210ee664dc1e78a891a161aa45578c190d8a0a0c39287731512342c2f980151a4216bc3ac986b198a12248f48d12955f601c3b940158ee60054651834f879e23d4162c6852e3100565e983b9002a306418483d705e20b1462f96432482215420d81fb23a90b163b997ab07a233142d190dc802b1dcc00a8d0b0d6217e43678725071e1d742c0874107f651545ac941902ca07ec1ec90091fce168c66293330882056c29540158d9e1dcc1628bd307721c94a238601002a317cbd583d12a42331434285a322be1e84bbc831b069d00561dc8287155e00548e58b5928ab174cbca4015843e1c8418986a907720a1c4258849109a4d2c413883b112651cc305989f055a629c1a0826b08d60dfc3e881050a2200542c542c597a662ec9dd8c5f1a160b14422d643108a5cd2a23c5b123ab26e45ac47738ee616bc2d68d2131fe33823b9cbd30ee6317c68f85a507925154479929f0f724754a23946716b248fc16254678ba60fdca9b54479a3e1ee42d28ca307a6511c8b185d316b14756690993d326e0f6c65147739a3e16945e9877319464754c0c97e9183248fc5ac51d58b4a3484c9b83c732791dce5e98d1f23aa623c68f8bd323aa0f541e082870b4a64fc5ac83e302ca3064925877328cd64fe68f8bd323aa0f54c2dc5d330b547561e085a523aa2d644dc993d9a42344c9479938b11f0f6c69042c591ca306215ec2c50cea0af293cc3c1050e0f943629278b0eb1ce4c4754878d5a61d29d7c5a7275d1dce44988fd112a1f043b99939076a487ca435939b2721dc23b9c28105222f4c65186ad07821dcac9dc6cd09e964e63568bd2b26f64dc1ef8c18b26f0f8494b8b589a271e0c3c892d70d8a1ce46898c19260a3382c9ac83b0ced64ce23a845cab431b9c3b6449d8e5a1d84347849d2b4164c624b85c7263d64be39b8794b25b0944a5c592b82726222c2cc499019e13d225bc5f330b112ce25b866b096564a6b2198d53001649e2fd85f90cc56496396992387a2480aa71c28707820f6c93cd27932461b9ca715923a5361b8493c59218d3e1db23b9c773323f1b9c1cd467b8be61d6c143867ab23b224c48588950f826132c8dc6b10f7131fe39485f90e821d7c342829324fa56ac3898c7f2eb5561e13c823086530ca414a83b2a67f1b1499f92f310aa1b84ac359199f6e068476e5917887214c2c8ac58d0b1619cc3758794a88b1de4a2286d8a3f714242dc873923f5644e04a8032b2231b141ef8794af671d84bd9590f850e64361dc8394b2171bcc37586e50776620e1ed9711ae1e620cb88876cada71244b6959098e5a01041a6560d8a065832c83c22b1943499431e8ca10c6d641617f8aceb20713ec35097f8aa47548c20d40578fe6005c02b811cb2033b647d881a1209148ee025923aa88f0594a23546782ca519c379858ab1ff1ee49d252f3a81a4bcc99f58fda0b642143d09080b1f723cc9b653218e6a4c82ae7c3b52db9479639995ce85871afc8f28047058563e687986032121608607882cf304163de9eb9640b1eb18fc2229802a7f70f9c1e093fab1cf0eec1ed93fab1731af439888fb11f223cc45e88ab23ae1b643a684090ab961b6362986c991322f4644589f855a038c1535403a53e500a22ac45509d561260bf98492799626e3989873295a572aa04c7312811621639883db0f2161361ed94c4b0871b141ef8782af5b4a3c3c1573d850620baa51d88908b6504ca51813725bd53163c187910cea5312b6fc69709c20bb2ae8c5cb2fe5511e2c586f3288d571603e808104091e1e0ba8786ab2f03843efc1fd0fbd535640e881529a952be3208b52a7e30f6c9f854878776328aa42c5c916b14a0635e878285870a2c1dd82f926da4a04161544b8b764e62a19c6413171479617c86bf0d3a0eec1eb936d11f623cc47f9277117a49043e391e5295e5fe4c0097b7082e106c12f80df0c9a52fc0a6944aa60f1b2412884f109d6033ca19523f83f6521a90ac3bb2f6e4c1cb204ca188f209e43334c9f91fa520a64ec3bb0edd326e37e86f72f593246026804b0c51322620786d898e316dc59d4c298e661a7c32295d097eb41648728b91a92a220a319d42507720bc43194b178e62565cc394a0f8c8a19046874a0d89f648fa505c47708b9194e24b85c70b3103265fa8c890a2a194c38a80c9193e1c7464885311722110435683c718e216a4c4d87708193194c5fa8c890a2a282c2b580c918e25eacbc68c2908821c846484a0b8e2a5712064cbf51912))))) (q (q (q (ReplayFast.packedGroup 6 0x2ac3ed87d70fc6030c1588dad2c4e369415a93471b4d36b63f980471b72119c6b0950d1af636b46d4814904d61f3a6d6c35d1b4a0aec1ac8dacb2c71a3c2228687017213dc277596184ca1f42b9ec70d0bf217f437c973d08855e8e2fc85fd08f65e8aa46c1532919644e028810d3225657ea7980a8b2bb014402a8564b2b70424095595994d2169455359578c460322c89c5ff0bfa00fcc8952cb84de0b3c96559558116038c0545953811202a2b29c2d32ca565260829948b2a30ce408e531784fe4c5aca7c1c904096536025825f0f95652e1698308b293051c08e594784ba08faca2c1712569650e42e92d6b283190c3208492a5631b649589920b27f64244fa542d82420134233942cb27b36dc6b98d3f2ab23622c9cd9391b5d64ee071829f240164e66d286231b7164de33f86f9179564ce13d964aaebb3434bae8c6282f71a44387817ab1ff073c92648a7a8e6229cad158f787025bb2c5fc5f90bf609fc23f8662b17334b46d3829f1b45627ec7b874cb11f1cccb78587984de4b2ac38c4630fa1607e0c49492b0330b9c2004d9382a6364abd1c4bf088537f66ff85e71bf95dee1e397a2aee317ec2fe855308b95ade35585a90ee14d96555864315910ec69b2936c82f705ec1d849d98bfe17f44ec568f81da0212b13c27325954ce62eb8db29b871c3437c852c8efb1df43db98710bf6370a4ecc9d926713866343868f09dd372e38686f90a6137261e780c89b87370c32586411a35370e2fc85fb2ee234426e0c5f90bfe5c8a6becdb92c4e369a3becdc118c635f465385f91a1a17ec68b867f0926190cb5b87b70ef937066be8ca71b821ed419685f91a1a17fc5eb82350786087c1e78dc29b8357a470c4d93839608126bed77b1b960cb4b4785f91a1a1a3c38685ff17ae08d410f8dc11b86371cbf48da30312358c2cf8d9319fe16140b28dc916ba58840e68d7cafd30a1c1898415081662fc9bf577b98c65decbf48e1907a21ed270cc5f91a1a17ec70c8d16afd3318c6e586f90e1e0d342fc85ff2b0d5dee37c8dcb0e1e0d2abbcc3130e420a1c10f937f26d20cf2b9ec47d0a5937ce00697269b9717e468685fb1a2e37cc32e84930c8617e4686973d1dce318c6e5975d843e2f5ab9ec3d12d6f1ec4c384df3ad1e17e468685fb1a2e124c321865d1be55a3e1dc8bd6ac5b0434b164e198926190c70c55e98bf217ec32e54d18bf2534298bc483324d0a5e98b8296a9a3144c394922ca3cf12048f348b5a9a223e2314d2ef116a18a2a9bd0211ca60a7c81e55238d5a5902416c8231059533e17c90eaa91342148d285e12375521684291b10bd24692a2ad455221d51c688090a3053e3a0aa2ad177081a4212a23c5130e4a48b2a07c5e726fb17948cf531780e64df41f7931704e25b941c653b585e20bfc4d853a78a264b9214bc3ef0e8e0c8c98481732eb20a5a9ccc3bb0ee14be628494cea5cf19f4b474c298e2e30a295cc63900d20154027806f0a0a13b2033c06f00d615fc033805500a2283628987470ad1228e24b993a8c731b3424684f480cf15ac2d592e7143e228c50285a50c7227f49d380670d9a283451140678ad64b9c50f88a3140a18e44fe85ab00a6008400f806700464a8495c88f3253e4e6450085cd0a9a61f451192ef01914ae635585a525721dc28ead2c326324e5c37293ae8c7316942d58055009e123450b869f23aa13bc27b85eb113e226c45e92c326321dac37294890c71475624685a50b5619f436686c909b6288c06492ef120a4c64a0b92f91411228e9738a1f0b5615ac2e084970b8e28045118739276a285c34f93230d7a242448288bd0c7219f436484db098a03242208a090c82228a31cca1700aa014c02784ef09ee1b5c31f93450c72475450453b580d20154027806f13fa16a4506850509dd283635c878d141a285a973d2e700de01ac2bf52e7942e4b9c50485ab0ad61734511989b14354c2e1028fe983f63fa2973c06b00de15fc2e698b2a3d350d49ab48a38d4a1c7445193190c0a505c21585a5098a124450251d58c820322690c6c70e7a5f5268fd2fd326662f2644c7170d3e1af43988d1f1912100c20295be9913347c38b869f0d7a1cc42ae97391912242268fc69f0e2e62e4b204d1385f2548cbfc4cfb8d5a5cf214bc1390b9e0fbc9738329052e5dec9c5988899c316cc2d78cd08eeb0a0c3ba48c199c2611c4604ca380a201542b448c1918233846518cfb0b6616dc5994cfb96ba16d4c238ce49947338446085ab032e33ec1f78ca299f733840c185ab19f657acaf485b3241e294a67dc3ef19c3230465385b30b6e3204c2a8b18998b1d1c1928712918323041fe8cc5163216d48e68c80998b0fc44604ca3994e2d7455f8abb2bd1317e1f3947124324c2a245c48b0b21306629b853b1fc12f4e256969096b3104c206914a95630154b5b4aaf891a10d4c3c4aad955a2d042db8d00955b16bc2d88b608927005467d8aaf19460f24ab98cc487932abc651801519f62ac4556981b09260f2462f83d517a6005467d8d1f0b520f1c9da44938792317c1ea8bd3155e328c00a8cfb15622ab46708b59303605fc68f84930b520ed4c9e83f5247e3062670c3c918be2f4c5578ca307ee0fcc3db8c1906120bc48884c5f955e328c00a8cfb1a2633845ac83f71a4216cc62f4ce19a26005467d85b518bf) (ReplayFast.packedGroup 6 0x179c2f08dc71bd2384413196051bfe01346dac46324e936be0568dcb2f4636ba6d9c46724e936c60ff80ac9b5f379c2088df09b5702b46e597a31b5335bc2f38d709b4f17e42ff82311b7d369691796229b4703c4b294d91ad9e1f2a6bdcdf30155358608287d09a930414b564d39801e08fa699c27f262934c634386910bf617fc138825524ba0d5c07f93f6958f066cb9448cf81ce038469947eb809a012c6e847078e325002380c0e92c5517f601c803b1ac504d620a8de6815b372c05681351b8603bc0ad85fd04091be66c684671b0517f602780430d2217fc2fe81c31c32374c9bc8032826b02b43f58dcb0df204d4021870100aa11cc4678ac72f4634e237cc70d0df2589a380c1351a8a08140cb870100a258846a34701826a081402187010e1a1c3c38386f9158e34c40c69359271934c6343868f03265e8c27741358bf217f403e9338815b1fac6e58d49015a11fc9a398bf2712372c3f58d490bf202b423f85fb0cc236a46d38d61029217f42fc847f0886013c021868f0cfe17fc13982791b4a368c76484cb012600cc080811d2c761fda056cee71b4604d405692cb1b4a08242fd84d9327236e46d7846701e65e8c02780430d1e1c3438786f90a5a637c764834d09ba36dc2cc818f1a62312404d85ad2d8d02b623d97a31dce368c38686f9317202b42964d2d87b6032209acdb91b6211bc6b081351a5a03946d58d7b0292052c6d498df1b6535ee7738da325963694104804b1b72099401d80430f961fc46bd94f91b2135ee9658da501e2013c2ff85fd013658b40198d7b020255926d5cdb1026a34b40728d611b7211bc7738da304ca013c0218d7d317226040c7962d1a5e35ea09acd611b6204d409e813f029635ec6d9847d1b6a17642bf854f1b6d04d602785fd0bfe010c0498033020235846d88db91dce368c132870d0df253c40758da7259636941048135056236acab0811d0fde205c12094df1b5d5586b908ec89b57368c9658da50412040404980ed1ac21c343878d7b022e062cab08dab0fde654209ac04f0bfa17fc0218093006603b4386870f01aa04d46988116826b1a1c34785fb03c204d4be454f19b723b9c6d182651b6211bca78804f0bfa17fc0218093006604043e88d60a9e31c3437c804d009236bc6bd94df88e65dc42964ee79b72013c021868f0bf219fc2fd85ff0bfa3b9c6d8846f29be36a41358d611b825cf40a48da71afa132c0758093006604043e88a9932822a0aa6fc5f90bfe537a9e9c04f00861a3c2fc867f0bfa11f40ae84432d1e132a773c04f00861c3423d80f327a609dc773808502ba50fa9e9c4d91b5e119cbd18d2d006e17e42ff8da91b8208d49328da7065a36940718d61029204843f8994c815b35842fc85fd0886127c696804327a61fd43ee8813015e02b4071800f1b4e559cc6f8da8a7a73584027950d1af658b40c75389af4611ec9a393891a5a369c07185f90bfa110c24f93171ac236a40a480af0fb61fcc090832d2c123b229c4c5f90bfe561cc5c533988861a3c33f80fd2bdd38662ff85fd009e024c0198dd38e1a1c3c0e481c3022d36b634e95989a6f04fca784ac79a6208123f5cdcb0bf217f43f58ac71b5e11cc221849f1a6e5e8c26a8db51a5a36dcb4881b91af65dc499c4d3781721a1c3478db109e258146d985e31b692b1e6e585f90bfa2b1c23d97a30886127c69b8d3b2d22065c07e8dad1b06054c1024dadad821f6c3f9950d1ad934de23d97a301fa02e40218d371a730154380870d0e1e1c1c37c852d2ee24e3269bc05532ce34c60b79944958f02e4343868f09de233e343868f0e1a1be427896050a591fae6e599631b5a2b1c3f5868f088a1a1c05c84ee8fd71c342fc85fd0df211ec07e8443093e1facb4881972dfd1faebd180471a82119c4678d3301ba09a43f58d3102a60704ac44d31af4634a46938d2f827e63423f5c0dd08f65e8c0218d2b0fd634a4b2c87e70fe64f4a3f5cd2b011e09a406e846701fa011c05c80512566054c9c481011a4e1f440a48d3724ba09dc6988d2f056a08240618241103a1faa467d7a31a8211ec05c80431ba634ac0478e191a72016c06087e70fe64f4c6948051119e34dc0a48d269a735e8c69e80fd008665a415898791a62188c15d8d391b2634ac70c808f01721c04386870f0e0e17ec37c8d2929da34fc0e9893d271953b62c2853d29d9374e22286870d1e374c0e384f4b2d35e8c05c80431a56386404780c70fce1fcc9e98d2900a24e24080811b1a4d386607e81b3035a34e46c98d289ba703f4cb34ac7888a11fc56380d901ba374cbd193471a652b1e2fc85fd08fe110c24f8445158e1f6c3f396c11ba603f4bd193471a663864062819732cf1c3437c96ff840a589e0ad852c9c330ac415a96271a61374e05c8e18958f17e42fe847f0886127c22280b90d0e1a3c56381972d22374c27753d3aa1a349a563c7f30bf2111405c85ff158e0034044808f1c325e8c69581891a4e4c5c08f958706612b1e05c8445158e17e42fe847f0886127c06187e50fb202ac70c8dd3af461fcc2fc847f0bf619849e982791a6e34bcb7f8d26958f17e42fe847f08860ac4b138ac71ba60ad46ed827d0d1e19fc26580f5060d4d1e2fc85fb268d659607e924c958f03f456382049b5b17e42fd85fd1b6211ecbd184431a5a127c01b808901b2)) (q (ReplayFast.packedGroup 6 0x3f348e782110e021c3c318845b1fbe206c34788cf1366244c52a9307010a1ce41638a1507de57cc0c0815903d5233e7e380471d4a362c0258f930df213647e6870f0c623f7c3478d8909ce473c4dc8abc8d1f1a3c36a8fa49037012c7c9824b0e1f3f1c0258f930df2362c0238ea51b12540410884e7239e13647e6804d04aa09bc13989b91f4a3f7c36a8a990c522af2380c08308a6095237cc0471d4a012c7c98fc71b16362416d95008d230b3c186468f80963e4c02398211d490cc613794a884670f841ec8bfc83ef1ab49fd41358c961af4352873126462424b2d8b172696572208bc05b025102b640d81288127372c0568093022e233cbd181f6822f02b408b81470072024c6e58dc32e7a11f40f980430d1e19fc09a84cb0e1e1ff411995e91c260cc4a81815d1a6215fc6ea8535329a236c2338d872ee237fa198c2331b96370c056973d093e045c09a8d3d1a4a366402183311b0e0144429962d1c2206a46a94331846657a47098691026a34f408b80ad2ab2069423383308d23372c04982331bbe19fcb9e868f026a132c37c8701262e384a119c0ad026a045c0a380930bf217fc2ed83310d22095c37c88d10fb61fcc090950d065a08ccaf48dbd2bfe0d746c646f984ae09a41328da6866304d408b8dcb1b865cf424f80ad0662349469f96051a750cc60568dcb026a1c3c3fe867f2e7a1a3c2658117093e17ec19886f9020654340d087f52c1e1f7429a96c1245234ea37ccdcb1b8611f437c8e012ee2362237cd6051b06214c6ca4691815a176c6e58dc3026a1c3cb9e8117028e00e424f804d088a1f2c23386911a4a23443ed87f32a1a57a46ce8e1710a61be2468c0ad1b965cf424f867f0d1e132c34885db2d8257a46ab84dd1c2d1a462fc85fb0cba350209ac0ad022e024c6e58dc308fa5e8c3489771322637f4693804d2cc61fd446885e7026a376a468cdcb1b86045c05697a30d22644c69396630fea1c3c3f2847d2ee237f4026815700a2051c01c80431c06118c56392751aa6095cb4746919b965e8c0568117028e00e40498dc311a21fd43488e031bbe361c2f080491c2258146fe846324ea09a41338e13317e37a2348cdcb2f4623443fa80ad0126370c2f385db1bb6361470280492c0a37f409ac135015a045c0a380391b9662fc70386911b65234608b80ad11a2179ca868d8491a3045ca868d868e1f372c08b80ad0fe2598cb9e849f0e1e543446897a31a4e644c6c285e71b0d349e0568d970bce3662468cdc3015a34f46958d290bb6214c69f481f88ce207a387c7d90fe235ea380c2571b96370c23e8267324e37aa348c0931b86372c34386910bf617fc12b8dcf27a65ea412a42418fe6597a0fbc093015a03a40738dda822f370c08b80ad1ae258142ed8d72822f02b46b88d6d022e02b40498d6703ee35d498b84151ad107de6e58dc32f46349c01b80ad009a024c6b380e72e7a127c23e804304d2119c3808d6902ba34c41208d6501e63514b6082b50fb61f5c3e787e303ee6382380c0931ace1054056424188ce024c6e58dc31ace09a4bd18d27015a0134073973d093e07cc021815d0482351402791e704ee358c14f9201031e0504b168d5c8483372c6e1847d02ba010c92e8d650c46349c0498d672e7a127c34386910bf602e4b6082b505ce1f6c4d78819010a090413b82091ac517f60d096908663370c1988d4f2c0a3552198c4d909ba3802049c0931b965cf424f80ad066217f469e80e10e1e37fc38088d11b311c3e6e58dc3012634f433f973d0d1e132c24f847d09b25814bb88d531c22361c0dc96908e0302b46e58dc3012617f469e80e108fa5cf49a38e130662051c01c849f08ce1c046a996c10fb61f643f9952d329a54341358dd51b0e0d746f447019b96370c23e8093268e17f47098d3d066202b4021804f259658b46ea8ee51b0d17f66e58dc308fa19fcb9e868f0126132c9a380ad03e6010c2ed85fd009e13649658dc11b7a1c0426e962d1c2e3804233993c8e03372c6e1847d0cfe5cf4347809309964d1c2fe92cb1b8236f426c80ad0bb60cc40a384dd1c2e366c69f8e0101c2119c6a445fd8e0217f43874d2581c22346b3187eba9325a72387c093301602b2380c0ad0bb60cc46e58dc32e7a1a3c049849f08fa1a1c6aa8d3f2d821f6c27a87f32ee254346c445fd8662372c6e1847d0cfe5cf4347809309964d1c07f80ad0086581442985fd1a4a355c6a78d4708ce5564135825f1a9a5a146a545fd8662372cb9e8093093e17f4b4896211a5117f605680db028e00e46e58dc308fa5cf40499347093e17ec2ff81a1034e34a437c8d8d1b025b0446887d9329a35fa198c67f1b96370cb9e868f0126132c24f80ad1ae2349c2ed8d7309ba3514b4881a1033635744298d5e8127372c05697a3012636a208bc5e71add024e198818b015a024c08b85e71aa63664b3187ef0fc62b1a08bc0ad1b965e8c0498701028e0cc40c585ff0bf25c8c6e1847d1c0637146a88d970bb6011c7029605268e37f4703826508ce3582049c0ad028e0cc40c580f71b965e8c6e1847d00861c34387804f01264b2c95a8101022e055cbb880850fd637f412b827d1b621f4423184671c0d0cc607b8dcb2f46370c23e80430662637c852868f0d0e01542774331815a36ac0a38dc30bfe17e4b9185fd066204843fa8db11b5e) (q (ReplayFast.packedGroup 6 0x139c2d78489120a4b0cbe5858c9273139c2d792ef127125e6148949306464c1412987452e3a230a49cc291125a168c27385af09120a6c45a87190e620f84a49832302be163444788ab2e962a94bb3893892cf24b45548988925b139c2d7829b116a1c649d492a125de24b44bc930512cd24b614d84e70b5e50e40af88b50e324a8497785a328364ea44ff892d2926291c1e0884f260a24e2523c4e725de4c14064492d89ce22d43989757125927fe14d943902be139c95092ef116a1c649d48a473216032498289fe948f5d6437e8abc916b139c3c28aa90f66206c5548ac1147e16a402090a90536261410f8a4713d10f263759322853729ac40d84e70f0a1d5c038803f0082010c03b88b5150e28fc23c87290c3e1ebc34d83c90a0a0a6c4c248b5916a1ca455e429b8d7a13ec74190a322fe382c36b84a505365d4a525c73100861c5ca2488f911e622ac94f874b264215ac29785070a2a144cc458a4a916b29ac40d807500ee28bc45a866315522a3438b944911f222ac9909305149d29be2d7987294d718fc45ac04300825c24543881b145e22d45548a8c916b512447991d700e601c403a8077003a139c977952714f5206e273878515521ecc55480412446206c31f88b514d62a343219527154929ae273881b14ab22d431f804124461e146958a550b4a4be45308a4f150251dc3228a7a94c318fc325864314a651dc3384a5594d6192c53048b58c7e01049118073008601dc5439941153e51dc52a481b80ea01dc02092230cce2aa4039804310362b0429591bd0afe16948e68a6e9037010403a80772446199c8558f691552139c398881b156a2a0435288b513c2291e3968abc90370104554922309ce01cc038804300ea01dc5238a8d0a5615ac2bf881b3135291e64484e6916b1c5c19c8335313d139e020807500ee2b1c5628abb1a7e139c52392231526199c38c8a7515522b2c55e872d13ea1ebc7b490ab06720cd445a936c955301cc02180770e4a34f2273cac7158a139c23c8a930e322aec55497f513192aa656389f50846139a53acac7158a1ccca938aa889cf2b1c02184e713ea1cb46a0934f14e935062738ac715762b1456587171a7e01cc038807500ee12242d393af11f223cc455929f1a821bac00e85889a8327d439680430e961d342b5837b0a5e1c44c9f44e7958e2aec5628acb0e2e34fc039807100ea01dc6958a750912169c9d788f911e622ac94f84e70e52007454986670b12549c37596f1155134fe03980710082010c03a80770c7e192cb8491ec89cf2b1c562871700e601c4021807500ee00742c485070dd6139a69ec52b1a7756442984abd80e6010c03b8abd26a134c628a80432f1934ae039804300ee14ac8e6857e9a5315ac2954d27807e010c35a8d1f891a133258bc5f326052b1e021852b00e601dc2bf83fb2d352af62898a54953315bc39a874e9507144c29847898f124eda52ac57f0a5528ee0da81ad1f1128ae75f81b11d2d28763888530936717342bf498f8dee1c0c29849818e220dca4bdcfe71d723dfa4b1c9f5063664fa4afc0d32e065c724a6ca0708f22872499c31b3211244e35286ad12e1234638b95d28663022406c995f31c10606a088504803b0604042833110360072457c0d30da20fe417482e30d2e094c68f401d81a600742d588af04a6117468f84ed091a1412467c5f3258a20849bf48af81a60fe400e80410b565c7417186971a3e4bf4b80952690370cc406983f9030202142d58139247207bc3a38139008606241d785130a620e34b6c470fa7ae1d4a380c5af14551be64fa85af13a11a3ea3983bd26b5180e18782e289cf4ff429744e18e8e1cb418d97b2866322bc19844798e466102211c3d1075d0cc60c080850b565e541988a750b6e24ca1d7c72d06366112198c181010a16bc2d597950b6225320c0c5ab2f2a013c02a81812486125c0f58a7707f216c4b3b42df80a60144388870306f107ae029804f0d2e1a2c176418180aa014c02780510b561b4492184972e060bb41fc8a0d030216fc2de8a4c830324c42dc893481db012c0238fc71f263a940c081eb01da38fc1d786b324ca0b7c7c78fdf06623e9414f898112e61a3c3018fcd097a3f121d7c0471d4a3f1c1d784d91f990ebe1d78fdf0d1e108a1d7c3af01da38fc0f58181008e3a940258f9304e618343078fc51f1e12ac4b1829f29523e92211c0ed1c7e28ec2568fd8875f03b471f804b1f263f1c93282df1f1e3f7c3478a831476180c38084231f890b7e13984792a0903b616f8fb31f8e011c75281eb09b23f34076961903021a140258f931fb2179c7c481cf03863ef47b883af30420e447d284e712bd0b7e7e380471d4a13647e6818d1fb2179c7c441eb85be07ac71f42df8df213840238ea500963e4c16f8fbd059e3e9414f8f8f2bee0d1c2048fac83d713840238ea500963e4c16f8fbd059e3e940c681ea8e0311d42398fcd09563f12270c04b1f26011c75282df1f7a0b3c2708fa48df3012c7c982532f2a01344c7862912f5139e0c080471d4a012c7c9829d05423e3c71f92650d66544a270c4051f650b1e239842283d710347c44181808e3a940c080ef1f1203c47d2804b1f2607ac1ab84151f5907ae0238ea5030203bc7c480f11f4a10347de4181808e3a940258f931f8e01146c58d890df2136427384e12a02) (ReplayFast.packedGroup 6 0x286445e97451425248609a82f100e20f1c03a80191242281c49983b0924304d414182f100e20f1c35687d52c824db454347d5803223cc47f92410f8e0e5420b831106f6642209ac7d507ae04d23eac04100860064396861d0c7e24e414182f100e20f1c35680750eaa284c4fc86bf1362575446586e32632208c67d95b90ee104d600c82f100e20f1c35681350faa1db447f831b0f8e580cc8447d580e20ebe38b8492826b010402180190e5a187431f82f100e20f1c1d7407780ea01c400c872d026a0a6c0208043138228841dd83d7131a0bc403b8a930c3a2aec31f83af8d7e26c4aea88cb0dce62ba03bc1350536270403a8a2107ae01c41dd8019065a259c4b14075948e0062039c29b276a1f544bf4071955201d40398a43053626f40388077156a14143dc84fb05f24402039caa900321cb449c8073156901d614d934c80e72aa414d89bd05f22aa4546829b00e201d403b8ac10cce0c343dc83ae80371c7c1df987e8033006409a8abb15522b2c14d89c1003654a447d88bd2dae18fc020804300e65c245494073826a0a6c4e08aa9159654a447d88272e6a263200cc0730faa0062039c01905364ed44bf401993722484554829b137a25241ee801900e2035403a830d003601cc020820503f63c448178eb524aa405c0dc83351ef60d64815492180360a6c0388075061a2aa4039838d12422534249492180ea01cc1c6801b053601c41868aa9124226dc4a6c3811299248600d952911e6490403a8073071a0a6c038830d1552590c490894d8f72435a490c6cd00362aa41c08a190f7251fa00dc13513ea26e409a89f50036248414d807113c2264c17c8075061a01cc10281fb24aa16c42da89d1239a273a00dc29b132624841ee801900e203544f082f900ea0c3409a89f500e6006c766969b02763e740d08205205d206e04493288547438473482a321211f5614d93b505f22542380c32306f11296390946488f30a6c145828712a1108e39a87d4875f192c88941359312129409a83af084627221d7c135094a2624380897f309e0ebc4f04135894a262423c8701026a5d1c40d894d12e2613c1d789d690371c042529747131211e4b8d881a894b01d403b898908f2199c3808493150e27bc54f84a530761ce4a3b8a58894b262423c8a870e02242441384a514322614b9a89e9075f0f341d744a589261c0417c898908f22a1c14d807100ea0c3402080430d3a242445e980131f2241490b88270be60a2cb21989d13d20ebc4c283b50ef2129415549ef8d3a0f7c36292ff255a4b5a4e4c7310e02284c4f0899b077a25fa4c4c135156a1c0417c8135158226243988135156a1c043629747309e60ec54689ef12121cb445e89b18082010cbfb861d0d365d224d0c4ad21d9266e18994e49037108c4eb44a7876a23d2252c487007e010c266899b094e129440d499b87a227224a0c3351e711c0638083af026a0a6c4de83d10e030a6c4d8829b132604d44de8479134e1c0410f89508e030a6c0388075061a0a6c09a89bd12a20a6c69889a100820bfc693908f0b46266a09ac9410eca1e140388077026a127c28287af0df316a427d91a4826b1be44a08abd147e1c543968729139228bc09a8d2b0e011be64a086bd0eca1e1401f8041008601d403b9223098e13dc51c85ab28221ebc55e86670e2a1cb437c8a550d3e010436b8f692156232c19c9319324128e603b8043007e131c02092230a561d943c2807300ea1ebc2bf86670a6a29548df918509aa591c8cb49419496278438f829b13621b1451c93b111e6475c9208a4f14262504529873914cd250614d89b1052e124c53a89409497124c38b87310e5a0a6c4d886c514721e1402080432762292c479863f23ae5c243c68a810b66298253dc56b23bd29d6398986c94d71ce42d995da947325fc14d804114d61cb44d88a3924462a0438e93271426330418e83b532120bc41ef896694d70a6c02089b1147227841419223078a4884178972d1501299e2d9878c949f0f94a374a478e5a4d8251ad32314074a3cc3d49ffa482475c2db83e72989259e1bd83b09273010402186b30c3d24b68e98782916b1af436c481b808643ba297c6bd2579139e0248d2e8537010c03a80770536180427386630a5601cc03b8a6a89cf206c297829b116a139c398807300e201d403b801d2a4e28d4321892d25dd24ce1bd89328a5f14bc49c863f053622d43218073008601dc2958d2b0afe51dc53349398a5e139c45a8731053601cc038807500ee007449692ef0f2234ac1ea84e714ce25e41ed8a02925b1c640218907115634a43a5452f8a5e0f541f689fe8a5f259c49685a3053622d438c84e70e621804021807500ee24e4527863f0cc6291c3a5874d0ad60dec53a8c9b0a5d29d627387310e225d2a523c4e70b5e22d4398829b00e6010c03b88e911c24d2ca0194730a0e291c2978a6ba60a15fa527c9ff12ce139c2d7892d149e622c449890b25de549c53a4a4f89ce22d4398829b0a0e549c5358a4f25de29d2527c909120e4d2c4558a4e94eb34b42734a6b916a0a6c27386431a5927fe4b384e7053622d42d7892d0e621e444848907120a4d2c45592c3242e622c28386f3149e18fc321952713fd293e38c804328e61d2c2b5852f148f1cb439289ee93ff643c064493989ce16bc45a873113fe24e43c849ff8b46)))) (q (q (ReplayFast.packedGroup 6 0x54844cc899530d2254a16fc6e12646242441386e70e2a0b7c5e588ef2a420ed4a728961138e23c419b847885bf1b9c370969702be05fc62f8a1e85731b8402a804f09da16ac0229323121222f441387150006175400a849709de1ae4b8289ef0996029c05e82b9137e262c351828305e60aa436c82190c7e190430d8a9085731c74b4b85ab02be05fc9de86e70dc226ac62f8a08817b015402784ed0006175424b89ef09965c14c3592330316100416f859e802b24c402a804f092e13bc4a286c9127a63b4484934b120a5c1448f88bd320624a44f784c5085600544a59217246654841ef891b124e568c49140158d3e124449b86410e3a1812001c045009e01544f784ed0b56473400180bd128e24d449485a30e6200544a5853500d6008400f804f00a201b447a83cf2a42246c0c28927071a248c1ed838106963b5c7d594d91ffd005695092ef0f1a24f435c8014817b000c8e68045009e01544f784ed0b5602f45168a71057216a453988f52a420f3c4e9896d140a0f9c343c1fb06950ae603580690042007c0278051057229cc4db89f485731cc438b940513ae13ec53640bd80060114027805513de02f415c89b700d601a40278051040a1ecc331cfdd1df2068484242b98b4616944db8a44817b013c02a89ef0a2613b42d58051017a0ae4244839d00ce27221cec165073a474215cc9fd02ca60d41ce944f11cd02f62d185a5148a27f447a83b5109d00563a197d4800712349de80bd00aa013c27786c90d0e1ae44f784c508565c148e6804509da16ac0018937128a24f44a393712b1d000e29a8003002a26ec4d5987326de563a00ac06f00da198ca3689092696005453f958f15410056a368905242e4b0c48488bd0f264d2c02787370572298c54591f300290ae634e864125761b6415a8ef6802b1914ac791bd1412511c3d7400380de01b4331805500a6013c0288a6d136a19c4542801507d2190c8c88ef72346431c7ed94cb08c6037c11d81430005049e1e78a88817b0154027848d09de1b24b8291cd008a02f44de99590e6e4ef4035806900da01bc15c85a514da268c91e812714e10ae64df8a9115722b0c093c3e92ae102f6027805513de049a022c04f00aa27bc02291cd14ee02f42d28acd024f1edc1d040bd808a473450386d11386253c027805513de27e4566923f1321011602a804f140e1a2c4f780451492131436480bd14be2aac55f806b00da01bc56491fd0afe19142b791ae817b02f4503868b009e01544f78045149213143648aab157e01ac036806f0bc62b248fe857f0c8a1edc8db40bd940e2afc36889c3129e01ac034806d040a0c340fd82f92065011650386c915562afc36889c3122a253c027805513de13ec15c91cd14be01142d48acd0f6e128a022c05500a6011402780511f9642f48c48ee9024a049c11e823b088e112405e92248573281c55f86a109f61b2455586d113861ae4027805500a629dc3ac85a3091242f48c48ee90c460ae4b7186d6940f1df44a7804f00aa27bc27685ab09de121c24684971492175453b85a313f22b345038ac9289223cc94f851323a248b45114a07803201540298021003e008c02886f70df661f42b2856b15561c5456487330e52475454a88e326ca1d2a4fcc8f5129e01ac0348021003e013c02883cf13eb061498549ef8cfa1a0c27749e99572505c54249e1834e06dc7c149d7809e01447e58ee9034217ba248c491277927463589520939f053c0a6874e93931d1c2b249c180d601a410249bd926a16944a549b7879e23d24d8c5e320e5269e14383c1323e1db24cbc3630e25264e27484e30d3101c600c805525be01c21a6c72d06992636b0a82048aaf05542ab835493135e543a081e106f1261600c92732621239e1f386eb0de6239c3c849678636259a4bfc2a132a925c600c969892cf1d1ca3c496388ce0a6a4aec0371b21112e3f4886301820044225495184c20accb5e443188421184218494d839a49b24a4c4212d0124e601b80d90f7d24ce07080e91d0524863b1831d2bc1247603e807b0cc9244e1b7946b06e5243e00c91c12489229e2db81fb244e4a0240ac4150816438a3eac0e12d391a3e0ab85490afd163e01c80371c4d148e39a856f2b9513ce27d93b70b5a4a7c44c989288f31a8cbf0445d8e420ef4143868f26be102445343b1850e0ee4291434b8772568c1c0953485ef0bdc82e840920910bde20a98dc853700eca4e412b828a04aa052c29301a20292110c3cd198104d642687c1112623fc2c7811d8cd61dc203bc3a3021a0de203ac29105c901ce94f9241249101c6a87845d0c5613c2021c2bb2ad2003c06340418032014499a403f80321cb41a595830e224cda01ac03d095611a49ef401980e201d414d8035132e0eec00c831b32120dec4db803f0082269c03983b0808301c401f8075053600d44cb83bb0032010402184f30d3601cc23c87d52c8100fe01a829b00ea265c03b83d91372247201ac03500ea04d44ae4035826a261401f8135121e00d201fc07100320104021869b09e6244a01ac0710e2e0f5c1dd828b026a0064196803f006a0104b20921511f223cc47f87d5115649043e382f705ea0e5418886ed062e0c64c84837b08321d343a78471029e49d43e687cb0fea20543ec811d0442541c714413580e20f1c03a813512420f5c503936d11f6) (ReplayFast.packedGroup 6 0x281a24dc49b09390d061958a3885536234b824221807600e44aa896f12b61c84189986f0c1500f62598aa3007a29941108a8914f2244453180c9007625dc54b8a9d07720bfc3d7403d807a12cc55182212e3e168c519422189662a8c11083d113b5088641483b509662a8c01d803904420d041898dc884430ed42598aa3007620f441383cf12ee03241438497152d00f62598aa3007600f401c822101920aa44ed8313094e28cc25a8a790e425c7c4bb83b530de47c225ac4a71466110401e80391e9d129e11080c90552276c18984b3154600dc01e84890c1212d443988671076182c53c86b1094e20a638d8a9c894f12cc551803b0072129c1a0460b807600f4390860a8c131abc4bb42a989662a8c1e882a9151229e2154c4b315465eac51984890442032401b803b007a1a9c25a887310f221dc433882912ee2a5c30482870cf61b4c154422189662a8c1e789770442276c2598aa3006e00f447a971f15121a6c5198a79091212d4ada91f0844325dc2598aa3079e00dc01e80392f5628cc24486af096a21e441488f5151219f43428a97044238c455092652a265c3417389ac89672a5c4d38a950965269e4d385a9146512ce4d38a330d3e00dc01e877111f621d427d84b2934f1a7c2468a9f01922a4c5328977006e00ec1e08287055a2084413924111f6269c0af9696953f2a9447d8a9f281a25da54fc48d0d3e024c38e8a790d6626744bb89ad153e56145504aa5891a024c45e8aa50e3a29e43598a9f133a26b2552c8272696123434f803d012600ec3058a790d6626744d68977154300dc01d9880953f1afc34f93450c7e619c4bb4a95878e25da549ca93078225da549ca970d3e00dc01d8977050e0ab441388fb0b4a1dc24a8c03b00963bcc4a84a8d878a0eec6104117835a04243f187fb022e58ba00cc01923cd05ee00c817a93b300644ec4a87803231fa24ec01909392a0600c971294ff00645584a77803250a253ac0192945028600c80a094cf0064c784a638032606a530c01930f9297e00c97b094b30064b9f45218032148252ac0192ef9294e00c92b2949f0064b7c4a4b80324292481c0191205292600c938a948f006499b4a4380324e1251fc0192391165e00c8596947b00649604a3980324b7a247c019091d28de00c927c945f006492e4a238032496a019c0190065021600c80849343288c4d090fb095643ba4d0c4af1341288e7328e610952397a510cbff05e22e6a50cc29f136d284e739829f2135281e00c817b11cd27e63af985293eb0bacb2449e9af5a64824ebc6cf0d8e0952423c0190902211a4e4d395036e069c7c649bd828604a202bc03900ad0b0e1eb82c2875f01341d749a78d5a269a4c6c1591319006e189801a93770ee4bf449b7807648ea319c3d70c6526ae2d7930e92c701344b144f38b4613ca4cec76325d90ef61de9778931303bcc7f45ff8bfe33124bec48d2c1925e636896de889f1c64227494f8e5a4942267c13f099d02f636780bc926f1184b5440a589320292110c72d044124561e395228a1f0fb44bc425984b25af2030c0db00c1122e287848a8a3b147455748a38b8e228a478c0d931c1147e193851e91df1cb4c0248e78e5a5082458c72d2b5503b602480ec90bf070caf643e387c65f4a3d7c71911611da6396924e8d870c4cc53468d8e32570a302c71f2e29167e38d97f4892f1a8cadd4491af8e5ee223cc7312e71113e398973a844700f411143e984be113a1f3c5af2bb100d600c848504fa4b42008c4ab10be1f6c0558005002200d21d7c0e91b690cde0dc813f020614f4225961685bf5e2c1dd83c715a506f616f905d210e06f476142df85be45e40d38efc85bf06ac0d48ee285734c6490b83132af219b41ca41f78e72620a05ec32507fa0a3c126898905d901161bc837102225d3200ac6b524c1000e027805509da16ac4f780450006175424b84ef2e0a1a3435c86c9002a02f44da8a570ce20fa43618905242e4c640fb8ab911de548450b89e52b46260a0fbc1f726da2a1424896b7147907de39c81f7075e1d944f493b1277a28f20fbc5a90ed228f4ab9898303ee285a05ec055009e13b400185d5092e27bc19b84c50856132c02284ef0d72005415c80bd0b564bbc484934b120a4c6416f8491182a062cb8f898b15221a8cabf4337809e01544f7804509da000c2ea84972e0a13bc35c8015057202f42d592ef12124d2c482931905be485c45e969702be14540bf8337143e019c972433787ce11e452286a1066d11e647a9521076a0e5c8fa831313290cde4df8a4509f65fe216fc7370d3e4ec416f969702fe639c4fe42df8d3e1cdc262842b2afe124460a817f12ea07dc50440bd808a0ae40018055009e13b42ea8015092e13bc36486b914a21ce4c768905263202f455393b1146e30540bf897d03ee032205ec04500aa013c27680030baa125c27786c914a263b448488bd2e0a26bcc818a370e4a02f215cc0450006015402784ed0baa005424b84ef0d921a34b8289ef0b561c5437086e7057226bc991890b0f8a0b7c5538bcb076a539447780c885bf1c7419b8a7f092228da15cc055009e13b42d580450006175400a849709de1a34b8289ef05721b84991890b0f8a1b9c16f871f066e26744e685152d2e61240af8c5f13f90cde27d85a913ad0b7e3709323120a485c16f89bf11de)) (q (ReplayFast.packedGroup 6 0x1dba54fc64505f2444a407c59d176e2a7c2ce880f176d2a7e1ed8bad0e8e04e42d78a9f25022f0a54fc90711561e14905856b178a1edc39891df31762dfa355c5cb246912761e68adb0d56241498c849d0ee11aae1e68adb0b661ce44ba92ef32222f0422b8b6e893b1ce4334866b0d5612cc9f08b9f171e55dc5db43cd8b661ce41f08791120a485c98c849d178e0f344b9c5a90b4a2e7c5db8c152ae6057ca3d8b8e879b12745e387390b660f843c8890526320f345c793990cd212ca24ec3e1093a0f345c7888d07a22dfa24ec3e10f0a0f345c7888d24122dfa1e6c7390b660f843c8890711561e145e298f3093a2dfc5e3872d079a480a4b7d71f173d223639c85b30f22241490b880f292e2edc0af98b6901f0f6c39c85b30f22241498c92172586241c3e4883b121222f44b789730a124edc5cf8a9f0b4a2f1cb8f97ab076a2dfc44696430626525c56d8b6f2e1e0e541408675051a2f0c55081fd03fe179c2f286db0dae14fc180841508ce35843e5880f06752a8639c85b30f2224343e3841b05de0fe43689212953f4edc5cf88c70cf219ac9cc8bc72f562dfc54ec313076e0e5254bc0ad07c20f6c56d8297171d2a4ebca8b6e94eb0ac45e18309299d299635084fb1a2505ee2d88a7515262e7c24485a314ca47445c783cf02f529d653a8a95973e2a4eb8f97ab079e2dfc5e1971b171d29e62288bc294eb16c42d18a65272d05ee4ba817b0a12511c5d64a6583f64a7c44c85ef09f62f0a519c0930e2512765198905263225d4398871714ca2edc2d295dd07ce1dbc5d685070e8e12741e28b7e94cb5124524d573173d28ce2db946d25de2dbc2878bc088bb0c4c22e4a0797ae13ec5d44a038d4213ec36f49db8d7a0a1c17f83db077258fc16094e711925e4a4ddc081286126b613c827f0699269e35595af276d25f6126971c92f3280cc76445784a6115a4bbd8970a59015e1ed929b2432525a004c347045d001e3a38745245100160058009000e001402b94fe9277040cb1243bf806e038c93a42b9877e0ae2497c51b0b82157a495c0e90e9e1d2c4e7941e921f5a6cc08813a919f04240d6816c90f30bfc1788c0090ef18c42d793fe857f1cc439c8737057d02b62d786310f221e0c449948a801b096caa587e7017e003400780ac905b292cbd0477d83a6220a22bc6c92972115c06983f905da0a4c1478a5f006604ccbdd46318b5e242c302c8892502124a2c1c6f3072d114e360992e85830a1c35e82ff30a25d9215fcb53052e336a098c6e7324100f6098803d0b561b1caf298150bf65e542d885ad10f22bac58882bf166e2cd4599971b15fe0c6c363874107a24184c6d89d10712641c11842bf8b6216b42d597950d8e60542fd887915d65794588892b125e0afc599403d8b5604c42d885ad13722cc436695e5019226e449d979515e200f43af8b51057e2d545a9971b160a0f44c9b8966857f0f5c2d283bb105109f6966836e826304c42d685af19be16c45ab8297019221dc1eb827d1a3a16943028c5d0f662d5c09c877d12ce363cb108d7884fb16bc43b81310b5a337c2d88b57052e032468d82bf0e4a1d1c13e42bf86363174c198bd084fb16bc3ae85ad19be1df49f2413190ee16bc2d685ab02621df4158887919ca32dc35084fb0912168c35f875905f25fe4464827d05060c246ee92c484fb1df415888791769092eb45808932bd04c643b85ab0b5e1df415888790b5a16c46728b390582114c3a286c92faa25f417c824b010a0c3413e8131176909f60ae81590f6e5542098c5ad0b5e16c459c890f050604c467282f90d7e1d142c0827d250a160c622831b24d6256c1ba83d5043208e415f882d092d160e67286a30e8a160c31b836f0c7e0fbcc948c848b0718c49a2427d8b5a16bc2d88b39121e1a8c141813105f21afc3a287590c0209f431b926512b63114467821f0b06423a4adc31b069909f63a2863f0c624d741ba831b1889092e67282f90e8a01fc125863704fa15fc3db91090bae443a488d22f2d15243e1e183b9188a5b9464248dd88364d4c46e48af946e1c4a160d7e70d9252e411c863f0efa0ac443c8ce5121e12344be84f509d602e427b82c1115e0a2c3b18c84915f13dc31f88af05020b02487c77d056221e467286bf121e5f9c36494b904e618fcc9687452faa32dc2d184fb0d4224444ad86932b3e28e24adc4eb090655b2488cce50e2a1c94ae68ce8921f1b24c2c992d0e8a5f5451b42c185f21afc16092ab0db922be27b877d0d32556c35a86b319d2335c6728bb50e3a1afcb7448798e8a1b24bea92d508b651dc128827310f2157c3848a490932504c27a848301e6473caad86b30ccd157ea3b92d504e6094422d87450d925f5453a855f311204dc0ab8a39003213d243cc139115d21de2d885af0b5a16ac43b87450d925f5443c8c0915f24b5422d813904a222bec2c8a490ad121e63a286c92faa549c8e28253260a115c59c83f9115e034c4bc890f09e121de60b8cdf155602845ab48738e42087c4dd83bd0d861034c1e883690530a2c34f86bf05f21dc447d88f311fe49dc45e92410f8e5b9c15f97f930025edc1f1841b082e037c12f97be8f5f0bccbbf460b8eb2633a304c60920d2178c83246098bca17a48c444b5806e00ec17f82a489670eec1ed929b120a485c98c876f094f1b9c8ed449d8796) (q (ReplayFast.packedGroup 6 0xdae11f812305de2b24196814306d6543408187ef0fee1fec40b884105fe0be41818409081e139c5cf812d070e091439d84470ae61aec31294b10f2623a43a5871706360dd4830874107a22f725cfd0b7031a062472d8ff30116284a1b5c23f02460c6c1ba90610e820f443d88f68847f08fc7838d771aea0dac5d687b71ed108fe1778ac9065a2e7c5db8149081e048417f82f906061fbc3fa87f1102e1f745e0875f175a08fc049836a847f00e47ca8fb5009608fc0c687cb29fa39025e0c31b20c20f440c681890f623a2c6b59014976f37ac6f691231f5e0dae0e5872d12ce0dac0aa4b9f865a10245cf4bad8e820c6c1b84b9f85fe1014181911b031a062473690011ad604145c7c7db0fe6047a216cf1b09ce3e2a005c1472cc635843fa800b10ca10b25bfcac10fb52dbeb51857e965f236ca4f950c960b11dc2a981570afd2b6e3ae875f0f691fb6b9487ed126d2b36aa295469597012c0238eb295932b24565826904b642ca565cac9215a097c86a4ac984ba09ac13390ae958f42d412d90d6958b055c53f4ac184d65f8a55ec43900651c3e38b83c507021c3cb204abb9ede3f9c0d08eac833b2aec0d9819d035e3a5a55dc97b0336066474d400d856a00324cbc549132d25d651589750332067c7524a2b957625d45154abb9d523dac0dc8fea866f118c19b4a13a5ee02a2255c1490fa112a650984ab1d0e12a473d44ab895612b48c04a13a2fe3a0c25791a48f4b1e940e987a685470a8c72b8a12956b1d6c14586bf2ea65fe2558c4350065187621c861c955f11ec2824aab87820a1c35695a107292aa60b2929f248250f48ee4aa38c8a47921cec5b10b4612241ce4aa18e5a17ec3a295a892e3056407e8970953f1ab493c46ef8eb213ec24486db11964b0c377882e952f013c00c4a9581b20cda549d7950f6d29e623d954e94eb08341174a658d121a4c27740d5804e04cc06a4a49ad6a1fb42264a3b8072378230ac61524c9055608795d680ef5b74a49832307f61d041b8837900ee055448741f786260edc38f81f691bb0f5c1db88dc93b3240420c8141029e15024bac19b147525ce7558fe503423db24b7c6d131c5128e25186832d2d230e06981e6915b32142d68c8e914f03c404248a58cfa18f244fc05100a60dba446c8990bd9203e029827301091d9e10782348e4f129445691f08dcb3ff480786d5202917462e885b70b6a16c466a45d18ba22d142d68b388ba316cc2d78b2e894f3bb44788e82893b3dc40d08eae879b19ac37287670b1105ee0bd8bb70a2a0f345c7829582fe5f620bdc3cd171e05ec14a9205178d0a560bd8bc9094e0f5431888930b5e0f345c785d123f2057c24e8b7f063a0a549e6449d879a2e3c2e884a707aa05ec5e480ad120a1c7c1e28aa0879b0f3456d817b1792203c5e383cd15b605ec5e4859d32162edc5e287310e2e0f9a1e6c17b17920f345d6849d16fe0edc42791cd176d12760bd8bc9079a2eb4289849d178e1c943ae8747063628ca24ec17b1792129c1ea8bc30cfe241498c921712e6127233fc5b72501129e33f8bc702f62f242538b8f093a0eec1ed85a90b4a2e7c5db94112b363052253c67f178e1c9c0bd8bc9094e0f841ef8adb252e2dba393c5a9154616945cf9427176d129e33f817b0f6645da24ec17b17920eec1ed849d175a1c9c48292172632129c550472782f62f2454b92d7176e24bc5e0467f8cfe0f3c5c7817b17920ed44468bb7109e1c9a446c17b179219fc1e78b8f07b60f445bf888d239a2eb233fc96f0eba05ec5e488f50cfe1a0c342921f17862e3c40783db09f62b6c45383cd0b6e168c5d69281176e259c48296972bfa2dfa41cc31f04611c9e4078ada87c7291cc6d417b87c62e3c41c8b6f113e1c9c5e18309178a0be44528bb702f62b6c1fb85d32a2a2f0432e86452219229639383e3171e25d4531429587960a54a70489f87c62e3c2e88bb7113e2f1c2d48a48913f0f8c5c789750ba2298c5db483987c62e3cc0387278f7229d22e8c5a50b462f1c9188b9e87c717445e2875f12ea1d04bca8b6f07c62edc5e1971b16fe1cb418d89d926e90f8e2e8872707c62f142d285a3152a2f1a393c3d715250f8e4dc85d1178a29d456d83e3176e1ee40bd8a9287c71c9c5d685b507c51c9e0fd872730ae2dbcb6d8bc314ca2e7a393c3b707762dfc3938bc687c707ec2e88bc5175a1cd42b79407113e227444d88a524ee22ac90b93190f8e63cc5bf872d10722f1c5e183e3076a61ac5cf84fb235a27d48d043e387c62a4a2e8c5d114f120e638b8c9c8ba32f142e885d315b607ec53a87990f421d7c56d816507b220e482d8df9201244844c6831b12ce253c93288c290730dec1c08b7f06360dc4932834c8ba316ac5e28a9f15b617442e58bad176e1cd42b785a50b462f1c5cf971f2f560ed45bf83130e360e04c7988e311c220e4436833f2c424caa54fcbc5153e2f1c53c83d903f6168c0b28b9f2e3e5eac1da8b7f07022a96a9a9496953f0f640fd8bc512ea1c5c1dd85a515462a845db885713b210641c088b116fd29e62e38bb694eb23945b78bc514ea2e3c1f8888b17860c2432e8a9f178129d653c8bc711ca2dbc3a083d714ea0ff456d8bc502f64b3c5db4a7991ca2dbc1eb8a7507fa2b6c5e283bb0e2e07ec550885714f12a8e2d28515176d2a8690b931912e6) (ReplayFast.packedGroup 6 0x136466f44d7865a051c09087f501ce00e4282872d1a4e330426a84d710de543ca0c926303dd349e695832d028e04843f787fb0e5a136c26a9419032e28667f188db236e14ec8cb42118a32141424f832d1e3a039c6a4804f013613646978a37030a349c5db821103b228626a4ce351e1217f47494d478082351623d852a9a8357ec2954d3f81ba038c70e4d3d981204843fa88131a3609a469e84e708e2393402f901a9a7b38dc7bb829f044d34be027809b146e34bc10b43e381ce3c1c7198f211d220f8c14f81a11a63657cb454d2f871628ba096c103025934b601c826900b222bc93a909f1cfe193402f4d2ba37a176c8df4d299ebe17947b14a19980234a42f28e2f1e3e28647924d29881a3d1a693cf610bca3d7268ed1b50bca421a68dd01f1f163944130829f2a12139a64ecc09007209a44579067193a3e0267dc46709cd337e073814719be048417f87f51d161f74a344cdf84d200e40a3812105fe1fd40bd87dd115e1934a3484e71c75336e7428e7d1c8211942734cd59fc6068477f4cc58542654a660c26900b222bc93a84712319327623884e69937022450940ed88e2177c076927498ff011c0d481a124ea11c47e94c5d98fe31747784c7f835206847ef4c5f949e00cc10598da98bb177c77d4c178d9a0d648e14c09829604fc7c24c018282053c7824bb788e2119c7a843e39d220224719423fa04e41f48358465085905be0a8823f02b203f45e18193176e12045178505249a07140e3817102de5c942898c0100da09dc1f14c0194fe4a2a5e4cf6916de3f8a5dbc0fd02b250fc295871108f62edc5574bc585fe0be44a94bc381fa05643968bc309021414afd93450a621c44c6d94e104ee008cb264bc3a87e14ac388847b31b609dcb3096c890d303f43968bc310d22aba5e1c52b0a621204289953a847f05440ca80f9047e12040ae843f0a0a1c445dbd34531b6538413b802301091b4e844841322c901061c48040847f06540c880952d9214aa0a8c151047e1b54369913304db2f0413648af809a36ca369c151065a1b4c07e88af1e7e44fc01f818d031239bc80180e3020a022c08f87f50fba02acb37849f155e44aa457cbb70da521a6bd587b88da7054411f8269065a22bc5e190491e7e44fc073814702421fd43ee85e52272120417f86d31cde51a4054849f011214140798ed88da757ec07c818b22561414801846b093e002a1dfc6d505de3a0c8ac897f0dc905461df815102920cb409087f50fba1fbc3f1823f0daa0bbc369886902b60bfc17c83030812103c5e28bc907a206243dc86e51ad63a0a5e4c193228e39c40e280a9040a0224a524bc5831a061c07a9147200a08140e781972c5e3b6a434c6d3077e05440a4832d02421fd43ee823f0daa0bbca1f87490e2241840c681891d0621a437246d3877e05440a4832d02421fd43ee87ef0fc603f401f818d178a1b4c240815b0a0a081424f819705fe0be41818409015e031473c81cf1c491b4e1df80fd047e1b4c36a943f2a8614ac388842b155e0d349a292652cca0bfc0bd86411b5a2f325e2c3bf176f2f0401f486981c60bfc6b543bf882a08fc1df8868975b2f040ca48698daa495c5e08bc88e9350fc38887b907a241821dfc15102920cb409087ef10d2105411f88af07a22edc181832d029204843fa83bf0fba1d2429287b91ca6421483184af1789261e23584e68e93052419681210fea1f743968531175a394c17f80a9015e022424f8ec301e62aba1dfc2690f72394c83f84710e920efc17f8986976f22bc1e8872d012657ec07c852b0a62120438487110e06145c2898505069a4d145db92650f6a40a4a8790632caa41b25e4c40f20992f1617f80ae82a30c0c11f86d517920f440a887b91eb505465e28bc90312063411f826901fa300471a8f0d006e022c60487110a260d34b92852b1ebe2abc0a88471093e4d1405592650fb265347944c09806e03f4396943f0a62056c5578205093e065c05596910fb63a4c26c81c91eaa3c240a1952c98032f045e4cbc5047e1b5401f840f1e812f1ebd58a892a2d00fe8308711287e056c39689770a621c1407e95fb040a14140c981c702e200fc651857e978b105411f8f1d0daa3c545e1c8af17830f443dc4bb781f214149a280b30d9a5aec1068a3700da08c25d6c7b5173f024c45848afa0c21c4421fc72d032a57ec298423f847e10fc1e888af208e451420691230f6a1e8489e85db228122be21f83d1047e10543dc90888c4b03e4282443f847e10fc82385738826446a21fc23f20a50db63dc87b72daa23d211fc32d047e3cf4136818d031239b4800913d01c60414045811f0fea1f74b4e966f093e12b4894913101fa2aba136c31b20c108fe11f80530e5a09b418d834d20c2082c1e8818d0312024c17f830308120db4a8687f50fba10fc1b48573142635ac0438d9f115d15ce3dc8e8a86db0db47198f0b1ec23da42b98f650f421ed22b9c1092a79111e3968977088d0db62048f4884db08fc196831b069a4184105826d031a0624118836d0292048420487f505fe1f7421f83670ae510fe73b995520150db6396809300a635dc7838e331ec2259c1b68155032e07245408e91087e2f4c29584811eb115ce72099551ee5111eb26943e86d72a24932423f847e0dac6f68deb02461cb418d896706ea1c0c4bb953b287d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46f48b28e1b095a0a8405787db0fe6133c0b78fe2810f00140c3818902a203b410880870daa08fc3dc87b72f560ad406b80dd01c649340e18e20856b2a2413486d505fe05ec326864b0c82139c5d28bcd1c7a3f2c2579803058e3f0a11fc0870daa00140c3818901da3d047ab8e2d05421ee43db97ab151205ec3258641174a2f342579803058e3d32043c00502a208440c480ed047e021c07587b7056a0c04219c4fd09cd0ad67da8fdb080a17647df87a11fbd084656d8210810f08fc0c3818902b21cb41968e091d02455c8d1821101c60a847e7950d14261fd4043800f01121f7440985331dd602bc850804f01de12bc13b808522fa117c4bb843309ce146462f825b217d08fe0c48f611e863d643db85d9080a3d943d08f488423024c0b7c96729190016076816f05de0014372925901ce054419682110daa09a47ad99490fea204c11f834721460ad47e884e70c9a089e17f8226856b10341ac916e847f03b40b7823e84231dcc92c400581da05bc92c80e702a20bbc196886f056a1b541348f5b1d06051c09087f5102606541a390a328e2089c0028210856b4964196823f068e0ad2437c0ed02de062c11f4773a356179c8de42b581ce3a2c7b4814705fe0c040028a3b2a1242aa11fc2b524b105be0b7823e8da71d7cab7879b021d05be0b78bac8c8f468c2ed91a68c73259c2bf460984ee636a0b7c093012a05bc3dc8adb2f5602dc4b382ea855f038c273416f81da0abc0b78bac856b1b4c36a841322b105be076816f055f496432386d5233e17948d2416f82de08fe5e0819082df03b4196818b012a50fcaa1852b0a2e146428982af2cce05bc36a823f24b23d6c304918a847f05bc13486d5287e144caa1852b2cce03b40a8832d0c720ad411f84670c123e0c18184e68c1300e413480e7028e50b211fc609230d05be36980ed02de50fc28995430a56599c0a8832d0c7208fa323c6470bce17a48d74647a34617948ce463986b21dcc1b642b59e2a104c7a0423f847e0ad401c890f028e1fd4180841322ae0ebc8a742b588263d0a157c05318bd05be07380eb20e903b60a882ef065a05bc1e8834701da056407e818d0312024c15a84810f7228bc282849f055e259cb9242af9b4237349a48d431bb2022c15742b582de03b40c4818d01fa05440ac834707a20cb4a1f95430a56145c289847b008228bcb33924d155e127c15a83e30f6a18e460087f50fba0c0c134886f0c8e5a747f8463984d22edc7848f5f1e4638d4024814532750f8ec0885d3131218e215ac0fd02b211ec517832d056a243c3f787fb14320f8c06e80e31c45286607e924d032e262426e96450f6a2862600c121099e052c7eb49b78c9619045e6486f9c8633ec73f43e3921e1fd440987ef0fc621bc24f83e30886098430082272c6a0a7c72d490f8242133c0a58fd490df1fbc3fa87e30fba0f8c323826119b5191e14f80ae87c73b1c7c88fef2abe422a15acf071eba38cc7908f271ea60514071829f08ca26da108c64d147503b6437815102de0f4407687b904223c741a382ef065a0f8c84482691d864084729953701ba022405487db0fe62044b0f811e842305440b783d101da057424087b9068e0cb4073886f056a00e40a381210fea08440798a9709ba13644878257115e46542ed919284230ad4196814702421fd401c886f0422039c0a8816f07a203b424087b9068e0bbc0498c0104d2016493a86550c8e05742bf947712ce4d245e64c01828e04843f787e301ce3354693490f865a051c09087f50fba141424f8e8b21560a7ca3442b590de08440a8816f07a203b40ae87b9068e0ad40738f091e463a4c71a81a101120a7c698486f82a203b40ae84810c371cb4afd8d3a842305440b783d101da1ee4108861a9037066cb45461b85de063c1ac8853081a51542ed917887c7057415ac389152d0846240872d2bf61a3c29840ed82a205bc1a3832d1a82084406b80f30a060ad407683e310de302409087f5193a14ac69e8601058d0f8e2c78f011e1e3c5c7138f1b1d1a0124132829f08e2051440d40ed87c60cb40a381210fea204c3f787e300720ad4108850301e6035c0b7958102a20d1c1e8872d287e14ac28b85132c02180430d8c0101da1354660890f0f6903b6134881301da305c63f8ea1034a3bba60bc2ff05f2089c0628ec498031cb430d8601065a30040cb8c5d0baa243c66a4c0185fe0be40628ec70602089a487c2ef0f42174c1b282ff05f207ec56743e382a205bc1a382b51a82084407983e304d2300428180d707a20cb4a1f852b0a2e580430087b91c6a3d7c7918059006e11c414f94b6856b305c108850301e601e40b78151068e0f44196943f2a8614ac28b85190a260d64b00890f06ba18043da90292cce4084761906d2112188c15a880c982f305c10880f301ae01e40b78d411a35349e17c80c51dfd346e196814702421fd40a8834707a250fcaa1852b0a32144c1ac890f06ba1ed4b338d2d19bf10348bd4c1782de0f4460b87b91e39305e108807902de35040a883d1287e063c28994ab182e1ed469444d7808e3a72108cd4502a205bc6a08d472b020d141a383cb07a21cb419685050a5a024caa1852b031e12f43dc821109ae302409087f510de41fc7c690211ca6038cb1c486f9ca2038c68d44d78a0a1c243dc85130a2e4d1424f832d09ae) (ReplayFast.packedGroup 6 0x50fc3888005010209b41e886090f7218aa08cc1192121182613a827b069909b6304906081030014040862b010202bc406826d079650fc28987092a8614acac0872d01260c24b25830f01e201a407b818f10ca25242ea81dd02e228dc147897c92932b34a44937d20ed219636796f30f4e5064166966713dd09b6a1f87110a5606540c898db08620254136480d810200148e0862a8f6317948874081815e2f04040470d8242258c3fa46df81c2036c70f46dd9c565a44747443b833a25ca040d43f0e2214ac0ca819131b60254040843104db09b403e843b148510c6011806929c24d14521426d8a2e021451b80b50456110a040c1950a56020403c8bc70f71089e79c8fa71cd2284c0448ed4823358d485840af800a0cb408c822704fe0c2413685130862056436e8f39221e5a9429580af221211fca85955d031a052c8488ed51cd204843fa87f70fba5354b6290b1220203f451746dd8f722f04544951f015d10c6136851302320c24113800508625a9c315d03d221e17948844431978210c2307c6df0cd21b72218c26d0a26089cb5380ae84db0464184822701260014a1f951f0e5627444588aa10f62378a113c11901260014196822707a20c2413687090e22145c28c8513135a0d34a85852b090a199c33286010c1e08aca9d87690f62435c79c90f3029204843fa8865086243dc02a862b0e191da669086c70e1b2f3401946f98d3e1c5c95843bfa1ae40f420590ea8233046424283bf0e22144c4d686670cca1be49ea834c8df3144c242860f045654ec60043bf82321214158872d01260cb4298950b04da5cdc9e7860113a218844588aa104a61ec46ec880d1b990b9687b8f391ffa3e9cb189110856b40f4130d10f047f179c88042278e5a41841a48711077d0466049943f0a561c24388847f2a1626b4333866512921834bcb86cb146e026405180a481970bfc17c8b6c80e3394c78e8a131f19001600282b50196144cb5380cb0a2a144c28c85170e061c4400282b504fe08fcc5d852b015e10ac23f950b23fa0ed4b9b98d902320564aae870d15024c5407e80710df22dca038d79711ca471412985d500e104662958005056a11fcb9b860d015e63641da827f23fa542c21580cb0a2a08fcc5d822716e604642d48a3a844f1c44bcb8c0081970c6c15a8227000a08fcc5d82ef0e5a50fc298951f0e56542c22080cb0ed22dcc55087612692628470a4227800a50fc15a951f0c021cac11f872d065a14c4a858aa11af236ec6e6814704c204843fa8813044d032e00282b52a161cac365815d090a0bbcc6d8ac5079625246998aa104a61a5417380cb05c9252602a91c48c5b347c28242b59292001428982b5090a54ec316470d8a662f12316c9490e220d3400289ad056a1214333822b0c1e1994289870d0e061c246008bc5146e30240c78099016218b49638084981312140b89651014618b41ba4c018e1a1c0c38486cb0a6628dc5e6c0990146063a340c6810d26132a5dbd36d0e3a4d0a562c72d135a494c332426d8e5a09b429846f982321be451dc8793141286643c895b85f22da24a6c2ff15c1252618d80050e5a0efc1a6490f80d2293a437c05f2a2518ee79f8fb11cde326c76c45338d965f52239d00f20ee06647e844718826103c82443bfaa1614c215ac005056a1c441a6950b0a550ad6002826d28990a76899841520ed09b6a85895a847f2f04002826d047e02bc002423faa3e054654487b8813b013c04e820d146d04665b9869f0ee223ec43a82ff05f22da45b684fb2de9027e149809f05cd03b606e8eba815f50fc29587112a16636a02fc3210e2202cc523400585de0cb40a880ed00be02bc372800502321b547ad8e83020a038c08f87f50fba0efc6b5834728e104661968e8b1ed2038c082811f0fea1f746b5897f053e42ac1a39164800b03b402f82ef015e1b940a8800502b20cb40c680f5047e1b541348f5b0072041408f87f5102611cc7e8813f02320a7413b8a7f056a462a14ed1591eb61cb4c6d829d2145046611f86d5015e03b47ad84731fa2012401c826900be0bbc372832d233e11c4181811888e70cb411f86d5015e03b47ad805f05de1b94082811f0fea204c002818d22b203d40a8805108e614cc13b8359158a111ca29916f23161c0c1ae8391219618eccab4533a2b23d6c43790a288e73834396809302b250fcaa1852b0e221464289894d2bae0d740e4966709d908fe00280f5031a03b402f82ef015e1b940a88159065a3da4082811f0fea204c432823f08e646ac07591bd1fc6243c13b8a7f232e118c4a484e7230a096c23e8532921f45947b4872d31b642ac14ec711053a58744bb8533945e432a239c23f065a03b40578f6900be0bbc3728105023e1fd44328813000a03d40c6815100a211cc8de8533121e09dcb268ac508fa465c4a49184921f45947b490ab10df0a74b0e835d219514ce22f804088e703b405791aa847f03b405791ab237a178c8db40af847e0014396818d01ea02ba15ac303115d0196bd58a8900c908fe02f8bc1032502be3dc97ab151202dc01494e10e2214c44bb8bc6810f0154239808480bf0544002815901da06240c38093010e02bc36a82691eb63a0c706915901c60a840b78fd109ce284c22f84670c9a02248c5805f1dda015485180ef04ee0212057c093065a3a2c7b480e32356)) (q (ReplayFast.packedGroup 6 0x294c23d84810a55021e0028119023e14ac23d80fd000a0cb4282849f010e3b5479c96c1293205c208fc52b08f603f400285051cd2021ebd595430a561d243da8159249a021c1f1411981fa0cb40ad84810a0a081424f819702325a441168e8e823338aca508e3880cb002c040972f007e001408f819300ca50fc388906102de09b41968005287e144ca4681710fea1f7408c800502b250fc289948d065a05c43f787e304e2084410281972d1509c67688ecf0bc63b4a108c07d065a00140b887f50fba50fc28b852b2d82127c22189d10f7105be7328e610bc6398a032c00b007e047c0c980812e5e024c00280650422378c0b74065800a002c040972f015e00fc08f819300ca1cb41908197038e09c41b587b911ea4b4c9014321800a02bc005803f01025cbc08f819300ca0c8479c836b82321f6c3f9950d1f4d0c86005815b040a01f40498adb0c710c7e237826b09cd01960498e671a6a39a40b7806504be099472c8e5506d61ee2136cf331e62178c79a411f801600fc040972f023d05c6a86812102963e8a08fc18907a200140b883d1015e001419687b9023d05c63dc8e68810300fc005808300da01ec03f8081063e064c1368711064208142828171148d0c7e005803f01020c7c03f807b010600141028505032e127c5e0843f9daa5a44734431f80f601b404183090c120ad43888321031214140528a468103020418d826c856b09d413d834884e33cc479a84ad0db908b6a508e98823f1b9479c8105023e1fd43ee811880cb019471541199daa4404b62910e8103002c0c4803f015e00141968bc119821b9479c91011daa39a48878105171e5b12032ce1f1cce398471c80df16fd00fe005818d015e01945e1803e80cb002c07a818d00be0204bd58065016e636c00f8711088d0206005805f2e5e03d40c3818d015e001419687b90dca3ce4082811f0fde1f8c08c943f0e224184040924c8233056c1028081832e4404b948ed480bf002c07a8187031a02bc002872d065a020c036826d0e22017c2989517178e1804116834904e209ec3dc86e51e72041408f87f510260462005c0af00160c7c0ca818f07a20ad404d84250102065412b807b010602bc002832d0a0a127c26c8bc121ee39a481e8f39103e444a218c43101c203a473044319c8e03948194081815e002c18f819507a20ad40c7809b084a02042188005178210fa212c06d0e5a024c18482750c121c2c3888321148e293c298861d084a1adc16b42b5863e020415a8cdb032a063c0028bc118bd0ad618f800b000a0ad45d68cdb00f6020c282849f1daa39a481e85fd1f4d24ce51c92428c573ad47238f7b0c5640ba36fc6df1d6a036472342b5863e06540058081015e001469582b4894f346c6938d1e856b01fc0418093056a15fc4b1832d193a24cc2534d2b863e2eb2694cac51d75349e07280df1c39347e72580d91d75346e07080e901b6388224dc49b1e55186e3dc82e4863f00140058cdb063e0ad403f80830c36020218fc00b17820c7a66dc00b19830c6c3044c7f9fda3b0c0d68f8c863f01ec036826d00be290a005c081015e00140058195031e0c7c5d68c7f08625d7c21fcf39065a440481e8fa701d210fc26744318136013c1e5810d2cfe214c0ea8555086131feb2584dd18b9300687f88af21e90c7e0058195010202bc0028c0118fe0c7c049832d056a0c3c03e80d705d6258c2538c9da0ee394c7c690851d86133ca4c96c4894f00e418482b123820164196814702421fd4253820d19aa11bc93a829b04d664041a38dcd12cd129e0a381210fde1f8c5b784a70bce3f7218fcc7f1802002c0c78081000a317c187807d031e214c0ab857f063e41dc84385d921090c7e4298093065a0c7c0a381210fea1f744b38e151a863834b628d5a863f3d9c7498e351ec60c7c7ad4c7f9802002c040964b000a063c62f8c7f207a0014196814702421fbc3f18ed51cd23e9c06d80890342030263fc0051e71317e4298c5da07a305e8878c098bb64442600c00b17592f36819903b1ef62dfe23784e6959b011c01c8e371f163e1c7be96c502922dfa562c9e120ad28eeb118e9e935b5b142378049028609ac9924865a1aa102c874470d9f32102c7ce449b88163cb221fc7f5028e44048898e691f4e11bc0249559053609ac848834721ad10c60c285150936166218fc4ad29d508c6081846f32c1083677681a11fa107be0a681411e0503e61ff81ee8017020400288a9135a002c07c815d152e0ad207cc0af0016544c9a28865000a02044d688a90e5a0d34118820d056a024cafd94d30a621c24269400b800a02bc04089ad11520cb4005815d063e0d1c15a80f914fe40f479c91131daa424487b814701b61c3218fc0810016057400280af135a22a415a843f01f2120438884310109002e00280af010226b4454831f03160ad404080af000a1cb4afd80f9090214c42828711093e4d141a69265207a3ce488990f31ffa3b54564846b01b6002a4d6cbc11359284e509910b0bc243ea509c5e70bb643f24d6c0930f722b6cbd5896705d6290a4bec97512e50c7e0c88095063d258e78e8f630bce3d6a4a4d4c1297a3b3a487c5e71da521be79a8f310bce3c42432c04f10dd0c7e396834920c21c4418f853104624d1421c890f1485203640690f9220520362f485e521f518ae0db96908103) (q (ReplayFast.packedGroup 6 0x470433382d780660404067815103de21bc08d87ef0fc61fec062890f1475054607389488163002421a80b3016a149c23e8525000a02c40ae82d701261d7c3cd967a816301e40048435016612fc220852708fa149400287b930d60f3c058807f2382199c11b8151019e284a0a8c4bb097e024c3af879f0f365e14389821505320b7427840b1812611f40a8857e80f31d7c04985270a4a01e43cc871300121e74bc282150f4210d426184bb016612fc05a844108fa00143dc986b03160f3c14c80b1045b057416b40b18ebe024c29385250f321c4c3b387a108fa08b40ce816f05b65a6c272806324ce02c20cec97b033a3aa40db8f6a845b1d7c04985270a4a1e6438982150ece11f44d9807f00d604f42be91c10cce00cc08085d305b2499c11684e505b602c619a84ff01610b663858f14845b03b41168bcd0fa2253427e865520e90b5e1c68a2f0e820de40368a5e82df0b5c1844079801210d405980930a4e149403c81518e7e27e407bcca314bd01e600484410a4e11f4292857f00fe05743338441000a01fc11b843500f103b6076894880f304f4035807f01661ee48e0986b079e01e4a8a91c30f2e1b3c48940b1885a05ba03cd26701261d7c3cf879b2f0a1c4c10a829905b200cc16e83351596040438584d3297a1f42004c0930a4e149400482eb13f202c4034807b00f2187423e80052c2a03dc33384390126149c2928a5f13f103de3dc800527f21cfcafd9295058e15a43d080cf85de10542068231223d0026293847d000a033c0044079abf6187403c80cf01ee0bac2e68a12819f024c23e875f2a2e183436696f680f3544c29280050fee03dc1758079019e0bac39f807b08fa00143dc961506da23d4544854b06ca4fac48940cf8e7e1e842b48151058d01e6002861d0fee03dca8995fb08fa062c0678a130f4203dc03c96150e1a2dbc24d47f78a4e11f4004c0090f711da61fe81848c731d7c3cd839f0e2510b621690651f063c5467d90748c3b001430e96ab0c3a1ee4049852708fa149431c807b00d202c4175866713f210e452f4639aa16024c23e875f016e290ca8b802b0052009c3bc876901325d8c31c461d8f72544cafd861d05de149c23e8525000a0024b0a926710250026ab18a432a2e1fdc3bc92952c660022409c09308fa01ec17589f910260b1c434d3f92529204e175873f00f203b42b487a1085a3e0c78a8ebb158a2dba216c6d508591fde049875f016e290c9389517012e1de494a86992bee18e2076c0eb01d9187600287f70a4e11f429295fb04ae024c3af861d1026199c8fe84390c1a348436392530132297a409c05d207605bcafb925e8fef1fdc23e95fb0c3a3c447bd84332065187607b97a50c391fde3fb80d72c92544cbd289488fef035cb24847d01ae204c30ec7b92e1a4a54a8b41ef828e07ba054c2ff05f20cc201fc089006e1f3c30e87db05e602a2008c4f70fee00fc27380111c71207e1cf83d28023139c0088f9e885b10b4231906a9027544c4a447f788d211bc8784749a24e3ea4898846b04d2139a385cf110daa3c6a35bc4f7085a1b545e645738bce4342118c74902321adc074870b031608c436a857284633e6484690d5009208c23a4cf2b0daa3cf2385c6b702321b7436a85e722791b760748f99211a43547fa804904ca11bc6b046b7a0561b5482346578daa284a324c3fb06dd18e63cf836e8c1312ec26183090d9e182230ec9390fc653ba30dd05f09ce3e0a304c75f0d320b241b74335acce57ec8328f831e2a40fc83a9019204a119ca8684e7066a546c3fb45fd84c609ac2f390a6845b0124116426f80a609bc04244d389ee417c23784632cce41aa223c4471e32163c7468f011c4e3c4c4d68f1a888f037c0748e8c863f13dc25384472a1a1fd43ee84d3063e410c72496c51d6d134e8418ec12d8a3942223c4f7094e2b3474b443b87460f4a212c0ef02a6653a1f1ced51ffa06b47d3436bad1652fc722434da07a3b540d08fa6864340f40cc8fa685cb14e4a6c427193923b8c82e81a11f8109b67b396211fc108b60238e9684231b34c08941882e300e46eb416f9e22408c81d825f1799026e04d81d90309047e15d8330823305240a3813f1ef9033e21d87a112f9010679890ff21da43340208fa0815f195c32786491a09027618d98da80e33b0c729808900e1021e02788a6807f3cc479b8e2b1e5600fc797406580a6021202fc431206640c482f902b1e22499c7238149002101061358986807f0534135846b002100660ce8abb034e068c74a400b8a6225dcb7e8084800b0064005803f01de017c434943f0a5611ec26c87110e12024c0028aaf097a1374269809d129e0d34c99804105c9006602f800b007e03bc02780af000a056c2408019040a14140e181d103925eac26c80cf084a186a02fc005010e017c0329101221e178c884406580be550c005803f01de1d24926898903a2019202dc0e500b63fea02fc087001600fc077804f000a1cb40ad805f14fe02144bb8703040a070c0e881cf03920b94032cbc106d9016e045805b01ca43ec7d090f500ca43f202fc05f04ae002c0ad8087007e03bc0578005040a070c0e4819317823ce4734910122263e9c0728b7e810f002c01f80ef19820c3a040c0812356119c8c5408188de118c8cb4065836253b201fc03f00160204b978065010e) (ReplayFast.packedGroup 6 0x191e52790608c7306540c9862f82b65a32118c0490461187ebf28491081a448230ec0832aad186e0a68222888f2cac3258b248053057401440cf819e111a24ac8b12c2907be51b8494823307bc08c45fda92a54ac2bf45f98ea21b843a945698be617d468444d3aec618bc109871284534efc1148abc892b1ca4c8b8032885359c4b30818480fb28e42774009937210a4004815b000a0814049807d00f603f407786cd09a6144c2e698890f7213c49bb891d0e4a12544fc853110d2110a269c009098b26e4b1b44c385fe0be45b244298012056c214854f1372510225dd8c30c963142214c00902b626e4582820501fa03bc276435585f22372014d6130afd00260148009000a0d54b0987b90d1e5e321aac75f0a4a149c0498354845b055cb0981390afd083e0198a370851033e269911f080e445a02fc005042900a600480290f321d7c3dc87250126174cb35402980be002400280290bf2033c0ab84852c1209e433387290da6144c10740cf800a017c00480290bf257dcbcd80ce842b0f4c0c8402980be545427f8028819f1ee439280cf0ad1017e004805f0bfa055c1168513042a14c2116c0930da6085639287b880bf17f4a8a80290cba1ca426140298bfa263c3d686cf0d1619f419a80090f721c9498f8531042a144cb36868f010612041b889d7098a00a405b822d0976017a2fec00902ae11f42fc85fc805704e401546178d3e1a8cc514609941e346468345f98126149c0ab875f0f36265c36940118e3e6482004c005002200240ae827707190026002801100121e842fc42d980520b62004c011000a00242fcd5f706dd15a639282370a62020c03f959089ff121499640cfa77e1214067420f8f361d7c2fc8713041e1ee413ec6b12eb5002600880090f36001419a95f706e90026008800508fa0024b4d827d0afe01fc11b427d802200243a086172a2a024c293875f0f5a5464367820f04f9002604980110ebe00143cd95190ece00440048195031e024c293875f0f36149431c83fd0f3e185c329941889af07ec1b64431886215a2269c40b0822451a24dc1a303423b7a008c01100120652118c04d09ad046608c8f0102863c4a108c865081a105489140f7890a199c031807f0935004600480110f421e643dc8779079e03da07cd1c101f103de3928093031e1d7cc9882108023134c004819500220024304875f000a5aac0ae91ef2c2a584c3dc857f0e4a1de4289967d09fe35f407b8657046118260ae875f0a4a11f429380932cfa17f6b4d857e888f415c81f840320990c7e18f84468b33012c0248f788ae7045404d443181ce10c22b4c43101d6038c72540118022134e36691c2885b10b434e868d176e2d7a116c4c70976284a10ad1c1042900ae015978e842b0c2436787ad0e7e03e617591e30afd03de07c8646802303dc00487b9045a004424286670cba01fc10a96a4845b0f3c0ca40f98bc2179c8dc40118f721c943cd879f01ee00243af81950126063c3bc8115014603e426985310a261454b36818503b25fcc27f84c7094e08b425d81ef008200442fe857289ff120431644d3831e024c3af80a3022a149423e87692b3a166207cc0930ebe368c18482c901f21a64a0c8515282225dcb34853089874afc30f44bf800a0f4a07bc0f72a2a5a6c3dc86e9252903de39480f73236187a07bc79b0f3e17e4004875f087254640c787b90d62028c07b806b14bd12ee06582f905fe2da45b584f316e103de3cf85f90012063c3af87b90d62028c3cd9519087211f429280f70afd0db61b68b4b0c8a2d1a24dc477273d10f624684ee885b2d345a58b3b168e1694614419d8ba6586a00cc01903390db632594ae866b1bf450e42d9805a0612123c5a30b522d0a118ce030bb63812058c741122500260588005001203b6b09815d1365002605887a10f721c943cc8009130214c2058c009000a02c4b0987b902ba1c9469d40b3ae3e1ee2058c0ed009e02c405980090ebe1ee439286b5131e14c40498711146e1b3424682470d3103b605880090f721c9435a8531012603b428982d9000a0cd40418485090210f45098151046e08c219ac5310a261c44049833481db144c16c836d090a1204076822c86db144c3888335931e02cc3af857f00d628dc99d86cd048e0dda16cc8a92382020c2bf40b1aa2663bc058422d845a0b62118c41504621d2479d42dd83523a5216dc2f932090b5e56a8b2b165a2bf4351870e845b417c93386b70c3502c600487b90e4a02c40c585312cda290a10ac5133111033e332865d04f25fea058c7b90e4a189400480b12a2a1d7c29887110e06144c9c784ec81631ee4004875f0f3e1c9404985310a260bacb7b8779032101e674f89e11f71002605887a1001210d405980b508fa001411680090166024c3af80b10f3a5e1429385250f321c4c10a87b930d60f3c14c818b000a11043b387a100f210d426184bb097e11f416b804f02de0b6c019810109ca018c56481ff019e07bc437803902361fd460086dd075e205216bc0090166024c3af80b10f3a5e1429385250f321c4c10a87b930d60f3c14c818b0f4201e400c82b1000a11043af80930a4e14943898767086a02cc25f847d05ba152c031833505c6014c16b433588fa110425f80b3086a1d7c04985270a4a1c4c002876705ba15f405a826f0c110b762bf807f00d6)))) (q (q (ReplayFast.packedGroup 6 0x1c949dd853108860b1c0188235001604e4b2787430cba1e6c372879f0bfa016c0828b6f0ca620142ec94708017261c01581d909d6080c9dd857d0a261c9400582570a620b1c2bd96fb0a9e074c0e8823106de203c040475187e60f4a275c987275a0764015922b032e173c9d2800509d610fc0e4894912c609b221fd3ad000a13ac24f922b032e204c32b843e89d74a4c1e941ed858e13aa0ecc02b031d07560f3854f03d900ae01581d50386261c0ec819712f500ae0ba818b031215ec4c389b727764eb439285130a62110c0b987510056089c62e475182e600140cb885303ba51543a88948936f05cc25f462d8902141435a862c92233a1c7b18ef91fba244446d43bf85ee0efa4d9cfa71a6e3ce24d6c5cf09d9269e3bb87b8930f00243db49818ec6517a4b1d76d0b5e032a467c08f119d1d461e983a1275a0d943a847f99ffa3ce487b87f921e5253e84385e72351253676196911ca5244e11f903c8c37421c8a1911123064654073861a844f0b7c113490f893e1e7c69285fc914f44fc887840922ed1fae2fe86e50f3e243ca7c84ad01ca1faa432d1a92a624442423cefd2d223a22409c8131df103e607c8f5a8f4f62dc2ea47a58da2618cb8240818bfa1b9408280808f471ca49f9477387be0f6c5f6470f8126063cbc295128e1b4a7495688b48dab57dc9fc83708ca73e947e686d51fbd084e02982130ca500fe233803e8dbf55d436d419f8d3a1a8c0bd40f781ee3fb47c681b1210d03de07b8199033e3f8231ccfe90f49184613a9373108d17ee1b6842c8ae71e6c37485e70e19149624292e289cf06a40d28ea6897b03d4b4944ab81be03ac76a44a79f1a421c0dc8ec2886b26dc0bd442da28a4e4c889405b81c6016a040c79f0bfa020421680e301ca4402216c4e709563ec21d3c69f2dd6648216fc8a70dbd06760a3814d1e7d03de7ba81a52025010602080092a7d02be24084c68137646482a40418012026c0ce8041012602bc00289130d8e1d7c30e80f7091a1acc911821194ea1a620edc8651fc501062e9809b0082214c004875f05d6187404980af275a12340ed84812e4a57ec260857f0d9a263c34c815d0f4e0ea40c5830f05bd076e004861d05d6026c0208853030e0c3c3cd86e90bfa25342f380f9ac423f42057c04105d6025404dc0410012026c05780f91226222c489848509ba076c26382110a4a13941d393eb0c22494a07cc041015e137404d84c708fa54ec0ca80930ebe149c2e380f90f460e8c2b940f98012010405781db0b8e026c26e9541098e4d1423e953b032a0ed427298030856214c3d3872f00124eb42b580f9085a1ba426b870b034645ea057c09b008200242e980af090a244ca9d888b0d8e1cf40ca83a30422135407b863d000a57dc911421192261cf436385fb0ebe03dc26386b30c225faca0c40af8136174c0208853001215ac10880af2e4a13540ca9803275a001436685c7087610d2223c4bd0a4e506221ac3b5275a1e9c397898f085609c4216c36d085902be04d8041088e065400493ad000a10ec108809b098e11f42bf815d086a0024020844710a6222c5058271015d111ea9d847d098d08469a2809a8163335484440af894e02c4057894f0e1e179c18f40b19fc658847b4409b92c627d4020885300121d7c1758005016218e41d087250c5e00a407c8093277603dc10887a3022a171c04d89ef058e1ba44a684a9088e1dca108d3bb01ee1ba444584d7042118e600282eb12c60f4c31c497da7820db2058c0050c3a0104429800903ba222c01480b092f70bdc4a449739ca64214256907692c70024a40494f9d0e42147ee8f63010255624a6c6e919aa0d3436a820c844f0bfc11349499f4e11c6b108f3885bf4e1c16f84710699083610690769227121433282792d85243e09f81491f6120e624697048f4b0b6c88740b59072444a020c00900824eb42e980050f4a02d4b49947d042922c635d86bf15e10676472819c8f4b1b3400487a5031d229e0738d3e90df3f8c434cfa710cb1b547e84839a162188c87b48158daa45ea32ad101218244cc7e886551dd9003606e800c8cab037432a404180820644a9d93ed0c3a0bac002800900525a4c0e681d30161204eb488e868fef29142d18a7288e73bb480781ad1fa10c8637486e5033211cc19086d51fc51eb65958645164d1e7e7348e8b0daa3a0a058c8e501611c2e26b8fe28bfb1e7c79c4041801201042fe861d1152063a2fec7a50d9e17f2020c70b0e4a00243bd867d0f4a27d4020847702a35e7c4f7404180121c2c4fa87250ef619f43d293bb01ee0bac2bf815702ba1e6c37493bb031e544ca8b81510bce0a7402047a5aa760bac23e898f0f4a5a4a3cfcf690daa3d6a385c00500121c2a3cdd1a5221e1b548de476798fe1d9c75881a11ee91e5eb488ed48ed363e4889476783360664753475392e61d4c0cd81991d31091e1238b2d0b4a2c8a3a9ceb5035a3dea3a8c0cb0b4628623a4ced51cd23e9cab58ffc8e1f3f447ad808109cd1c3614e91008c773c7420a8f3e86430c847fe4227844e01c420a863a8e1751f41e946e9a4b240f236ec6bb01911b4e2d289a68d6f3e1c0db8ebc8d1f12349de465796e6169406544cb891a1ad426546558286003204ac095016d0d261a490608ca7123c558820e899303bc17483650d2e13221a4c8390691) (ReplayFast.packedGroup 6 0x1204aa7848d0a9e154c0ab875d0d6a0c240b7924282af002c240821501fe055c13780511496154c2a785550a92553c24683092486089c00283d30646260446f42278dfa0dc210ac5530a9e002c240954f091a0c24169924283bf1a7c9ce877083b342ec15982b71d95073e2318a48833b06740d5c1ab035e06cc75341ab9d6206dc7ba419d9dc63f040d6900c831f1ebc515849d034a0b72086d8b516bd03e646d844b100103de07b84dd18fd03ce1968d3681534cbc276400b8126002a038c4850a265bec3d181d880b7016c253405faa824ccc333865d04e618f202dc4e72ea900fe26d8446805715f42bd934528ee18e2005c02b0a9e2c1401f805b0016544c276400b8056055c58285550a92261c005805f000a01c408680a903b253441e940a98eba4eec39283a12bf2229432e40718056153c01f8b05001601c40c7405f80562c142a7803f0016261c3cd886500be01c6b4a84ec80bf176c374405b805600fc4c3805b031a017c34781d880bf153c4c3822c80b74eb42aa84c70d025464191896707a500fe0158b0502ae153c2aa8549001601c4b2480f3039e00fc0ec891d0e52203c96a403f80562c142a780712c9203cc06b8987274a1204312805b239a002cac58051000a585402f810d007e06f41d1840105b224ca01fc059048e31748428e87237a3be48c9819d04d200fa038c9870056153c582815700b64734005958b0a6a127c0028071031657ec25c84c1266608540ec899d010251dc26b91bd0cae444a038c02b02ae03e4015815700162c144c380052b1614d49a2807106b20e341ae827725aa02a426b836d20ba40a4810906d07ba08241f440a9a112337c88940718056055c240934500162c144c3854f000a017c24f91cd2b16014429a80710a0651dc042825703be149c04080a90c36135c1d181ab22f5077e086854f0aaa15244c0982b039e265c0de4071a68a002c4c3958b28ee17ea02fd58b031d016e9d68725102a5922015c987001600ac02f818d2d2a056cb4981890af6144c002807b00d25854113805b123a51d439485312a16183422d86c925aa622453284ef09a649a424c81ef06560f4a02fc05f0056261c005822700e212142be81df031608dca898766846f08dc7ee8b6f1ec508de8e6824683bf0014b558987031e608c29a856b0016261cb5581df086208dc2f38f8d207a412478e8267086508de7e89077034610ec8b741df8c7e0b5c254950b03be13ec14e4071805601c2113c02b130e4eec0ec8071930e14d443785fd2a1a1fbc3fd812c80bf00ac4c3800b00be0634b4a815b2d2606242bd800500f65854999947500b71e6c02d87eb08e5017e038805e81f34ccc0ec405f8056261c9d6886f0af615f4002805f03160c845b785fc80bf144c374879b098e243c29386e50bb621942a6898107a500ae4c3800b0902562c02f86252c92473403d966d01e60014941802b1bde03e40ec891d27761ca43a182470e26207c13840f980564734a3b842d01f2091c113834c81f34eec21a823709ae54da02fc05f00e3076428987a280bf017c0c589870016144c2be87a3090251dc31c807109ba2a5c26c80f904ae41b47c690891ca640f478e8467055d01c616f80b1069a135c17f80708c730db45e440f98e16135c0d291be80bf03e44c3800b0a6a063c25c84c1239a18e44ce805e8c73586c31c86571ffa40f47d394d91da921a6a6c8efe902b1dec07992e6901f043cafc48058d7a27a2022c71100891fe61478a868f5f057c4ba479f8d461eba3a4c6a113b5011e02389388cab0f7c99f465387764fc2096c13f025918ee44f89848c5b1c8ca2245738b9e64aa290c719316113ae070895c887f1d8429042f78e862982062c7e7018906a60d281a91d4508ce40a916e823f047c875402ba10a3f749f7802a846327bc2a584f0845b1e6c11886e883bf42444d9894121ad076e1ee8232815318b41e94081a0da591c831400b801602a42bd808102ba065c0ed8005045a59d42fe8b6f10d22f220edc4d90b9e00141168a0c8153024c28989a70f6e27e41a9969a8103002c0ae81970af602a44c38189000a6154116967503b617f45b7808110ca554c91c89631f4d02062bd81970b5602044a441db8152261c0c4818d0af610fcb7d41d59af234dc6c740a980160014054818b0b9e08b40f440a9800a02a40ea818f02e60f4a0eac513275a4eec392877b0a6219f434185cf058e13d2054d7ef0f6d00ae743910f01523be2005c00b031a00aa040c5fd10ca2dbc2a781da8057261cc11898709d615ec2be802b1226065c17b863b03be2dbc7c684151f6100ae015898709d648ac0ea857312260014040457389d615ec289898700164eb49dd87250a62545c03d94750ae513ae005818d130e608c005857b0c4a261c9d6802b093e57ec915865309b2034c2754653801615ec3128987275a00acafd85cf093e12e491581e90aa662f4275c657207a06743fc426da912253c2ec85db20ed08c62ed886483b351d432e827325a9073e344869309e903e64c393ac801707644c3857b032e13acb7d85cf0016073c0e480f904da1764453400b827200ac2be857b130e076427582030016173c00296fb245614d40f881971222016c40786550e9202061e983f30cad016e2fe87eb16de3f42005c1d90056261c27580050af65bec2be8513032e)) (q (ReplayFast.packedGroup 6 0x43ac85882bb1da9159687b8ed521e61fb47fe45298bc6179c82042c78aca0b1c29446ffa8761bdc37d85628987130cbe746fd98b2124a108d5b304f21acc10846f984b625420c1c1832fbd1ba610f86a905591b96398838106260f6cae095328d6f01b4035838d113d1a4e2d684fb0f11187e1ef861f23b260ba348d40311191a3e99088d111c619acc60468bb1ea4c820efc3e503be62b2343c7310e2e28d20c1c18312051a0627b97908ccf524c6034657ac2628ba31ec879174518e65b68c0d17c6303c2cf8c0a8c4b0c24875461f87be4cf22fed3bf19310aae35182f305060aaa243d5b10db6029c24398c68a676354bfc44578e8a14cc22b4135b2160f6c09a88f724f617f230dc6c5096518468e280c88c1b1cc4c1746098e36235a2fec5832f5d172e35985ca8a1717dc28588d88bf70f5c41445eb912623f4a4745e98a2e50da2e5c4410e525d6a2bed15d1f6e14e48b14555a6da1db4356817a8aa7191437c455189ee183a293c7610a2a2a82292c5cb2cf1147614883068a0f0f6ca8e87828973502ca12401b87ae006a119c23321d5127624e85d70971066e0cd96908a07097413390b089eb28dc97244f193765622277d8d325c913b613b822e89d32e542b78b8a89cf439c8a4840f2241138e045808f1c4912e625c910a869b0d343da44df803e008c14c8376880f2d64870840721d5135e46795df2cb106860d086b7302d134e19c94a0898f46c47ee853b2325130621388ac897344142f29038894f57dc53a971c893b442c88185df206d1266381852889231ad4bf54473901a52d481985e32069111e129836e8877111c21d85e30bca415a225c72d2b51111e21d916b0bce416221dd17122da17a482d44338e2e516a165c7312af61d32164c2c9059510c616392ea885b142443b43e9830628f216ec5070a590ace15982dc879b2c7c1dc8ae487670bfc1e1841a874b1454972439f87b62c621a6c7b70f010caea6398f28653104420396290e9d0c8634f86bd29c50b5e38f8804859b0b34a4242af855e0b5a18fc6ad29c50b7e90b931915550b768ad90510bd24552165c2cb05ba177c2f09198859741e484085dd20e10b2616582c885670acc2f285e722a50b768d085e923590b5e84291b10bbe46ea16ac51505a71e9c2cd42cda81e41fc2f1907685930b244d8907a855f0abc68e42cb8bae176c2ec906e859317942f3919a856f17a489a42b3a09e178c82642af8bae176c83f429d87be4d04c1d426f8922187c821426d87b21a1a123c3f906dd08c639883db062662648ef422dab4648644444215864608541b9421789ba1d9a10ac15d2c2a584c5178700841f3f247f186231f2d069e8ca91bf0c4643220d0c1a70346068477041a79f76069c75140af88fa02ba106c92b0bd507c6124836e807f16dc01f41df8f825b820b7c04f00aa13b208ed28f015903c61f081fb13fe4b82054c5a5015103461ed83df15cd02c63b883cd0edd02a6c8583db0b5e02b4c8e89050b124c6408e408787ae62b2040c5ed0f8a18c202fc905015900fe2d78b3e8017024c005402ba63a1dea005c02b00160f4418492a9007e0b4cc10805f00160c2401f80d3046e261c136405f8a9e0dba01fc02b130e1c943bd86830cfa00fc118405bad8253cc478402b8016017c11b805b010215342a5857b0afa0014015804f01e213a4271808704de09d418482cb01a20f4c3b180a902ee0e9410b9519041d02a63b182cb009e237c194832b0e1e083a015c0810b82152c2a7805b2d361ed4005805f046e00fc29a82710152062c0158247122102a600283092e0a1a5c0f583d306520d041d9408180b65a6c3da800b00be0aba02dc00b00be08dc01f83b50ad614d402d85ab0a9e15342a585cd0b821ed418482d3045a20e4002852508761d9c04082470f5a043427d81de80b7002c02f8237007e14d400287b906121b4416982cd09da13c496a85530aa21a0c349852507a610ec02d839f010254644be405f801605bc2e7803f135a154c02f80a9031207c202fc00b000a0a72015c00b031608dc2a5854d0a9e15f400291ef0af600fc10a933300be00ac31a820d0162135c18f42af846e09b601f826c853b1d44184423782b6220a116c2d5059a18f210ac68b0cfa609a0d4c69f256d03fe39f87a8807f002c240954f091a00fc35a80ff2d3647da0abc7b7273503fe3ae830901ef0b2416a8698807f03dcac5800b090200fcb4d87b502ae553c07f81a909ba09c42be826f25aa08520d4c00b0902553c07b958b007e055c24680ff0352013c26c84df045a14949a2857d000a1474b27826f0c221bfc38296ef0d0a0c241e9821701a20ecc0bb8032845b1d0c96a95f50d2106a6b4d87b5091a002c13881a90afa085629293450c7106a622d86c909e903de005803f02ae173c07b816f81a60c2207bd83903e102067f1908910d2405201fc00b0102470401f408180121ed2038d78903523f640d08ef4807f002c240954f239a03fcc6292d502ae127c29a80712b1614949a2994b02de15342a586390162135c6dd80f701020e8c01f416f80b618e2038c00b09024e9407f98c525aa0f54aa784f705de0ed40cb816f03e6144c3d180711792182434f841b10b6215c45e93190db659049b686bd1a2105be00584810b9e553c24f994b032e07a40c58813108e176c4a641578016) (q (ReplayFast.packedGroup 6 0x1af41a6807707662e240028b79076e0c4c3168ad5109e2e7428d877302be015c28387370b56185a3b9c3b7109e483c5ce462d85fe0d3403b896505f202845b446178abe2e821d9c2ff05f22da4c0383b28b3700145bc43b3869a01dc17f82f916d22e9c30b800516f21c7c1e282970a1e2b549b58ba0869b14d417f98ed120a4c640628005174e54a45bc42dd879e1edc92340c5a662031416e83d10e5a1e1490142dd869a01dc39c82dd18724a7448488bd07660b7403b834d18721ce494e890d0f8e241490b8909117a209c4e58b7909d71af435183b9050e0b0417f9425092e105c36d841b04c611bc0a684ea876714bc5bc42dd869a01dc39c872505ba0aae118856b05550b7639c8ba522be1f0448687910b5616e49dc8cba85570c4c1db871b05ba19ba062c34d00ee03145f687730d8a1ce42d999111212243441392770f8e0ecc0fd8b8918e60f0c3ba9691055503161a680770e72031458785bf03f61e4448687c70c5a30841d9cb89076631ca062c34d00ee1ce42d98791121a1f1c48488bd032e0ac44fb89fb07f2166c63986bd17121a8c17f852f2f3224b436d81ff03fa179c56080d3018a3b822cdc59b0ee73084316c00518e5166e1e18b88869b1e1403b83db07be0f842cd8773161e0d341e8862d08ae03243608b890e7216cc3c68909117a4eec63795c718e518b61ed8c7307b61e143b98b8907c22c3c1ea98ed0d7a1a8c17f8909117a4af431f95270192571c637862d094f129cafb8275306d1f5631f864510710d361ed83e107be166c1a6924718de62ec5c48c2118ea167c639434d87b60f7c1f0859b0f0a1dcc1ea807718e62a24637878531da1af434e834d12121a1445e92dd1712571c064459b879e4a94c038ae8862f1c5c398982c844b0ee44b3407792ea1f5465a859b196e089403b8b2102e625ec18b8bfe92f7174c980407783f630cc38f83f112f62e6c03b8bff0b170f74979407798662e6c91088fd0f8a23cc94f81fb144e524c03b979502be062c0bf81892bee16ac65585a526ae17bc2c58e4f1e32407423680e50a22052c10d87d0844b08944dc8b2107f60f4c4bd459b98661f5465a871f078a166c635831307b65c443988cb28b371f5465a8c331736488447991d70b36261c4c28b20930f1ab438f83c50b6e5cc49b58bff0a1e32ba4c2ca2902e6524c9748bff147e0f7c0568caa8b371e1451485a5195614540bf8a3f0b364ba43d349818ba2175418490de92fb1af417f86a307b60a1cb1f94e911922046bcc85e70db51f566198cb30faa32dc18b8bff102231ac5cd826d13722c82408c3cf2fba0fd44bd8b208fab1e143ea920518d51f5665986e504620f6c2ef822d17351a4633f91d912cd18062d78690862f0c5c30089b916420fc44bd4601862e0f3c3dc9480862f32cc65882b118d60894b8d8c3307a232c463583d70562089417c897d0612436487083fd0f422c8486f98ab0b6232aa161c3f120b908966358bff07ae289465a83bb044a32b4510936d11fe1f1c20d81fb058632c2112cbff18d632cc510822531ee30ca112ccb519661c5c3008c6b07760f5c145832d17362454356977b25e623ec47988ff242a1f5441392410f8e1f6c1538087082e20441318317044904c690b93190262021a4bdc97512f525f61dc8b9a92f725f40cb81fb12f525f61ec83dd18d65b745ff497b986625ec4be904a92f730cc4bd897d87862e6a4bdccb318660e044c6911492eb0014658496783f65e624b1c513146525766fb87a11c1d07660ec90ea92b71ab43b6495187aa487a4a7c73926ce16e428492c8929b0e0438948a7892e086431644698cfa1ac43bc8ca131b5001e236846308d2442487b90f3000e229a37fc1530dfd25061e3940d05fe4bd249cc145020653da43ccc05187a32fcb9a8ba888ab28e422a80328197032cbe6463d90f2256c31e49338d421abc5eb4781a8122e0a049c0930f010846049821089bf024c26f492b812647aa225c093089503de04980f6923b024cb4344958126125204fc093013d055604981548aaf024c2ab49138126259a488c0931325243e049899c8c77024c31d4903812627e2270c09309c123de049944691cf024cbd948df81265062051c0930145236e049931285c3024c17048d78126239a04cc09301312346049966a822b024c08a48cf812659f22acc0930ab122b60499478821f024c08748a7812654621bbc09306ed165e0498596914b024c939469981261a62446c6bd0d823452423c84719d216ec681486f966e16e45a14869967a143c576486595460322423c5bd312120e6a9380c8905b024cb4146e5876e1b92349c5a30d2520a62d993a283bf1b140ef449d8ad6127209ac3bb026908a60368228902b020c40a424b81b2092a40fc3bb242102a61dd80a884630edc11848138d7e204a160c3b90581011638180448ddf1a84377422984524a522fdc3bb0bf52056036882c899303ec264481387ae49fa407ca9306111fde3fb85a50b5228b2406c3b918491fb6a538b97185d0aa636882a88fd701bc03485048ee71dcc60283d718f11ebe28a94232b291eb62f2912c85b70b6cbe847a9892615bc59945038a062b1a3cdcb4915be56345a84789a2c245742f191588f03567cafc475180160102389c7312b6e1d3a387d6332ed51c2e0f183be8acb1594880470183b2) (ReplayFast.packedGroup 6 0xec76a807f152e05741df803b1daa00c481e81e5182d00ee018903d00763ff408f8fa703ae305a01dc031207a00ec7d380438282036caa6403b8076010c0af80b9006243ac4cb81e6808700c481e80610fce1fcc045403b83c64444aa48031832e001c7d380310fce1ffcb118f388063065c021911103a2071c7fe81d321d600c48588ed50576023c063403180a601fc5408031056201940038fa7008644440e38ffd0212074476a8197007644240a2853b21ee11d488084ab297658ba01dc0432222074c0e88031090211dc3d2403180a6010c88881d321d6074476a81c71ffa01fc0619109006209543108117090211f423b80e08063030c884805300ca14d40038fa7008644440e38ffd0212074476a804900fe065c01882070416424401d8251141643dc540808f090211f488090f32e5210849e140e1a1ee44048798421039d030e0219111038e3ff40038fa70212065c0a280c3100204a2061c065000e3e9c29d90f7008644440e38ffd03a2065c3f480b59daa1354a5f84ab220101960219111038e3ff40cb80071f4e04240329109025602d488081d11daa20043f4808f0956030205ac0432222074c87581d11daa02d4061805301c1030e061811780fe2a02061c197000e3e9c0219111038e3ff40848065221204ac400886308f611d4879893721ed02d602185cf222101960038fa7008644440e38ffd0212074c87581d11daa07cc03f81971bc615ac0ad8147016a13dc07e808500ca42c417182bb133e045c09785f10a9a151c3f7889f255e0a5c2258803113a0dec1888067132a207441d83912a1a096419d40b5832e010c88881c703a2051c03f80b500aa2a0205ac0432222074488084ab000e3e9c76a819721ee118c07c8f38808701fc021910902b602d476a8a972a5d02d60219109000e3e9c03f80b50a7a43dc02a8477150102d605c80b5008644240cb80c3028f120423e84770ac9030e03f8a81016a001c7d38ffd0212065c02a90f70186200409740c38fd2218cb459729126e030c73440b59e72070c76a80b5220212ac0219109000e3e9c03f8197027e040c19b90f700aa11dcb268e6929765a2a05ac1c521d6070c76a80432212056c2d580071f4e01fc07e848114fe019404290f721620b8c29e82bb2516267a021c0b51ffa080402140b5800e3e9c29c8197021204ac3fe87f10169010e0e290eb03863b540038fa70a7215ac2d5807f1e72040c2ee910101fa010c04280650c5a038685882e30576267a03fc07f023e3e9a05ad5391e71022eb318f3881073ce419994a080ff001c81e807f221e0dec2ed870b222101fe86b808b207a098486b827704fe02d4afd876921e60384889807b010601fc51790b10a0a127c0a390f7084210bcb2a4147a1ae022c81e910f09aa3022070d11308de11ac061d1012bf643ca05ad0d7011640f413b9091007601ec041807f145e42c4025827f222639a405a80c3028e44440ee81e51ffa3b54070846f08ce44040b5c4d521ed038607082570f7e1f8c40d4147a1ae022caa440c3a07a05041ac8fa6816b022c81e8e6904ee424401d807b010601fc51790b1041209fc8898257032e43ac0618ed5023e3e9c0f0911102d602d40a38f3882d711bc233910109b243da05ac0c31daa0384858804b0f7e205c2f082432202136405a411f832e11c2061c0e121620224b2e87e7103255a2045c07b010601fc51790b104ee065c04581c3030e07140c48ed51cd20a8c08f408b80ba001c7d3807b010601fc51790b1032e3ff4061818d1e7239a4887813f011605ac888858502da201c3ff94c282d7001c7d381d103a63b5487580d9036d030e0038fa704ee42440cb90e109a63ce202ec0071f4e040c79c40439e72117c240847b08ea442487990f70296108429b96ca800f3ce401c81531bc6109402c8ed50086072c6c9958901ae03d41ac91011cd2435c0a4910f06ce0d8cb6285030fb6001c3e74043884a3b548758f390186065c0e081cd1ffa4444082808f06d643841c88403133a05ac86b805d100e20241ae88190fd2010c858436b9ffa023c0828197031a39a488780d90b0a05b440487e906d5030e8758153040a562406b80f5220239a40618ffd03662f4c887499d83660e44201816b21ae20241ae87e92cba42c2061c08921d6062488790e12d8a100c3eb90d70fc60d7485882bb0185265e15d90b106ba0efa457c26b115d264ea7d96c4930f3e9c29c8938930b07ecb10497b84fe288a1d9c3db076632cc06287390b66332c3c88905242e4c645558ba4876726144bd8905242e0ecc2708986876726144bd8905242e32ec0548ccb0766261e61d915f174926162d785b719766154595497b87b61e0c96b86c519864c146014975800a124a496cfe903420ea4214445187ba1142488c7e3102e34e405f41b7836e3694b2e443585fe10d2453c56f09251dce4e7838508310a9e356895b2e560a9a316c05126f5185e28987251205166e1e1973526d21292275c74909d5160e920816507b2160c5544553904e22f4453450787b60aaa1d9c75d12250d3635d855280af0bfc02b8ba913720bfc17c8b6900ae2ea436782ef2f2a23941a68b8905224e0cb8c875f12221de43dc434d85fe2b542cd83d905fe015c5d482f916d20fec3a083b7069a525c0b2983f17390d3617f924110aa48345d2405785fe))))) (q (q (q (ReplayFast.packedGroup 6 0x1a8427d85332c85078e4f883bb138d075e82d81871ce901ce03980b318ca0c2c1d040b3816630b40eb8c4d03c62c240f6815f041264c463342098b6e207a0f6c0b3185a0eec0eb8c4d03da319c4ff88f3182a5adc61d41ed83ae313403985a083c702cc61683bb03ae31340ba81ed19b230eca4788f323ae49040f1852518cd078e05981e3185907b60eb8c4d0b5208220f1c1ed3099075e0f18b09016630b40eb8c670eca279c4f585a5092617ec5f483ff30b5078e0598c2d0776075c633816503c6160c47994830b4a492a0f1c0730b764e9462141d783ae2fa43b280b3185a01cc1dd83db109e2c241fc83d32295075e0598c2d153e2e0a0c1d44b0b4e17aa059c073061627b40598be90c32319c3d58871117e165c46d83b5079e1cfc6268c65188612343698c3a816702cc63386c507be481463281d71612060c62685a5015a241498c88b31705060e0c189052632078c104ccd91875078e2d481e283db16cc9078c42830727b43c185ab0305078e4f6948f076a0fa20ebcc6703f619545c140b380e602cca338b08816701cc0fd83dd0586065c158807309260be45c8800680e72e0c24987b703c601cc616830b13da02cc46d83f527920eac1a040b383c601cc61680b316120fdc0b983ad0e0a6042059cbe905e6075c62682830d7e16c43778c3b0166078e0398c2d079e1ee2039c1d7189a01cc97d81ed18ce078c1ec89b91611078e0f18c6500e6075c626971f076a07b46338b8309261d441058c5b0e7a082435f8be930262c242d889670b062152104c2ff0d460a1c10b86db1196485c3788208842f1a8c14385d90bc6179c4ae97990412215a105c2ff0d460a1c2fa86bb0412215c465881084131d6490b882f0b0e0e620f6c7850f6d079e4258909298901ce24981d7189a01cc61d848903c6319435084fb0f6e07b44488893253e22f40f388992ff22fa410486bb18b61cf4c098b090b624c32104cc550cf62e0a0f6c7b700e630ec27d86a103ae313424491d1118e2c2462197f117d22ad4bfc85f51192316c41592d50472204a0f3c4fb0d42075c626848910ea22f4258842b277e18fc9518a0283cb16bc448890907921622039c07331ca2c22039c1d7189a124c1ec81e500e621544b38b8283cb078cc648c6483c305942d8924b03c1078e3b287b883c349244498c9e83af075cc9887b283af124c3db81d718765b6c02083a483af075c3558b0883af1a8427d89ed14c630b418581fb07b21c945e583b51706344cbcc8be910ae485c367830b13da50940af843f2f2a164cbec41cb8d7a1a8c17f82872c7e0ee416088c9090d01e6694849b00f105ae3a3816a8373049c645416ba41e04dc0b5875d11ee244c0e5816b09261d7448988f70a261c945198311241e06e46278b01184a1cc41f085b70f22241490b83b116f906e647b920f03ae06e45a241d7a41e05ac59f83810b6e07ecaaa81cf876a481a0e5c493167e322c62597db037707ecbff41b9977e09b464741b7a40e23d439f86170cfa593c1b191c283275c7c544844282d704dc392802b0f6e481c9d6877b2776002c33e868327ce10c40f6402b8a261c943ae873f005600242b1882d2d350546133826b0db1029638d83c32839026604c80a4828f2bec58d80c915a62c540a1c3812b1904de9d385cd0e4a04dc3db877a826f173409b854b0af6050c00583d10926153c2b588f70d6a1de40a88217160e2d741188b1882871c94b4a87b7275a1decb7d89ee826f1734903412f8322064c096c0f5040904ae28982c6823f1cc428341178e620aaa070d21901871af41ed84eb257902e63a392dd04a64714365824f0526116417b8a5f026e524205ac5590acd020e37b849880ff01fc041808b832e270203fc07f01073a4c02896211d4d01fe0fd8ec280cb2dcc0034061881e001a02ec06900de1414001404b83a6270201dc30d000d00c602593ca800f00ec81e800700c201741f18fa71ffa06bc875898921ae06c488880311e720194734818d09ca438487b893b0fde1fecb5f96952211019679c803b207a001c7d3806100ba3ff40d8911107c603bc0189693221e4424a9c87f509ba1f74b4f910080bb00ec81e80071f4e018402e911103723b5479c8103037643ac4c490d70286046c3f787fb0b6a04b202ed10f00ba00ec81e80071f4e00c40c38f391cd204fc08d87f50fba019476a89932d82440424f84f080cb00ec81e8031221e5a5426e91090bc6440202ec03b00ba40f2030c03b207a001c7d380612212051402e8f3901064444045853b21ee443c05a8ffd030e1394734807f00c902d601d903d000e3e9c0309109028a017479c811b0fde1f8c045853b21ee020c88884e50169022e79c803b207a0184884800712723e9a041cf3900c2442401d903d000e261a03fc03b207a001c7d3853b02d50186887803b207a056c018958900fe00ec81e803100c2440401d903d00fe00c492684ad007640f4077879680ff435c03f90e1007640f400380831f4d01fe01d903d000e3e9c86b8143007640f40ad8031031a5624b4a8f391cd20174032d10113263b52030ce6901ea493201dc7b1221200ec7fe81fb221e176c8888853129100ee01d80e901b6440476a84dd182d00ee79c96630fde1f8c88781fb047e176c88884dd297e3b52018c03b221200c43d8903c807700c481e82610062) (ReplayFast.packedGroup 6 0x643c287b30636022c00e804f00a20f540d5830b26121d1c1ef83db058601c44938a1b14024be40f58a04811700749e686972d2e00749e6829100da01a428e94530796015402797030096022c952820e81170074a2983d5279a0a4400c808b12a6268c1e386ad0b4a04743b8408b80aa00749e6804f2e0616aca2983d500da01a428e83cb003201443629843121249dc045896d078e0bc432a87751f363fdc0ff84d68117006402a801d279a013cb8185ab3086241498c85a5116600144c14071943e019c2d28021ab02281200ec141003a00840458193018200643c2806900da1ed4187848d000e01c44878a1705fe25820a0c08b032600643c2800300a6013c036867d0d0a1ed4b25800705ce01c2045c00301161fac00c81358f0a47da060c7f702fe287c2d489fc811700640108785000601a402a8053009e01b403785050f6a1234b25800700e20b8c3689243270216ac1d48a1f02de285a038cbc513060bc44da402180321e1403891f7004101c600c815f003a01c410485a5018200640af801d0b5208243c2804f0f66022cb48807e8183246c0ba896c81170eec32983db0d5a0a1ca12884b0f82209c47f82ad2c8208641d99223151501c64c583b912fa2ae2012c00300d201bc0c0401d804a05cc0ba801d0b56057c00c80710116281440f8a72811716ac0458a1f0352285a045c3db026a10b42e78a5c80e30074012817303ba000c02ec4db09a21fac3ae8003003e008c35a869905560a62012c025003a16ac0af80190f0a01ac034805300da01bc02e8429126a095449e92ef120a2284961894b0b1a0f3c392848930d624a202ec5ab02be00640bf892707b601743e0890d2502251202ed425123500960358069032e08140cb801d00321e1402a804f00a200940bf81a107aa10048e285ab0032000c27b81fb0bde22642e091d7028500960cb801d00d601a4036806f085201b4034819700a201ac027806f125a1d8c00c87850006136c26886630d32017435a87b4803b00740128051009e01c2012c08b003b01ac034801d03e6009406081c50409030602a804f00a2075c7a391751f76459c770808901b2040c09f853d29ae0302012c01d03120064012817307aa1e1402a805307be257c161402587be0f6c48f96dd124d007600c806900a6013c0368025003a0f541ef8603123d007601280190f0a01ac034805500a6013c028806d00de061449a817f033610048e2801d127a43147ec8ef5231e42043118141001a46e4bba910a8337015402891751f76459c29e91cd12610616012815f003201ac034806d00de16042148185074616bc8ba41858032015443b85af085a1baca288931036e252a012c15f00320154028976f02ea05cc1ea802500ce28142b0842d140100960ba815f2ede0f5401287c1121a00640c292d714d2066c9408a6c8337014c2d992d5149906162d787c1121a21344499914804b5dbc1ea80250032000c2d780b780a6013c028806d218a3f6477a908102820034b25910a804b50944b640218fd6000a00cc0190f6e009200cc0b7004a1d7c001806b00d20154010801f009e0144036806f0a0a08fc24f88a30d9a1e842e981850556081400c891f061a137c4a2892705f20f5c7fc862b1cba066c76641e383c609841db8a1e8557014c027806d2c960b8a130c3c503c5083e0278051129626fc130898a804b083c01242a994ba15bc561420f9a421d7c001806900da01bc15486cd274a14149d68aa715722974020821715221984320820e85534e941548d2114a20154027806d00de228c5268665058e16948de42a980060aac29a806b2ce60aa2155c535000601acb39800300d6015402882d71f923f5c2f28c1905563e3216bc5a50eca0b5c29e853b236a34843af805500a601b403786cd0b8e1fdc534928d14da085c33042d7800601ac02a8051231a175c2f2919527b60aae2e995888553015402884c6804b0aac55f4003804a0cd4001804f00d20154029806d061e001c1548bc4855701a4036830f13220bfc003416f80d2014c027806d061e001c17182ab07aa0f1416b400380062ae402a804f066d000e0b7833b0b9e000a19dc16f157e295c00185c914da169497c8492866b009419d8341066a25121a0d53f0b9a0d0403580690ba608121a0c04105990cee0358069032e081405b8021003e013c028816f0b8e06143b3420f80aa014c0289197251a14ec10740b78e820fc405b433793de0e8219ac5d302dd0c2e1ed8a1e8587270c1ed899883d705d40f5969682874bbc3c8873914a102de191930880f3144ccae402580f21ee40b7806900a6007c012804f00da01bc0a1830b0f6e34843d0819305860c3c05b844305c62f144d08965139a167c518430b8f6e5eac0b787a10d6d050e3db8d211536064c161898313ca050c542407982de1edc02a804f0f421e74249807909f610f4520407980f2174c4a3407980d601a40278051032e081403c42f78d9252e2179d63f119214ba163ca570c8a296a161c6b10e46008c036976b0327008c012806f07a227440c9833529c10aae4ac82ff13c90986178875284ab4b542ea403b80d201b415882f90075024e2a4809284a30c24bb6800684172fbc5f8820b17d9093e0048243893a440c88285db2069085e2468005042d08fe02780552571085e9a282112445082e2d693aa83db)) (q (ReplayFast.packedGroup 6 0x574456940a587021c6c3c282b105fe0f0c3ea8a03119a232c469883b1156208c3e3874d0bf212d420f84170dda15d42bb81fb03fe029419e83eb04360904428418f9916001461240b38e3e1c5c4ba80b2826f07ec8ef94350be1005600a8bef17f21cd40c78bfd0b6604dc5ef91e111c2475c9918bf6826f00545f7818f17fa16cc042876117f214540f48bfb0e2e2a84064813725dd07a63969923031f02143558b6715ce00545f785b5010a2fe42b78bf706120bfc02085c7220902165fc801517de15bc0428bdf07022d9c0f489b917ee0c2457382ff008207ec0c790ce83d32fe45f8801517de16b40428bdf23c2238c961931903d22fec9db91f717d907a61e280b18b4a02c2042c01517de2fc42848bf90ade1cd40f78bfb0e2e082c2d2808507ce18fc5fe934517e652cc47e87c503d107be00a8bef17f25eac5f684f317ed07ae9479408826f241498c940d16cd00565fb800503d62fec00a856b274d00560f58bfb002a2ff45b38bf717be2fe42cf8bf307860e0438d82ff0e7e56f406486c7319a18fc2fc88ed0f8e5f0420b401597ee00545fc8137121261cc53785b717e21674573413783d62fec392851317f2191429a934b0f2622f446a95a52c8e2fb4ac7971f17e6002c9e2401597f22fdc0f58bfb0eba14d406497c30e8624bc364845b25aa18fc5f8827314de242445e95a50a261c945f68a332b3e1ad42468015042615cc46f8137301107ae5fb869f17f21c5c28991cd17e216943b588fb11f223cc3c988ab23ae29bc5fe85cd03d6157c36e41eb8e7e17342af886483d34d5c4dc8ae683c70bfc05c41df87c20f6c58d41dda1ca179487341d78802076c82e41cb917a07920e2c4bb00e506de1ec841883570f841cf41a995e62c1cb218b18834f0c6c3968361123906863a3844a833b338467f85ad19c9066e0a99588832707d4480841c831f4aa44c69034830b1af4179414f8e321cc41ed83b706260e0437282312c22266cae08143029e2154470821d082e619407386511069060609c97ba82df07ec1ec84190572215a098c69f07760f5c2fd82f90262215c465841b0bce5fe2098c3bb026105ae1ec822482870c4c1ed83b7326a1b0a0a0c5b3264252b4977411d8e3e29aa060c9ff31f502e61848006816f1c6c39894868143086424b408b86260edc0ef40858b4a1c5c347407f85f2001a001c003017101f6001845480f3000c4b84071800601f2037c00309e901b6001864680d7000c0f74035800600d2034c0030ff1019e0018a8080bb000c53b405b8006028202ac00314cd014e0018a6280a3000c52f404f80062962025c0032d5d010e001848e8077000c51b4033800600ca012c0030109008e743805b1df1007e2b881fd0bd9007635e86de80331a74a19400d8d6a072a001c02300d6000c00f9589001a007400c8785004a00ec01ec1370f4d00ee0c98019003a000c0278051031e24d4491891b0b5e4bbc05b89050b46485c494915f2e3e0f3c49340258b0200643c2816b0f4e0092011c06b0006007cac48043001a007400c8785009e014449e818f004616040b587a6804700643c28021826e175200fc00d03260034021801f00460064c1880c9004227741fc8313076e077c4d74023803200f42d98a6930aa294200fc00d03260034c18801d009e014401d987703d20fe43ae800300d2007c011806f0a0a1ad424684db05321a6201dc00d3062000c021801900d201bc0f9802100961414b69878500aa014c036806f0f6e199401d85af034d00ee4e98a710dca2812010c00d30620074001805d2bd500360068019003a1e1400187b51572008401d894b137e0fe4155404380aa014c17b400d801a006400e8785000601ac03687b3071a008435b83d500f20eec021892300e2251a021c01900a60144123804300e6019c4ca87310c35010e1dd804f00fe006402a805103ee0ae442b88e3120a010c52d80a9250e29c203cc00d0d6e0f54001801d00321e143d9802100da01ac1c6805300a201e412383ef1332271c50d86c50c1a1c7c3988381129a241498c81e3053a1794a4d40798032248c493894707da247cc27891a80e31c7c18987312e21019e2d285a913a630544e640438e620e0444491df20063ec41728418801b0034001801d00321e143d980210636010c3a3806700f1010e001801d00321e143d98ac3023a01acb3982a914ba010c808400d8006007400c87850f660084045800d0e621ce450d8a5b01521384538402180d6013c02881972b121d9a006c0c101160064035800d015216bc2d289ab143610cc4fe86a526662822006c01906361e143d9807100ce014c028837506f60474060808b001a0082033c32d00d60144037857f0a6a0754456400d803200344a38a710b8a05bc52d400d8776013c03f805300a25d0420b841903fa019c2f28fd7001a430a033c3bb2e82106438b84b3299219a43a785df08650086033802080e3047406080190f0a1ecc045800309ee01ac38187470e8a59cc0a085b30f22242c3e2818102de050c0389892830301ac0019673003202a4a6e8043143505be03580032ce600642d9881f0086050eac08a708087013c03f801900a220a42b7804b20fe010c7eb41418032296c500893114a202a438b8a4d25b61e1c03b411d8182006402787850f660cb400e8051033a3f04a508f4a8183) (q (ReplayFast.packedGroup 6 0x5cca089c3cf1635013e38883250226013a0d2c74711cd068e14f8ba28337057c583967902ca312a0ccc95b17750606236970682df1d5c2d18489073a2c1c5818ad10d7a079414384b681eb0a043ae816f174a2e5435a80f50cbd05be140875d050e0a0c63a8bf902ab1ad407a41538d12621a0a5c3e10cfd02b61f080ac82930014613402f8e7a1d7c1fd91c504a6549cba88649005e5e9c45296d0827f0e04c0791e08277037466241338ec6244a08dc3890716009208ac38d23de5e82088cf4b0672427204ad4430129023e0478181238a0a3c149832714a9027e2898902807b00f4b3c407d8526027c17082e880f71b4403d807c821f0c94c2f410583b65fb458f4103838a1bf2080c84710de2d8a07ccb7918721dfc1e78c2103c6239461e81850c7e1914a938c3681ef03dc07c85bd0b7e2eaa07ccbbf0b762ed207bcae515b216e456b40f5891a0872079c42b01b713dc99d40d98ade47a48f040d78e721424a0188f30ee219a433593e081ab17548dd40d1891a4d1491182110d92091a032c30900c902fe1e987ed0025028e07b830881370edc0b7409987766132047c3f9044901ee051809880f3056c37f406d87c20342026c07b1029012e3ad860880932c1c58c8adf077a2d22023c6fb0e121c44381851302aa0dca01cc513008900be37b8226805b16bc8e68b12802700b400980db20a9004e013915d00263edc017857d0a76454401c84e51db900e6013915d00263edc017853b22a215f401680df09aa4562017c02d00263edc01780391dba03640d680471ce500e6016802722ba00e40c38e7322c203948ac84dd0bae458a01cc02f004e004c7db90070362012c8b1402f802601347db402d804e1e240168013004e45747db806d22a214ec76e8f45007203e404d80fd020604fc02487d1005e4534a7a893680db00b401380131f6e3d1426a857d2f7a2cba01cc02d004e45747a280131f6e15b42329151165e1354bde402d804e457401c802c805f11ec017404b89ba1e22017c257005e0564012403989ba1e24013c02722c6012c8ac85d922c1009e025915900263edc7a28103027e009c036803910be061c76e8e731326458201cc06d004e012c8ac80131f6e3d14081813f0072415404781970136068c9ec914b000e139408d91510fea0ebc12d826721720d5c88e406d80263edc7a2900700f201b482a4079a00e009c025915902b6023c0098fb71e8a040c09f8049032e06b40d78edd2296586c3be89891ce61394003911d01ca4544133987080db0664b1040278562009c0368078811f3d1400996211f6d01b603680131f6e3d14081813f2d423b740478197038e401ca88962e811f3d140098fb7046e5a4c00380f505f6326c7394079a0aa3d1400989851f6d009e036804b22b2004c7db8f45020604fc02487d108be118c8a8854b2a76009a036c04b22b203a482a804b22b2035c06f969303a23b72013c02720a9012e02581912b16056c24080131f6e3d140cb8b6e809701b4025853500263edc7a29689165d01b602585351e8a004c7db8b2f20aa004c7db809b034a01b2025c04b00f203f4317407989ba004c7db8f4501365882026cb2f1e89012e8b1972522c2176c82a4047830e401a013c5e722c1004e01390550026458c2ed9160804f009c8ae8013005b458c2eb9160804f458401381390026458c2ec958b22b1009e0a98013004e04ec0e482030c3a0152013d48d200e054c00991631bea04447a280470266069c01380ef01aa2394a0a85d0804f39cc76e81b52d1639cc76e80d9005a1f9c3f280270fb244746b594db09da0a8a023c1330979009e3f981010292046a009c0f3039a054c009911d008e58f47a2810102925ac48a8804d00964564231802700f212f47394027a23a0974133826b04c642e48709165004e426a03cc0e50fa1012e2a79672808f03cc3c481cd0335004e1ae90b906b2452c0878edd0026401c0d9808f057603cc0e68079017e1f9c40c811500b237d42ab80471ce63d14082804b22ca24443f795392d664574582915080f30374a6d90e080973d1403c827f009645648ae80df2cad045607981cd1bea155c396815304be59d48b24047857606cc39688f10fce206412c909b2bc613b4309820722ca097cab44013821e3b7402c80f3039a37d42ab872d02a6523442981870ab60d748ae8f451ce6454485c814b08ca004c12b838c8027036402387d1102e004cab4410f884a03ce82a810f01e64572087c853032100be88e8263005e426a079c5e522c1036e06d8edd01d245648b085db00db13748b1402fa23a097413590b90c2a4592013c35104ea37d407d803522ba3d14013911d02b20d5c4bd914b22a20d7c08a810f200e3edc29d81af01e60e32013c37b004e00bc03695f6848f1acc3948441246e4d1499d84830cc909062fa85f308ce090445c8658848317dc2fa8467089908fe135889683d707ac48a42258d96094c8e2818105da11640668050843b1b4434c421b87c21a42109c6bb2b7d083ea1588c684171c6c1ed838108f107f622b8ae483df1ed412841e98b3e33fa0c7c5af18e10296bca85cd014a124c2d585d30b8e320458c8c8b0ade4e42052d931014a32342e68c830d2607ec2e98b1a814b64c40528005031e13cc2e68c22814b029427d88e50f3216ac2e684e917161cd42798137171a) (ReplayFast.packedGroup 6 0x22940238009006600bc03d879a80671c943ae86b104fa10e403e803280f70c0c17f874107f6043cbca802f0cba08d421a8add226e448c84b887f0aee15d437c40098e820fec08797950e4a0e04196875d0012234456f81f1088e2d44ac6807b1691011e3a083fb021e601cbca87250eba011c00488d1009207c4223807b8d625daa023c04721a101be16d90d100de434c3d0807b008f433c02385e52055011e39280470a5901ee3d087410e4a1d74468807a80df176c2eb85d92056433cac590cc8073006c1c0832d131a4aa401680392f2a0b6c127824315e600a4b7688f7163100e600d832d255200b44c696150702051c01c87790d6a290a01cd2a9005a1e743d087250eba01f4076852d00de093401c4147865a4aa401687a10eba1c942ab898d2c2a584c16d807b08e61354282986b01a20ed41e797370092067c9f588b106da549488685e5220d01ee3a0832d001208545798b19301a2b7a016c8e505b6001a00dd205003500864c69118803700b4196814715ca2c7c00d83cd06265ffc1a58af907aa481c03d81af02f205f401081b50f6e0aba0dac32d2ee65aac941952704ee2d5c94a958d169d05f6016814715ca0f3458f8313065a06bc0bc82872ee6057c16c839b09da212441d88ab094a47845a78b39252a5aac9d341798e4a0cb4bb98515007a05f40bc85312b2a10acb5592830e4e08a45a741af865a00b40a38b1f00365ffc57c8ae506960f54903807b065a5dcc3db904880f71d744c681890e4a011c01e852d004258dc11b96952b16147c2ff836500f5045e5cc83c3070220ec455811723be17e421586ed0c7e12942fe406b876e0594035414780360e040169207076a051c0d7826d00d605945df41af805a62cc5cc8c990b3e329a0a3d207076a1c9400d8381005a145401e815f0a6210ac0358b99022e216420f82ff194d045e5cc886723e262cc64c406b87b22a92016c381039e00b42db801b2aa900b6902801b005a1b94c278731002a62cc1968b15028e5f5cac9402d80361b94016401b83f601ac00d802da40a2b4a00dc117005a0f6c11885df003501ae08b8731005a07ec1c081af0e4a481c1e7806b162606d48f091df162215aca1d41b591c2475c5378b1880d7045cc278381005a06bc0fd9207079e00543928731007a14540be81790a5a14c42b5842b23be23a49a591f1162a1ac4495806a835f0f6cad6411783f662cc08b402d83f600b457282ff16b9045e5728b4f10e6481458f402d881a07ec1c0871b065a045c2d785df0b6608c438986bd035e053c029802c835f0b7458c402d805a2c4208bc731082610340ff81fb07021c6c4448907107622ac8ef98650aea18fc1348117252a086419e936306860c54c6581271249045e398840d1112241c45591df0ad64784484934b03f61c949038117079e2c545698b1127d247c200dc3810e62073c00d414f829e084c998834f03d233ca0a7c14f035e211422e81b5181e18fca93994119ed06d60a781af08ba18fc422859f0c8618e4a938cf4835f053c1c78cef035e0e04c068c0b036a568c1a588491156478466797f119e608c42ef822c836b0f6c4dc8cf2829f05ec5de81b5177e25ac4b4814f0c96082a0dac38f036a26e456c406388fe018a10ec3db07be02120d7cb3b035e311a109c213191907a668081e9177d084e6128c871916167c5c642118612032c003407f861201fa103c6450425076e3a4800d0189047e1ed81da816b2b4408f8ad2808b0c6c22b8aa1238a094c05a804483bb0f8457741db87c22bea0e2c6a3076a154a0dac1af177a0e041db83d9032e07ec0dd86e508322db45df885911564f445dc81b1805e5e520d7c17b190e0f64ad1924110aa05ac67641138786203200dd1d30f21000e0678b5f00362d8408980b312f22cd400185ab035d000e00d8b61019e2d7c089869f0ed623cc8eb88fb117a25e459a86bd25de610c9408b5315ea0f5400141af955a045628d9414822716942d48b411656504460a95730b56057c40f8b1a8037001406787b92a7e2d7c34f80730d9a171c5a085a511ca51fc57a801b1635033e0d78b2b000a01cc08981c5163607b457a88e5000a01cc0d78b2b038a2c6c0f68af502262b8417f84fb019e1d443bb81b1036a26ec27882432c1613742e381151682168c13741b5965643ec2d19595168106c606787790eee044c3a8800500e606bc59581c5163607b457a875d238248748f7888305921e64b0581b1021e2294b859769252a4b8c8e296d1088d033e0028073035e2cac0e28b1b03da2bd40898ae107860bfc27d81b521b647048f7888307f6033a0dacae1000a01cc1e181c516360bfc0d78b2b09f613c40da887315122d2a0e2c11315c2001403983c305fe06bc59584fb079e014c5a085a321ba0c248e0921d23de0fd444180ce82272b840028073078606bc5958b610f6e1d240898012836b413490e902c835f2b849d687b7035e203cbd582ff00e65c7c3a8824303e60f3c58d83552f2a2bd20d7c7252f5606d40398ae105fe4eb4b0587b70f321e7435a875d30d61d441e78b1b038a2bd402881ae838b0f5c0ee88dc80a310dc03e81b300a2155cb1994912ec20de20dad1c106124eb4b0587b70f321e7435a875d23de06c439184370367043c452863b052600ca0d8cae100e60c240d7cb4b2eee00bc5a941a787b2)))) (q (q (ReplayFast.packedGroup 6 0x2464a404787a201bc02280470aba343a037c04507b60f2c64b4047921a1f1c4829217121222f4413804507a20f2c54780c3192d011600683b505fe1a8c35e8321008e01bc196807d074e5754153846f04ca011418b95a725b2250432d814d1176210c1c340458e5a0f541f083df162a2bbc3b1804506d901f61da800d00de0cb4023871700fa0f84001407d8e2e1b8c37082ff0d461af43ab929b0e1a24244868827117a23143e39765092e4a6404684a1082e106c07282650fbd01be1da821b0eca1e14037807b8f6a078a037c3b5008e1d9435e83d32926143c0bf82bf238e2cea023c765000a0f4c0b994930f72078a006c00d097e0a0c140807b00de4ba40238aee80f7003414092e9008e2d32037c28125d20f2c1da80471606004447994930a1e475c0bf82bf031e4c8a023c00d097e0f84006828505120a0c33c83b505fe1a8c35e83cb008e3044af88be5134a26a44a080b7074e5754ad3936b03ea07e411f40478d7a0f84023929b121222f435182ff121a1f1c20b8151083607e40fa870d253211bc41384b5120a4c6496187932926143c0af817f00de3244bc387cb0f9a21041c3801119e216f42c8848b0a221ef2037cd072a523142023c6e10e6e524c287817f1a0e33ac2de8804801b0034141828705020bfc35186bd079e005403d92991192475c02398ed003a31f4037800b0b8901ee3ae84fb02aa31ba023c7370e7203240478c7c801b0ed43c283cf02f6086c58a800d008d01e61d88069a6a605aa025c28705fe590c35f81c51095011e5928749169d00be1fe86cf2f2a02f4034976b2c6609246ac81f0801300244dc871b00961cc41c0802f06260edc372823107b6050c4cd95c10cde086441b885511c20cfc20b9865020e039c134863f2e4e4a543fa85df106608b4182844f02f500be0258731008e00240179205171a16bc392807b120e60ec9778079002901ee45591df0ad650ec274402f8096613c39880093062005401780512b2500be0048047009660c4c27801500de0e0438d802f05961b0403cc457019100be0048047009660c4c27801500de0f0c31f952701924bbc48388ab23c200bc02d8c7a805f0024c18804b0702549c064804700de4bbc48388ab23c22414961883b0e3600bc02d8c7c805f1c943ae9295268a086419e86f30622622c027802e80df016c21340518c7e190c41c404bb166012a027c74712c5012e1c08047065a1d740a78725240a47dc02586f306220c4c0378a3318f2144c2608c85272e15bc08b888e809701ec2f991f7240a011c196814f0702002438d804b18f22e64211859b2b1a0142025c07b0be647dc023832d029e002438d804b009e2ea42118bb50a2615ca027c04b00f617cc90383b523ee011c196814f0702002403c887308ba087c35484a50e4e013c143863f107a209c374807d00ee023c43c407d8c1612bc35c86372bee407484982030402195a025c047065a053c39291f700f6012c5e8859f0ce1012e2f983810e66190c9e8958d009623a45d4850926961a9c5da93dd08562a0a03dd1f7240a011c196814f0702002438d817b193232fcc068c1300f615a4211805b19ad01ee22b8c1280f31cbc1c084a50e4e20fc21588ed14f6020a037c3130e8a2e6464c958d0191014600a80c9011e3212027c7590e361cd4284832a808f00240ba87b7094500be0628c78805b5714277401b8a5a065429585170129002600d8009005a00862e6802a801300b4004871b065a0e040fd802f0ade1cd48f088e911da4d2c3e38047009e00841da8a89033e05ec3258607065e014c0a787590a121482010c04f065a006c004802d00820e040fd802f0ade0f3c010904e809f0024016838103f600bc8f088ed0f8e0124196801b008215bc2da8735026e13ec02384f70eba2e2435a97910d9a4cec215868d02f61c8c9dd8a89076a0634228813f083241ec00a82ef07aa1e640284049876e06da017c02f00a600240fd8381005a006c38d804917160c4c1db83d9037610645b5885b10b2215c45e88ab242e5f141ca8baf050219b433a83fb25b901260178009005a006c020826d0b3e31f43919594805f00240fd8381005a006c38d804900de09b417f86a3009e00bc39e80c880df2eac0358b8a809f07ec38d832d04da0bfc351859f008e31ec0178c7d10b6216442b85b1019222f445592c30d8e633431f98650db2183c2fc86eb0ce6178c2c44049869e006a023c3c305fe107a01cc6c7319900ce1fd81b2805b0024023802d006616c401c85130036185c0fd83810e4a0cb43ae85cd2d36233c89d90450b465b3403c972f27f2562409690d3212a132c0d18e6a808f00e400d86170b86013c9074039803664c400d834f001200b401985b103f62e4c6408a1514220f0c2b7873501b2478409f81370b46238417e82fb10da4caca66812508c621ea019c32d0372053a016c1fb070209b40358bba801300e400d8381065a1c9401682ef23820c2444180330e8223941fd98070012043c024806f04fa172c53c8046806700b400d91c1110600e41c0832d0eba00cc544875100de011c068921c80df14a415b9042808f40fc3d6912e8067006c016830905de0e0438d819f005e00cc2cf81b1168d00ce0cf802f03622b72017c733040d00b600d802d00361c9401c83810e360cb43ae874100de5e541fd86cf021e) (q (ReplayFast.packedGroup 6 0x318cbd58b810b5a15bc38c87352f561ad44dc8b0703f600bc081874b11d223ac9a587c52f6a03cc2f8402f93722c1c0fd89e313be15bc39a849f0a1216b401792770362130c5f383dd00a21d3c9908383070a18fcc01979b088a08e4a6682bd0f9202ec44e94570be101460fd88ed0f8e632420d402f8ade1cd444288e90d1614fa00ec03d003a00bc35a97ab00a2311c5be809118960bfc0414091af5601ca041c7350ade148c325868d11d210ac45e855126750146bd5803d029d00be00e803d005e0cb40a7404b904e22f49bf86753149012667f8005189d00be017801d007a01246238b7d186a01cc62582ff0a46192c47488bd1405012629a897507a21edc01e88f5000a1a6c676804925e2550c295846920c210ac67a837b0e0d012601e8ced19720f44175861d14860d2404e953b06f608649f6989519e900be01e802f00732394108402f803a00f4c5d8c4f007a33cc65e8bbf065a087c67f84fb05fe001c90e93552145007600e80390092012c189832d0e461ac401e8051177a32ec24981ed00f2303c5a08457005d014601e8d0080971c8c01e986b273634041968723086e0c4c358803d0eba2ef4249807900962d0460783ff0d9e1d0405e84570e1e06ca024c0390d62548403940398d620e842b78009003a0e3c39186b1007a00e4bd58b7d189e044c1438c4b05fe1d049a2863f0092216c474816b0bf22c041bd83fd0882488c91b86d48093209c45e97650c1e029c340403980120074358803d0f6e23d4a9083b5186a312c3a080490c7e191401c8c48809300f40048b7d18960a1c02488ab26421b9c03c89b91601012617f8825119a125cc6b8a02803b00740938009007a2744612401d807a049c64640178eba0342000c0010f0a62ca000c785324a005c2d980730ade0004c4d80aa8003005c03985b30ade1ce49988049007a0144284801d000214fc9cb8445112602443184051807a312a024c6e70e3205ec61383db050e1e4490c990c800314d40628017266201cc39c85b3007a632400e800103f65024427890716ee309c455861f26420144042401d90da221c470863100924c82000c5090ade1ce42d9803d299a15042a1844501221e443188909120e24343e2934b104e22ac3e393210e9e1dcc00e8383010617c4075800081230f6c10e804902821842041c85d0f2101261ed8083043900062338223000204a440092750536255437a89d480030004a2b401d870a0e0c233875703fe0ca420584150f22241c00e88010252042c12088d8803b49d414d8037054a255200bc7390b661d5c01e832d003a0e3c1db831307b6079cae086770f225c3c45e8855120a485c1cb915f153a05ec110867501220a343908b170a161424286896b0f7a005c4038bbb02da07ec078804906060c041bf87cb09fa193436b401d8b66037406f83cf11ea1a1434d801d0a124e5c44989510c6100761e787850a6a00f400e8bbb0786601c06580d8803b1ce42d9803d09f60074c0380ca81bf1ce42d9803d01be2e343578c8b09f60bfc00e40df8b6600f42848489272e168c8ff889327c218c4360821d0192115c0d540dd8a6a04d406240d9807a4a24b6e89808187057c46140b7966a002457f40b58876582c16440ab801a05ea051c6e706324c843a78129115e200204acc230012320a047cce700123112046c75d01460fec26191050f42001a041c051184d01f6067849280f700145c9403db26200f2037d79517cd00f62ce99250079014e0048492807b014c01e406d80da0412029c59d00a601ec037811f161a0f64618406f801201ba03dd3b90b2a16ac8e6872512ee14b42bf813d00fa01ec0ab89f480fb481c1da85ab02be4734029800900fa2ecc5ed8b950e72502c9e3407d80121674029807d16c232a41898079092501f60049207076a47342ce805300fa2c6c10d849280fb00240ed849280f76494039856b240e062c24883b50e4a057c2ce805300f62ddc5c38b79016a25543c0895713fe47d40fd890b10aa2264aaa880b083617c41c181bf01ba13ec27c883480f76494039856b240e062c2488189076a057c8e6859d00a601ec61e8b0d03f61edc4b9407b818a2224482890b242e1f144059425184627146f28afb2aaa501c2f881bf070612b406f84f902e2389a037c1df16c20f841ec8ca8808f0bfcabe86a30d7a0a1c16081850e9253a4ad89733011a193c20b959708350036018800d05fe1a8c35e806f030a22d446593190106011caea807d0dc25b7495281dd0e1901be01887850c7e01ec037408380621e1403dc2b100f501be018878500f600c400687852a4e01bc02383c70f6a004a03ed529029101be01886bd063e0f6c143963f077253a45478d0725ae208446480e0808f325cb6e8c10806300343c28031077201163db8012806300143c28031300e011a018c03105fe1af461383c30436629458a88c9117a475cc768c7d30aa321c24485a303c900c600687850f6e078c00993a1300e0f0c610400d80fa00341da82ff0d461af4041804505820614b1f874929d256c401b863f1192105c20d808d2a4e4a640a880e9029a02ac23787db158254b40188a7d0bc218a2022c06f0089020e3c280478f6e078a022c78500f6011c1e98045076a0a44974821b169901f6023804507c20f7c03e83d3169a4a5c608407d87b601be02383cf184e) (ReplayFast.packedGroup 6 0x45456b40e98d7a1a7c06ac05d2cb62b82068d931007101ee1eb9716807302d401c405d80f601dc074805d078e035400280d081ab0074074805d00f603e409980d481d3017403d83c5078e0ed40398b7d0b4a040456885b103f6040c5c380e91701040e568810316ca02d4438410385620f74c7e8b91131a0fc427340d58ba20352080c07b01f30ed4952405d80f60ed402e40f58e5a14544bb958111de13842bf40f38356329a078c47522dd01ee06283c7077601ea076d66d092a0072074c5b70d0d01d63c988bd0c4e5e1c11c82ef00e902462d785b30121039e2d281e081cb0a2c1f286c50f1d038696193190161037e6458313189501de05a948080c715bc00187a8806300c44dc8b0f00c601dc63a87170ade0374c988c6c81bb16949ab889b25864c64107406398ea342c63689b9161e1d7c01885a52d360f540fd891300621c5c6108a8d07026072024c04900c60cb406dc01d002d018e03183c519fe2efc17f8d01016a0d340f1850f19f1036665c85a5007903465dd85a5005502e605e80b8804b12140ae8024814b0294639400180020402067c00103dd0326000888c818b00043f640c38002043205fc001315102f60008b72816f000466e40b580021ee2055c0011565029e0008b368147000457b40a180022f6204ec00116bd02560008b4281230004669408f80023182046c00116c5022e0008b1c810f00045aa408380022d6a03ec001183d01e60008ce280df000460d406b8002348a034c00117b901960008ca480c700046814057800233f2029c0011a2901460008ab6809f00041e9404b800231a2023c001161501060008b84807b0004663403380022cb2018c00118ed00be0008ae2805b00045e7402b80022f52010c0011699007e0719328803b00043da401b83a6493200cc005002f000405f400d83f6162a004c0010f6a0192000c75d0002005c00684930012244c5c040178002008400b4001800200345d88001001a2ecc004800516f5005e000800d002e2ecc004992516f5005ec92800d002e006c2d7801d003201cc1db884f15c2022c02d8b7080331d7400487310e4a481c02783b50622213ca72801915a100760069205172a0024c928b768037003401e8bbd001264945be401980b62d9200bc00d324a2e1c0048bda801b005cc928001001a005c04792070a261c9400c800b0a5900660298c62802f00043ae80170032244c00080170032008447b8493001230aa00cc019069e025200cc00507a254841628c80802f000400b89b900325eac4e8801b2c6e00b200cc03d003202dc03483b9050e472c1d88313187d006624980091881005e3ae89130b9a26e400b800900562c1c0cd81fb0c6601ba00bc6170622124c03c8056801b1e14c92800d00021e14902803d0f6e124c9d693bb001203e46208c4b1856168c2d7816f0b9e4a42006c00d000a005c3c28019003a002403e401da40a2bea00cc785039e086a006c001000a60c435e803d001a005c61282ff00321224c5285a303950066c18878523ee308200bc01707720f6c0238030802f0a1c35e83b92c7e0614410863f002d003635e83c300320a1cb1f83db030a5ccc410863f002e003200cd83100121e1439292070f6e320c00593ad27761d1c09c812a802f028494a40018002007400f98b300824edc4998891117a005c0bd8d0d09f60bfc94c97f914061aec609863f2a4e342200bc001003a01049db929f1132224445e801f1266168c24f80170b5a00bc5eb8a0700325fe4986803317a100be00e8759276e1424448882731660f0cb9a804b005e601c60e404b87860bfc02540418002005c00f800923ee3332019c1fd16e900be5eb8ca71a1a0c4c422828708ba17cc3908c1d0c7e549c68b873b2f3a1f4c4128849106e4dfcad184090949007e000801d002e014403186cd13720d3c0048493019e07ec29a80410eba03d401786b5003e2e5439285e906aa01ac5b8837b0e8200ca00fc0090926033c0fd8083003e3252041c00909260bfc1e180cf007a5ddc0d3937f0192209c0d8885b08a20212031c0170012124c000806300390146004849300a2018e34981fb00af26e403e40518012124c09380090eba1b344dc80cf042e00be5d28c75003f0c4c03c4017802e25d40394017802e0004017856f0e6a007428485ad0a6a01449db85a3111e225494f87c911561f0444c94cd0a82501c9ab801f024607cc0ff801b00ae0ed41e797fd170e27cc6188b0d050e028c1ca808707360f540618bea80af5ff4903401b8e4a0f444e8819114860bac00d4051805e30e41e8920713722744a90868507a2481c01e831b11de5c64a7082d9025d00be2b7801d0b5a14d42798057000a30f407c8041005e0f543d091050612470490e83ff110602d2017c00500ae26e457e81fb005e416445b90e4805f0f641ee8c21300e2f8200bc02f2f56005a017d7ab000200740178c570122314c2b7873502f61ad42d685350eba0bfc0208051119a1f2445594cd088a018c081865d0e9617e48db91b3220e1c541bd879d2c161e6418485e90365018ec0180630a5501460bd82ff033e1ad4bc38c51091a26e458181fb011a06c45f283dd17e900be35a849f0002007401780910e6a15bc291868d11d2238421588bd10da5334230842100a2113443588612d71014606d8018805f0244bd58001003a))) (q (ReplayFast.packedGroup 6 0x20a012d1cd003f007c0128057004e05d40414027804e16d403c4025804e01e42dc85bb004a01aa013c02701a201aa013c02900ae009c032801f02be01e41ed9875006900a603c993100d61ce40138065003e05d404183d902be12e40154027803e009c0bf8056804f009c041807700d60f8403c85bb0b0200742ea917907da0022013c173003f02d400f806b11ca02e200fc0790f0a16cc00e801f0106009c02b85d50052404a013c01f0f0a0b5200fc01f0b3a015a00fc785006e01940cb80790e7216cc00f8791121a1f1c48387c9003a142401382b107f2034c8068ee302ce05a4063802b0fce0ee43ff89d9114e04a49954037a926002201ad425005500a601480790a12007c39c80ab00a205940b1816100ca524c037802b017a1b14c8887c31212243411c92770f8e1dd40d680bb0a8a4cac222846505ee014c11d8449047a1eec0c987be8053007c03c873911021f24961890708a664443ca805300de19cca4984572bce01940b28082804f1e14004401f8f0a0f6c00f40259372020a011c78500ba023200fc03529260192005c00b003e417420891252e42007c1da8194803f007c00583b5030e45dc73c8f4b056a008c0cb81c70386070403391791dc63f0422f8a9517a603c48b44023876a002c00f80fb249a08dc9789060803f03147a5800b076a0eac00f8023224a1044199905d030e002c02e970b2e9e0102011c3b50016007c1d5805d04f608bc080804111525d3a00fc2ef24de1892005c01f000e008c73c8025076a101c82e800b22e64934cb280ef22de3b8c09d87db0fae1f843f1887d08da001c071803729de0be417a87010a0206041ae84ad1fb9007e00380231cf20a8401283b5080e41740059173032e080c00f9179004e07240e18fc1201a14e40a2897f254e656a013c24b1dc5007e0cb8e79006e002c8b98159000e071c0e881cd201a016477184e31f820cc40a282f50e02007c22f8a2e804700941da840720ba002c8b98159025a065c8bb85d722f20734011402580c24492011cfc12c423d2a00dc03f19fe16c45ae400b816a006c00584812a7603f408d803c8037562c005c00b004658da005c15b0046220c00d96950052002c0a989128017056c0118883016a001c014872d065a0814012801b0ad607cc0058045004e0f2c1a2806d034a0202013c15b1106001cb4a96cd025a009c202800702b637ec8bd8e791dc60a84044813b10621f6c0ec87f301263f042678f4a808b03fc2a384948017001c0058233080a009a014c98d004702d40118029007b0a5c00b40298046080c2bd811a8047065c05a82eb2a7611f4014872d000a00f40c68091068e01543d780af12ee5d0c158803b019a0364011403d804a26e40ad861d05d629fcbf3802901ea0114002856b03e6013402e803d00f2142402b403d80ba00f40358057016e168c300404d80520014a9d847d02b618741758a7f004a5e0c4c78635009902460c684a8809b26e433880b500360dec0ad856b03e61234048805d0192034c02686d112de29fc91484c88193033c670873725de2414070829d18190246246806b00f2024402b80cb0192253c0e884452e0a0022065d2fd22f200d603583df00dd0096076801b0e56222c13f802501de5a9c01a96ab122624846fd8153040601b202ac11b07120c1c240847d015e042a00dc05500360d5c96a405581960f541bd81f3020a1e14022801b00161e14c25867080372624175861d00360152082c0cb07aa0dec2b581f3016a009c0828107001600140144107892619c403587170e661064bc0874e820b4e9426240cb820e006c082898907120152040c0b90196033c2d785a50101041e10181070209042e00384a90c79041e07d872d13120d4c1ad83572c6e59b446b88ad013e1a2434a9818820b58540ad8205076a0412046c0d10119041695280c481db09fc0768024820700bcc2780468203044400940d181a202d405c40d1816a2392056c913008d017e02e80e100bd0046575850f1661003e06a81fb002264c43b0805d001e02b402280d10896013a068c17f241e0b4a056c5150021003e068805d01aa0044c988045009e0cb400e87030dee02b41f087612fb2062c0c48f1d0b1e417472981d7119e0da441682b1023241242cc9029024209743f78817328e091400794fd003e650a068c703052a0042056c01132620174056804502fe013c0028bd6815b59e490787a680930f2c009401181a2035402e81fb002216942d880e701c2226c48293570bde15ac056805d003a004c27b8b9904a2607c166401181aa034402e80490202241498c8bbb000a00445be410182962eea07cc8ff121a486a068c0e901aa034402e85b10b4a039c070889b26ae01dc27440b1912a23fc05840e980ee02d43af8913002d0356570871700ba2b7cc9088f9115603e456a80e915ae0354572875f0a4605ec366821681f303a456b80d515ca034407bc05d0da503a656f80d515ca1b342e680d515ca246448b97952bca2b3c0988ad281ab03dc0828ad501aa03a456c85a70202040c56e87370966534456940d58f0a035407c8ad881ab16bc06a410581ee473456c85af01aa091c081c0f728ee18fc56f8c8915c1040635e8ade81ab03dca3180d50d8a1b04567930515b903de0748ad915ae01743c280f70b4a035a07ccae501d32b7c07485ab0b66) (q (ReplayFast.packedGroup 6 0x4edc04a402b801a057c053808d013a1cc4068802b004200043c689071156148c005402b893e00340af80a7011a027439880d127ea00049a28441012a1e342ea863f120e15bc3e488ab129e4cac2fc8109137a1ff43db88612d72460a006c02b006a02340458905242e0f6ca12800c806b00ac01a800b121200bc04388bd013a030c351879f01460fb43688074806b00a4046850f0146040c04e4031b09e00ba015c08d013a1cc4018808b00564bbc3c680870d8a143c051403180560234c42809c8057029c2d9808c800316acb3c8000804f241490b8027008e00a6002800a804f02348af800c80471c5c0114025b08e005a011c71f00e5007e14b80770046007c067402380ee01f400f80770011007eb72807700ba002c34f86bd003a078c5b2811d16d5006e158807e801b0354017400b8052008c00d80270b02002c01d80250056329c3af8913006a2e4c0c18031003e324c38e803707f600340424037816a6182015c02500520f2c01c4025807600a4011801b032e009c005802507aa0f7401e871f0056329c00a8741014a5e5401b801f0b5623f42d281fb19261f142f685ef0ad613dc5c9804f043e0acc84c96cd2bc61b52015c01b032e0f7401d802300ee307401596dd0312006c013800b003a16949d9403d804600f2012c03b0046009401ecc2b00ee318a012c03b0046009c005803d194e00742d28024807b002c38f803711fe1f1c47e87c5007600a400d8027007a14d401f85b103f64d5c20c841b0bde0dfc1be838101d611b403b8a11142a15e201fc00b0b4a009a01bc029006d00f603b800b0e3e00a400d80271422285464085a50b6203840fd80dd0306215c44d8419083617bc2b6857106fa03ac43d403b8052006c01380e7001500e605a80128047008c48293190016017405980368047006c01385bd07c2181200dc023003663ac011801b00720a5c06d40398046144c196801d003614d409c81d50341006e01180270b0200e4074801a8073002c01385a50046144c01480b10f8200e41ea805f16ba0fc45cf83fb035100e6005802701c22414013800b2d362d7405492ef30862c645a8850f15e5008e013800b00722ccc2d685a500762c640118b5d01ae0f0456f402380722ccc00580270b5a008c36980e11136238c0058b29003e2d2438e8b33004e16942d6893f1286124c0318735041a501a01dc0391666002c01385a50b5a01dc01e8b5c807326e40138581033a002c2d2803919ca02a402f8c8107be05cc3334039804e002c07b80270b02067400585a500721c7401d803d80ba035a01dccc9003e343201cc01d004e002c2d291fb1992017400f876f002623cc94f96070072329c1e580cf2eba0fcc25390a88073002c01391fb00ba1dbc47c801d0a121d5412883f908ae45dc33883932f39009e013803930aa342c021803b09c200f40228ca7001600fc04d40458016529c1f081fb0b6e03e43e38419007f0e04249403d80161384a538c63185627fc06088f3008a00f201dc0b509260e3c4608043001600fc01d404389c2002c583804316ba0144a6884931692623c026405180161c7c02e8b1903560c4cb888737009b24bc5a840438016138458385c32f2a01dca088af3163201ec5944039804e002c3a3805d009a322c021803931d233fa021c027009a322c59f83d90a260144482804312262e7c67f801d25ae37ec67a93050801010e013804d1916002c02e8c4b01be1c7c02188f324820ec45dd404d80161d1c28994d111ae124c05a8ced1896623c67a850f042100e602688f301ca016c6064027804e3344005805d009a23e44558039189647842494039804e002c02e803902be0134479924119a2124c05a805519165edc02988e518190156005805d009a23e44558717285e2a62029c00b19fe067440f40438332002a01cc0270072010a028c00b05be2eea01cc0270071010e005805d19fe00740ce804d11e6475c92080990086322a026c00b26da5adc676801f1971010ea498210804f145401397d902be1674599800b02fe3204104993119c9009e2ce99310086009c6538b5d07b2002c02e80b317ae00dc4799241284a057c16a402780161ce40d58027163207dc583852716a202cc360982515bd009e005805d0b7e4c6c482931926da01140138c15003e057c40f8c92808b002c02e878b0925009e00581ab18e60b7c013404382fe0b5201fc1eb004d00f661c801f18a500ee0bf949304a100de005876d0aaa007ca2c403599ca01dc640402b81e6524c60e402980ba002a013c00f0015009612883ed22ed007e00f9223268a09e422086b3091a091c9de84cd0f461b2453a870906ed007e911822b268a110435987a30a561c2428c803b0086133404b926109fd002e00f800b01d201aa005c02500ae00a4032800b010600ac427400b80160ff400583f90011002e0058027003e02d401a85cf22f1002e014806501060f6405a801f00165a6c035400b804a015c014806501060594427800b201900ae1dc802a806b00a4032801f07b60f5c03597f100dd00a603b8037011e00d40af8029010607ec035801d07c200ac1e180130312517201bc0350052020c3b1801f0e5a0f2c18e803700d600741f080130016144c4679060806f0c74396809f003d00d603b803680530a5c00f4027804a009c05f806a804f009402b89b90b62) (ReplayFast.packedGroup 4 0x580050006003c00680150002001c1f08041016a028405c83810e36143c23c86450059000e007800d000e1e1400e80092b9e0124001400f802a001c007805d0f0a001400e8002800f001400380db002a01dc008805d003a000c007401180ee007403480110007000c0094015800a005c4dc8019002a4a5c4dc80da802b007c00a4019803a006a00bc00513720062008c05d00960f0c0344007816a1b34a3f80208007005c17f81e3000e0fb41919493252e05dc0c492a90002470400193e306e2043c12482d1059e592c0de96d100e1000e1b782cf04e1000600580010052009c03b8003161a54a447c88ab0e3e2d8405a97732f8a2d5c28782508007000402e869f0d7a000cb2d8027062e0f7c64486450052008c05a85af14d621a40128010804f02d4010c029002d00661c780da801b02d400c4001811a02743988001001a009c94d83d5005660ec051850f010e5184017804707025634010402b811a0274398800d004e4a6c1ed808a804f0004013808b0ec602b401580a3011a00c404e402b806600ac0234033804e60a4045402b805e009c045850f010e24249a58001013a6174010d4d100410036000808d0d8a1b040519305010d000604680010d7a002a000c0a7005600cc046809d0e620344006815f00021e3448292c3316e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37245 : (runProg 6 (evenMask 217) (s37245,get4 s37245 0) p37245).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [21] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4231 := (m.poolC true [22, 49] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5984 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h48 h64 h74 h78 h86 h91 h96 h103 h106 h110 h112 h120 h124
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37245 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3427,Z7351,(R u1 Z5 1)⟩,⟨(R u78 Z785 78),Z4388,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R Z1603 u96 96),(R Z5254 u120 120),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2560,Z6642,Z2560,Z2560⟩⟩,⟨⟨(R u68 Z172 68),Z3718,(R Z7483 u110 110),(R u68 Z172 68)⟩,⟨Z1023,(R Z4678 u120 120),Z1023,Z1023⟩,⟨(R u68 Z1862 68),(R Z5555 u120 120),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2739 117),Z6872,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z387,Z3880,(R Z7677 u64 64),Z387⟩,⟨(R u32 Z1200 32),Z4944,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2053 u39 39),(R Z5836 u124 124),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u121 Z2936 121),(R Z7038 u74 74),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z637,(R (R Z4175 u86 86) u120 120),(R (R Z7814 u64 64) u110 110),Z637⟩,⟨(R u32 Z1407 32),(R (R Z5084 u86 86) u120 120),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2295,Z6198,Z2295,Z2295⟩,⟨(R Z3208 u110 110),Z7195,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3527,(R Z7410 u64 64),(R u65 Z25 65)⟩,⟨Z885,Z4418,Z885,Z885⟩,⟨(R u1 Z1663 1),Z5328,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,Z6725,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z218 65),Z3762,Z7555,(R u65 Z218 65)⟩,⟨Z1090,(R Z4700 u124 124),Z1090,Z1090⟩,⟨Z1928,Z5580,Z1928,Z1928⟩,⟨(R u53 Z2756 53),Z6912,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4058,(R Z7701 u110 110),(R (R Z466 u14 14) u42 42)⟩,⟨(R u121 Z1271 121),Z4993,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2126 121),(R (R Z5870 u120 120) u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2955 57),(R Z7093 u74 74),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z710,Z4222,(R Z7837 u110 110),Z710⟩,⟨Z1475,(R Z5133 u86 86),Z1475,Z1475⟩,⟨Z2347,(R Z6292 u64 64),Z2347,Z2347⟩,⟨Z3247,Z7232,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3586,Z7439,(R u68 (R u65 Z64 65) 68)⟩,⟨Z940,(R Z4504 u124 124),Z940,Z940⟩,⟨(R u106 Z1755 106),(R Z5386 u120 120),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2667,Z6762,Z2667,Z2667⟩⟩,⟨⟨(R Z303 u39 39),Z3803,(R Z7622 u64 64),(R Z303 u39 39)⟩,⟨Z1152,(R Z4722 u124 124),Z1152,Z1152⟩,⟨Z1966,(R Z5698 u120 120),Z1966,Z1966⟩,⟨(R u53 Z2817 53),Z6944,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4106 u120 120),Z7730,(R u4 Z551 4)⟩,⟨Z1313,(R Z5033 u124 124),Z1313,Z1313⟩,⟨Z2212,Z6022,Z2212,Z2212⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7131 u74 74),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z732,Z4250,Z732,Z732⟩,⟨Z1509,(R Z5178 u86 86),Z1509,Z1509⟩,⟨(R u103 Z2438 103),Z6358,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3331,(R Z7264 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3633,Z7466,(R u4 Z156 4)⟩,⟨(R u4 Z982 4),Z4626,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1822 4),(R Z5413 u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2715 u120 120),Z6823,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u4 Z345 4),Z3858,(R Z7651 u64 64),(R u4 Z345 4)⟩,⟨Z1174,(R (R Z4918 u86 86) u124 124),Z1174,Z1174⟩,⟨(R u103 Z2016 103),(R (R Z5811 u120 120) u124 124),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u57 Z2914 57),(R Z7005 u110 110),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z612,(R Z4136 u86 86),(R (R Z7765 u64 64) u110 110),Z612⟩,⟨(R u91 Z1377 91),(R Z5055 u124 124),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2237,(R Z6110 u74 74),Z2237,Z2237⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7168 u74 74) u110 110),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z749,(R Z4298 u120 120),Z749,Z749⟩,⟨(R u32 Z1563 32),Z5196,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u48 Z2463 48),Z6486,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3380,(R Z7291 u64 64),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3446,(R Z7366 u110 110),(R u1 Z10 1)⟩,⟨(R u1 Z814 1),Z4400,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1611 32),Z5284,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2583,Z6668,Z2583,Z2583⟩⟩,⟨⟨(R u1 Z176 1),Z3729,(R Z7488 u64 64),(R u1 Z176 1)⟩,⟨(R u53 Z1033 53),(R Z4683 u124 124),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u53 Z1879 53),Z5561,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2743 117),(R Z6882 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3884,(R Z7681 u64 64),(R u1 Z398 1)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R Z4949 u124 124),(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨(R u57 Z2095 57),Z5856,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2940 121),(R (R Z7052 u64 64) u74 74),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4182 u86 86),(R Z7819 u110 110),(R u78 Z681 78)⟩,⟨(R u91 Z1422 91),(R Z5103 u86 86),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2316,Z6222,Z2316,Z2316⟩,⟨Z3230,Z7199,Z3230,Z3230⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3534,(R Z7422 u64 64),(R u65 Z29 65)⟩,⟨Z894,Z4480,Z894,Z894⟩,⟨Z1706,Z5335,Z1706,Z1706⟩,⟨Z2639,(R Z6734 u74 74),Z2639,Z2639⟩⟩,⟨⟨(R Z249 u14 14),Z3776,(R (R Z7563 u64 64) u110 110),(R Z249 u14 14)⟩,⟨Z1099,Z4706,Z1099,Z1099⟩,⟨Z1935,(R Z5585 u124 124),Z1935,Z1935⟩,⟨(R u53 Z2760 53),Z6917,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z514 u27 27),Z4076,Z7710,(R Z514 u27 27)⟩,⟨(R u121 Z1279 121),(R Z4998 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R u106 Z2183 106) u110 110),Z5962,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R Z7106 u64 64) u74 74),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z714,Z4231,(R Z7841 u64 64),Z714⟩,⟨Z1487,(R Z5137 u86 86),Z1487,Z1487⟩,⟨(R u48 Z2362 48),Z6306,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3260,Z7242,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3593,(R Z7443 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u91 Z948 91),Z4512,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1779,Z5392,Z1779,Z1779⟩,⟨Z2673,Z6782,Z2673,Z2673⟩⟩,⟨⟨(R u103 Z316 103),Z3826,(R Z7631 u64 64),(R u103 Z316 103)⟩,⟨Z1157,(R Z4728 u124 124),Z1157,Z1157⟩,⟨Z1973,(R Z5704 u120 120),Z1973,Z1973⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z6958 u64 64),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u4 Z560 4),Z4114,(R Z7737 u110 110),(R u4 Z560 4)⟩,⟨(R Z1335 u74 74),(R Z5043 u120 120),(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨Z2219,Z6042,Z2219,Z2219⟩,⟨Z3072,(R Z7143 u74 74),Z3072,Z3072⟩⟩,⟨⟨Z736,Z4266,Z736,Z736⟩,⟨Z1518,(R Z5182 u86 86),Z1518,Z1518⟩,⟨(R u103 Z2442 103),Z6390,(R u103 Z2442 103),(R u103 Z2442 103)⟩,⟨Z3341,(R Z7277 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3642,(R Z7470 u110 110),(R u68 Z160 68)⟩,⟨(R u4 Z989 4),Z4632,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1831 4),Z5417,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2721 53),(R Z6828 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3862,Z7658,(R u4 Z352 4)⟩,⟨Z1179,Z4925,Z1179,Z1179⟩,⟨(R u103 Z2023 103),Z5816,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u57 Z2920 57),(R Z7023 u110 110),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z619,(R Z4157 u86 86),(R Z7781 u64 64),Z619⟩,⟨(R u91 Z1385 91),(R Z5061 u86 86),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2241,(R Z6126 u74 74),Z2241,Z2241⟩,⟨Z3177,(R (R Z7172 u64 64) u74 74),Z3177,Z3177⟩⟩,⟨⟨Z753,(R Z4302 u124 124),Z753,Z753⟩,⟨Z1573,(R Z5205 u124 124),Z1573,Z1573⟩,⟨(R u48 Z2472 48),(R Z6518 u110 110),(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3386,(R Z7303 u110 110),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3491,(R Z7391 u64 64),(R u1 Z14 1)⟩,⟨(R u65 Z849 65),(R Z4405 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u32 Z1618 32),Z5301,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2600,(R Z6690 u110 110),Z2600,Z2600⟩⟩,⟨⟨(R u1 Z192 1),Z3738,(R Z7511 u64 64),(R u1 Z192 1)⟩,⟨(R u117 Z1064 117),Z4688,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1905 117),Z5572,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2748 117),(R Z6899 u74 74),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3954,(R Z7686 u64 64),(R u65 Z428 65)⟩,⟨Z1235,Z4970,Z1235,Z1235⟩,⟨(R u57 Z2102 57),(R Z5861 u124 124),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2944 121),(R Z7070 u74 74),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u110 110),(R Z4188 u86 86),(R Z7828 u110 110),(R (R u78 (R Z701 u74 74) 78) u110 110)⟩,⟨Z1450,(R Z5110 u86 86),Z1450,Z1450⟩,⟨Z2321,Z6234,Z2321,Z2321⟩,⟨(R Z3234 u64 64),Z7213,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3546,Z7426,(R u65 Z33 65)⟩,⟨(R Z913 u86 86),Z4492,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R Z1736 u42 42),Z5339,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2649,(R (R Z6744 u74 74) u110 110),Z2649,Z2649⟩⟩,⟨⟨(R u78 Z256 78),Z3783,(R Z7577 u64 64),(R u78 Z256 78)⟩,⟨Z1129,(R (R Z4712 u120 120) u124 124),Z1129,Z1129⟩,⟨Z1945,(R Z5676 u120 120),Z1945,Z1945⟩,⟨(R u117 Z2784 117),(R Z6931 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u91 Z525 91),Z4088,Z7721,(R u91 Z525 91)⟩,⟨Z1299,Z5024,Z1299,Z1299⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u110 110),Z5978,(R (R u106 (R Z2187 u74 74) 106) u110 110),(R (R u106 (R Z2187 u74 74) 106) u110 110)⟩,⟨(R u57 Z3000 57),(R Z7112 u74 74),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z718,(R Z4238 u120 120),(R (R Z7845 u64 64) u110 110),Z718⟩,⟨Z1498,(R (R Z5161 u86 86) u120 120),Z1498,Z1498⟩,⟨(R u48 Z2405 48),Z6326,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R Z7247 u64 64),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3609,(R Z7449 u110 110),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u91 Z958 91),Z4604,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u103 Z1796 103),Z5403,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2680,Z6791,Z2680,Z2680⟩⟩,⟨⟨(R u103 Z323 103),Z3830,(R Z7639 u110 110),(R u103 Z323 103)⟩,⟨Z1162,(R Z4905 u86 86),Z1162,Z1162⟩,⟨(R u103 Z2005 103),(R Z5792 u120 120),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z6977,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4122 u86 86),(R Z7753 u64 64),(R u4 Z566 4)⟩,⟨(R Z1340 u74 74),(R Z5047 u120 120),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨Z2223,Z6078,Z2223,Z2223⟩,⟨(R Z3077 u64 64),(R Z7153 u74 74),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z740,Z4282,Z740,Z740⟩,⟨(R u78 Z1545 78),(R Z5186 u86 86),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2446,Z6422,Z2446,Z2446⟩,⟨Z3355,(R Z7282 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3671,(R Z7475 u110 110),(R u68 Z164 68)⟩,⟨(R u68 Z1004 68),(R Z4640 u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1838 4),Z5527,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2727 53),Z6842,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3868,Z7665,(R u68 Z366 68)⟩,⟨(R u32 Z1184 32),Z4932,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u103 Z2027 103),Z5826,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u57 Z2927 57),Z7029,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z627 78),(R Z4166 u86 86),(R Z7787 u110 110),(R u78 Z627 78)⟩,⟨(R u91 Z1389 91),(R (R Z5070 u86 86) u124 124),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u48 Z2249 48),(R (R Z6154 u74 74) u110 110),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3182 u64 64),Z7185,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z757,Z4308,Z757,Z757⟩,⟨(R u91 Z1592 91),Z5227,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R u48 Z2479 48) u64 64),Z6546,(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,⟨Z3413,(R Z7319 u64 64),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3501,Z7405,(R u65 Z20 65)⟩,⟨Z864,(R Z4410 u124 124),Z864,Z864⟩,⟨(R (R u32 Z1629 32) u64 64),(R (R Z5307 u120 120) u124 124),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2607,(R Z6710 u64 64),Z2607,Z2607⟩⟩,⟨⟨(R u65 Z208 65),Z3758,(R Z7527 u110 110),(R u65 Z208 65)⟩,⟨(R Z1070 u86 86),(R Z4695 u120 120),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5576,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2752 117),Z6905,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4051 u86 86),Z7692,(R Z461 u14 14)⟩,⟨(R u57 Z1254 57),(R Z4975 u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5866 u124 124),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2948 57),(R (R Z7078 u74 74) u110 110),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z706,Z4200,(R Z7833 u110 110),Z706⟩,⟨Z1471,(R Z5114 u86 86),Z1471,Z1471⟩,⟨(R Z2342 u110 110),(R Z6278 u110 110),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3243,Z7227,Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3564,Z7431,(R u4 (R u1 Z37 1) 4)⟩,⟨Z917,(R Z4498 u120 120),Z917,Z917⟩,⟨(R u106 Z1746 106),(R Z5359 u120 120),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2662,Z6752,Z2662,Z2662⟩⟩,⟨⟨Z281,Z3793,(R Z7596 u64 64),Z281⟩,⟨Z1141,(R Z4716 u120 120),Z1141,Z1141⟩,⟨Z1954,(R Z5683 u120 120),Z1954,Z1954⟩,⟨Z2806,Z6937,Z2806,Z2806⟩⟩,⟨⟨(R u91 Z538 91),Z4102,(R Z7726 u64 64),(R u91 Z538 91)⟩,⟨Z1305,Z5028,Z1305,Z1305⟩,⟨Z2196,Z5994,Z2196,Z2196⟩,⟨(R u57 Z3011 57),(R (R Z7117 u64 64) u74 74),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z723,(R Z4243 u124 124),(R Z7849 u110 110),Z723⟩,⟨(R u32 Z1502 32),(R Z5167 u86 86),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2413,Z6342,Z2413,Z2413⟩,⟨(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),Z7259,(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3616,Z7456,(R u4 Z146 4)⟩,⟨(R u4 Z973 4),(R Z4610 u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1805,(R Z5408 u120 120),Z1805,Z1805⟩,⟨Z2689,Z6806,Z2689,Z2689⟩⟩,⟨⟨(R u4 Z335 4),Z3837,Z7643,(R u4 Z335 4)⟩,⟨Z1166,(R Z4913 u86 86),Z1166,Z1166⟩,⟨(R u103 Z2010 103),(R Z5807 u120 120),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z2881 u64 64),(R Z6991 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4128 u86 86),(R Z7758 u64 64),(R u68 Z589 68)⟩,⟨(R u91 Z1373 91),(R (R Z5051 u120 120) u124 124),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2230,(R Z6098 u64 64),Z2230,Z2230⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7161 u74 74),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z745,Z4291,Z745,Z745⟩,⟨(R u32 Z1556 32),(R (R Z5190 u86 86) u124 124),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u48 Z2456 48),(R Z6448 u64 64),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3373,(R Z7287 u110 110),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3679,(R Z7479 u110 110),(R u68 Z168 68)⟩,⟨(R u68 Z1012 68),Z4673,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1854 68),Z5531,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2735 53),(R Z6855 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3876,Z7673,(R u68 Z373 68)⟩,⟨(R u32 Z1191 32),Z4936,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u48 Z2041 48),Z5831,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u121 Z2932 121),(R (R Z7033 u64 64) u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4170 u86 86),(R Z7795 u64 64),(R u78 Z632 78)⟩,⟨(R u91 Z1393 91),(R Z5076 u86 86),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2266 u42 42),(R (R Z6168 u64 64) u74 74),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3199,Z7189,Z3199,Z3199⟩⟩,⟨⟨(R u32 Z766 32),Z4374,(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R u91 Z1596 91),(R Z5232 u124 124),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6586 u110 110),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3420,Z7334,Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3428,(R Z7352 u64 64),(R u1 Z7 1)⟩,⟨(R u78 Z786 78),Z4390,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u32 Z1607 32),(R Z5255 u124 124),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2576,(R Z6658 u110 110),Z2576,Z2576⟩⟩,⟨⟨(R u68 Z173 68),Z3719,(R Z7484 u110 110),(R u68 Z173 68)⟩,⟨(R u53 Z1027 53),(R Z4679 u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1863 68),(R Z5556 u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2740 117),(R Z6873 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3881,(R Z7678 u110 110),(R u1 Z389 1)⟩,⟨(R u32 Z1202 32),Z4946,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u103 Z2060 103),Z5837,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u121 Z2937 121),(R Z7042 u74 74),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z641,(R (R Z4176 u86 86) u120 120),(R Z7816 u64 64),Z641⟩,⟨(R u32 Z1412 32),(R (R Z5085 u86 86) u124 124),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2297,Z6206,Z2297,Z2297⟩,⟨(R Z3209 u110 110),Z7196,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3528,Z7411,(R u65 Z26 65)⟩,⟨Z887,Z4420,Z887,Z887⟩,⟨(R u65 Z1689 65),Z5331,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2623,Z6729,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z219 65),Z3763,(R Z7556 u64 64),(R u65 Z219 65)⟩,⟨Z1093,Z4701,Z1093,Z1093⟩,⟨Z1929,(R (R Z5581 u120 120) u124 124),Z1929,Z1929⟩,⟨(R u53 Z2757 53),(R Z6913 u110 110),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z493,Z4060,Z7703,Z493⟩,⟨(R u121 (R u91 Z1274 91) 121),Z4994,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u121 Z2128 121),(R Z5871 u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2977 121),(R (R Z7094 u64 64) u74 74),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z711,Z4224,(R Z7838 u110 110),Z711⟩,⟨Z1476,(R (R Z5134 u86 86) u120 120),Z1476,Z1476⟩,⟨(R u48 Z2350 48),Z6294,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3256,Z7233,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3587,(R Z7440 u110 110),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z941 u27 27),Z4506,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1761,(R Z5387 u124 124),Z1761,Z1761⟩,⟨Z2668,(R Z6763 u64 64),Z2668,Z2668⟩⟩,⟨⟨(R Z304 u39 39),Z3806,(R Z7626 u64 64),(R Z304 u39 39)⟩,⟨Z1153,(R Z4724 u124 124),Z1153,Z1153⟩,⟨Z1969,(R Z5699 u124 124),Z1969,Z1969⟩,⟨(R u53 Z2819 53),(R Z6945 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4107 u120 120),(R Z7731 u64 64),(R u4 Z554 4)⟩,⟨Z1314,Z5034,Z1314,Z1314⟩,⟨Z2213,(R Z6028 u64 64),Z2213,Z2213⟩,⟨(R u121 Z3039 121),(R Z7135 u74 74),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z733,Z4252,Z733,Z733⟩,⟨(R u32 Z1511 32),(R (R Z5179 u86 86) u120 120),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2439,Z6362,Z2439,Z2439⟩,⟨Z3335,Z7266,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3635,(R Z7467 u64 64),(R u4 Z157 4)⟩,⟨(R u4 Z984 4),Z4628,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1825 4),(R Z5414 u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2716 u124 124),Z6824,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u4 Z346 4),Z3859,Z7653,(R u4 Z346 4)⟩,⟨Z1176,(R Z4919 u86 86),Z1176,Z1176⟩,⟨(R u103 Z2018 103),(R Z5812 u120 120),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u57 Z2916 57),(R Z7008 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z614,(R Z4143 u86 86),(R Z7767 u64 64),Z614⟩,⟨(R u91 Z1379 91),Z5056,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2238,(R Z6114 u74 74),Z2238,Z2238⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R (R Z7169 u64 64) u74 74) u110 110),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z750,(R Z4299 u120 120),Z750,Z750⟩,⟨Z1567,Z5200,Z1567,Z1567⟩,⟨(R u48 Z2465 48),(R Z6492 u64 64),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3382,(R Z7292 u64 64),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3465,Z7368,(R u1 Z11 1)⟩,⟨(R u65 Z840 65),Z4402,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1612 32),Z5286,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2585,(R Z6669 u64 64),Z2585,Z2585⟩⟩,⟨⟨(R u1 Z180 1),Z3733,Z7499,(R u1 Z180 1)⟩,⟨(R u53 Z1038 53),(R Z4684 u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1888 53),(R Z5562 u120 120),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2744 117),(R Z6883 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z401 1),Z3885,(R Z7682 u110 110),(R u1 Z401 1)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),Z4950,(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨(R u57 Z2097 57),(R (R Z5857 u120 120) u124 124),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2941 121),(R Z7066 u74 74),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4184 u86 86),(R Z7822 u64 64),(R u78 Z686 78)⟩,⟨(R u91 Z1423 91),(R Z5106 u86 86),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2318,Z6224,Z2318,Z2318⟩,⟨Z3231,Z7200,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3536,Z7423,(R u65 Z30 65)⟩,⟨Z899,Z4482,Z899,Z899⟩,⟨Z1712,(R Z5336 u120 120),Z1712,Z1712⟩,⟨Z2645,(R Z6736 u74 74),Z2645,Z2645⟩⟩,⟨⟨(R Z250 u14 14),Z3778,(R Z7566 u64 64),(R Z250 u14 14)⟩,⟨Z1100,Z4708,Z1100,Z1100⟩,⟨Z1937,Z5672,Z1937,Z1937⟩,⟨(R u53 Z2761 53),Z6920,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z515,Z4085,(R Z7711 u64 64),Z515⟩,⟨(R u121 Z1280 121),(R Z4999 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u110 110),Z5966,(R (R u106 (R Z2184 u74 74) 106) u110 110),(R (R u106 (R Z2184 u74 74) 106) u110 110)⟩,⟨(R u121 Z2981 121),(R Z7107 u74 74),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z715,Z4232,(R Z7842 u64 64),Z715⟩,⟨Z1495,(R Z5157 u86 86),Z1495,Z1495⟩,⟨Z2401,Z6310,Z2401,Z2401⟩,⟨Z3261,(R Z7244 u110 110),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3594,Z7444,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u91 Z952 91),Z4590,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R Z1787 u39 39),(R Z5393 u120 120),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2677,Z6787,Z2677,Z2677⟩⟩,⟨⟨(R u103 Z317 103),Z3827,(R Z7632 u64 64),(R u103 Z317 103)⟩,⟨Z1158,Z4730,Z1158,Z1158⟩,⟨(R Z1974 u110 110),(R Z5705 u124 124),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2845 117),(R Z6970 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z561 4),Z4116,(R Z7740 u64 64),(R u4 Z561 4)⟩,⟨(R Z1337 u74 74),(R Z5044 u124 124),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨Z2220,Z6050,Z2220,Z2220⟩,⟨(R Z3073 u64 64),(R (R Z7144 u64 64) u74 74),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z737,Z4267,Z737,Z737⟩,⟨(R u78 Z1532 78),(R (R Z5183 u86 86) u120 120),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2443,Z6394,Z2443,Z2443⟩,⟨Z3351,(R Z7279 u110 110),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3644,Z7472,(R u68 Z161 68)⟩,⟨(R u4 Z990 4),(R Z4634 u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1834 4),Z5523,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2724 53),Z6836,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3863,(R Z7659 u64 64),(R u4 Z353 4)⟩,⟨Z1180,Z4928,Z1180,Z1180⟩,⟨(R u103 Z2024 103),Z5823,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u57 Z2921 57),Z7025,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4159 u86 86),Z7782,(R Z620 u14 14)⟩,⟨(R u91 Z1386 91),(R Z5064 u86 86),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2242,(R Z6130 u74 74),Z2242,Z2242⟩,⟨(R Z3179 u64 64),Z7173,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z754,(R Z4303 u124 124),Z754,Z754⟩,⟨(R Z1579 u27 27),Z5207,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R (R u48 Z2475 48) u64 64),Z6526,(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,⟨Z3388,Z7304,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3493,(R Z7396 u64 64),(R u1 Z15 1)⟩,⟨(R u65 Z851 65),(R Z4406 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u32 Z1620 32),Z5302,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2601,(R Z6694 u110 110),Z2601,Z2601⟩⟩,⟨⟨(R u65 Z202 65),Z3739,(R Z7518 u110 110),(R u65 Z202 65)⟩,⟨(R u117 Z1065 117),Z4690,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1907 117),(R Z5573 u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2749 117),(R (R Z6900 u64 64) u74 74),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z3959 u120 120),(R Z7687 u64 64),(R u65 Z430 65)⟩,⟨(R u57 Z1242 57),Z4971,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z5863 u120 120) u124 124),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2945 121),(R Z7071 u74 74),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u110 110),Z4190,(R (R Z7829 u64 64) u110 110),(R (R u78 (R Z703 u74 74) 78) u110 110)⟩,⟨Z1459,(R (R Z5111 u86 86) u120 120),Z1459,Z1459⟩,⟨Z2332,Z6238,Z2332,Z2332⟩,⟨(R Z3235 u64 64),Z7224,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3548,Z7428,(R u65 Z34 65)⟩,⟨Z914,Z4493,Z914,Z914⟩,⟨(R u106 Z1740 106),Z5354,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2659,(R Z6746 u74 74),Z2659,Z2659⟩⟩,⟨⟨(R u78 Z263 78),Z3784,Z7586,(R u78 Z263 78)⟩,⟨Z1134,(R Z4713 u120 120),Z1134,Z1134⟩,⟨Z1946,(R Z5677 u124 124),Z1946,Z1946⟩,⟨(R u117 Z2785 117),Z6933,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u91 Z531 91),Z4090,(R Z7722 u64 64),(R u91 Z531 91)⟩,⟨Z1300,(R Z5025 u120 120),Z1300,Z1300⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u110 110),Z5982,(R (R u106 (R Z2188 u74 74) 106) u110 110),(R (R u106 (R Z2188 u74 74) 106) u110 110)⟩,⟨(R u57 Z3001 57),(R Z7113 u74 74),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z719,(R Z4239 u120 120),Z7846,Z719⟩,⟨Z1499,(R (R Z5162 u86 86) u124 124),Z1499,Z1499⟩,⟨(R u48 Z2407 48),Z6330,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),Z7254,(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3613,Z7451,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u91 Z961 91),(R Z4606 u120 120),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u103 Z1797 103),(R Z5404 u120 120),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2681,(R Z6792 u64 64),Z2681,Z2681⟩⟩,⟨⟨(R u103 Z327 103),Z3832,Z7640,(R u103 Z327 103)⟩,⟨Z1163,(R Z4907 u86 86),Z1163,Z1163⟩,⟨(R u103 Z2007 103),Z5794,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2866,(R Z6978 u110 110),Z2866,Z2866⟩⟩,⟨⟨(R u68 Z577 68),(R Z4124 u86 86),Z7754,(R u68 Z577 68)⟩,⟨(R u91 Z1368 91),(R Z5048 u124 124),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2224,(R Z6086 u110 110),Z2224,Z2224⟩,⟨(R Z3078 u64 64),(R Z7156 u74 74),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z741,Z4284,Z741,Z741⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R (R Z5187 u86 86) u120 120) u124 124),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u103 Z2447 103),Z6426,(R u103 Z2447 103),(R u103 Z2447 103)⟩,⟨Z3357,Z7284,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3674,Z7476,(R u68 Z165 68)⟩,⟨(R u68 Z1006 68),Z4644,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1848 68),(R Z5528 u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2728 53),(R Z6847 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3873,(R Z7666 u64 64),(R u68 Z367 68)⟩,⟨Z1186,(R Z4933 u120 120),Z1186,Z1186⟩,⟨(R u103 Z2028 103),Z5827,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u57 Z2928 57),(R Z7030 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z628 78),(R Z4167 u86 86),(R Z7790 u64 64),(R u78 Z628 78)⟩,⟨(R u91 Z1390 91),(R Z5071 u86 86),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2250,(R Z6158 u74 74),Z2250,Z2250⟩,⟨Z3183,Z7186,Z3183,Z3183⟩⟩,⟨⟨Z758,Z4309,Z758,Z758⟩,⟨Z1593,Z5229,Z1593,Z1593⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6562,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3415,Z7330,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3503,Z7406,(R u65 Z21 65)⟩,⟨Z875,(R Z4412 u124 124),Z875,Z875⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5308 u120 120),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2608,(R Z6712 u64 64),Z2608,Z2608⟩⟩,⟨⟨(R u65 Z212 65),Z3759,(R Z7530 u64 64),(R u65 Z212 65)⟩,⟨Z1082,(R Z4696 u120 120),Z1082,Z1082⟩,⟨(R u117 Z1914 117),(R Z5577 u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2753,Z6908,Z2753,Z2753⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4052 u86 86),Z7695,(R (R Z462 u14 14) u42 42)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z4976 u124 124),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u121 Z2121 121),(R Z5867 u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2950 57),(R Z7080 u74 74),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z707,Z4206,Z7834,Z707⟩,⟨Z1472,(R Z5129 u86 86),Z1472,Z1472⟩,⟨(R Z2344 u110 110),Z6282,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3244,Z7228,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3566,Z7432,(R u4 (R u1 Z38 1) 4)⟩,⟨Z924,(R Z4499 u120 120),Z924,Z924⟩,⟨(R u106 Z1749 106),(R Z5360 u124 124),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2663,Z6757,Z2663,Z2663⟩⟩,⟨⟨Z289,Z3799,(R Z7604 u64 64),Z289⟩,⟨Z1146,(R Z4718 u120 120),Z1146,Z1146⟩,⟨Z1957,(R Z5684 u124 124),Z1957,Z1957⟩,⟨(R u53 Z2807 53),Z6940,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z541,Z4103,(R Z7727 u110 110),Z541⟩,⟨Z1309,Z5030,Z1309,Z1309⟩,⟨Z2198,Z6002,Z2198,Z2198⟩,⟨(R u57 Z3013 57),(R Z7122 u74 74),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z724,(R Z4244 u124 124),(R (R Z7850 u64 64) u110 110),Z724⟩,⟨(R u32 Z1504 32),(R (R Z5168 u86 86) u120 120),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2414,(R Z6348 u64 64),Z2414,Z2414⟩,⟨Z3317,(R Z7261 u110 110),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3617,(R Z7457 u110 110),(R u4 Z152 4)⟩,⟨(R u4 Z976 4),(R Z4612 u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u103 Z1808 103),(R Z5409 u124 124),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2690,Z6816,Z2690,Z2690⟩⟩,⟨⟨(R u4 Z339 4),Z3840,Z7646,(R u4 Z339 4)⟩,⟨Z1167,(R Z4915 u86 86),Z1167,Z1167⟩,⟨(R u103 Z2011 103),(R Z5808 u124 124),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R Z2883 u64 64),Z6995,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4133 u86 86),(R Z7759 u110 110),(R u68 Z590 68)⟩,⟨(R u91 Z1374 91),(R Z5052 u120 120),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2233,(R Z6100 u64 64),Z2233,Z2233⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7162 u64 64) u74 74),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z746,Z4293,Z746,Z746⟩,⟨(R u32 Z1557 32),(R (R Z5191 u86 86) u124 124),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u48 Z2458 48),Z6470,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3375,(R Z7288 u110 110),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3691,Z7480,(R u68 Z169 68)⟩,⟨(R u68 Z1013 68),Z4674,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1857 68),Z5551,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2736 53),(R Z6862 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3877,(R Z7674 u110 110),(R u68 Z377 68)⟩,⟨(R u32 Z1193 32),Z4938,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u48 Z2044 48),(R (R Z5832 u120 120) u124 124),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u121 Z2933 121),Z7034,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4171 u86 86),(R Z7796 u64 64),(R u78 Z633 78)⟩,⟨Z1394,(R Z5079 u86 86),Z1394,Z1394⟩,⟨(R u106 Z2270 106),Z6174,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3205 u110 110),Z7190,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u48 (R u32 Z768 32) 48),Z4375,(R u48 (R u32 Z768 32) 48),(R u48 (R u32 Z768 32) 48)⟩,⟨(R u91 Z1597 91),Z5233,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6600 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3422,Z7337,Z3422,Z3422⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3441,Z7356,(R u1 Z8 1)⟩,⟨(R (R Z809 u96 96) u112 112),Z4392,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u32 Z1608 32),Z5257,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2581,Z6662,Z2581,Z2581⟩⟩,⟨⟨(R u68 Z174 68),Z3721,(R (R Z7485 u64 64) u110 110),(R u68 Z174 68)⟩,⟨(R u53 Z1030 53),(R Z4680 u120 120),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u68 Z1864 68),Z5558,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2741 117),Z6876,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3882,Z7679,(R u1 Z392 1)⟩,⟨Z1205,Z4947,Z1205,Z1205⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z5854 u124 124),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u121 Z2938 121),(R Z7048 u74 74),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z651,(R (R Z4178 u86 86) u124 124),(R Z7817 u64 64),Z651⟩,⟨(R u32 Z1413 32),(R Z5086 u86 86),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2299,Z6210,Z2299,Z2299⟩,⟨Z3211,Z7197,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3530,Z7417,(R u65 Z27 65)⟩,⟨Z888,Z4477,Z888,Z888⟩,⟨(R u65 Z1692 65),Z5332,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2634,(R Z6730 u64 64),Z2634,Z2634⟩⟩,⟨⟨Z225,Z3764,(R Z7561 u110 110),Z225⟩,⟨Z1097,Z4702,Z1097,Z1097⟩,⟨Z1931,(R Z5582 u120 120),Z1931,Z1931⟩,⟨(R u53 Z2758 53),Z6914,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z500,Z4067,(R Z7704 u64 64),Z500⟩,⟨(R u121 (R u91 Z1276 91) 121),Z4996,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u106 Z2164 106),Z5954,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7102 u74 74),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z712,Z4229,(R (R Z7839 u64 64) u110 110),Z712⟩,⟨Z1479,(R (R Z5135 u86 86) u124 124),Z1479,Z1479⟩,⟨(R u48 Z2351 48),Z6298,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3258,Z7235,Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z88,Z3589,Z7441,Z88⟩,⟨(R Z942 u27 27),Z4508,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1765,Z5389,Z1765,Z1765⟩,⟨Z2671,Z6767,Z2671,Z2671⟩⟩,⟨⟨(R Z306 u39 39),Z3808,(R Z7627 u110 110),(R Z306 u39 39)⟩,⟨Z1154,(R Z4726 u124 124),Z1154,Z1154⟩,⟨(R Z1971 u110 110),(R (R Z5702 u120 120) u124 124),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2821 53),Z6954,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4108 u120 120),(R Z7732 u64 64),(R u4 Z555 4)⟩,⟨Z1315,Z5035,Z1315,Z1315⟩,⟨Z2215,(R Z6030 u74 74),Z2215,Z2215⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7136 u64 64) u74 74),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z734,Z4259,Z734,Z734⟩,⟨(R u32 Z1513 32),(R (R Z5180 u86 86) u124 124),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2440,Z6378,Z2440,Z2440⟩,⟨Z3337,Z7269,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3637,Z7468,(R u4 Z158 4)⟩,⟨(R u4 Z986 4),Z4629,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1827 4),(R Z5415 u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z6825 u110 110),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨(R u4 Z347 4),Z3860,Z7655,(R u4 Z347 4)⟩,⟨Z1177,(R Z4920 u86 86),Z1177,Z1177⟩,⟨(R u103 Z2021 103),(R Z5813 u120 120),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u57 Z2917 57),(R Z7015 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z615,(R Z4144 u86 86),(R Z7768 u64 64),Z615⟩,⟨(R u91 Z1381 91),(R Z5057 u86 86),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2239,(R Z6118 u74 74),Z2239,Z2239⟩,⟨Z3158,(R Z7170 u74 74),Z3158,Z3158⟩⟩,⟨⟨Z751,(R Z4300 u120 120),Z751,Z751⟩,⟨Z1568,Z5202,Z1568,Z1568⟩,⟨(R u48 Z2467 48),Z6494,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3384,Z7295,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3488,(R Z7369 u64 64),(R u1 Z12 1)⟩,⟨(R u65 Z843 65),Z4403,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 Z1614 32),(R Z5288 u120 120),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2598,(R Z6672 u64 64),Z2598,Z2598⟩⟩,⟨⟨(R u1 Z182 1),Z3735,Z7501,(R u1 Z182 1)⟩,⟨(R u53 Z1041 53),Z4686,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z5563 u124 124),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u117 Z2745 117),(R Z6886 u74 74),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3886,(R Z7683 u110 110),(R u65 Z424 65)⟩,⟨(R (R Z1233 u96 96) u120 120),Z4951,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u57 Z2099 57),(R Z5859 u120 120),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2942 121),(R (R Z7067 u64 64) u74 74),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4186 u86 86),(R Z7826 u64 64),(R u78 Z692 78)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5107 u86 86),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2319,Z6226,Z2319,Z2319⟩,⟨(R Z3232 u64 64),(R Z7201 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3538,Z7424,(R u65 Z31 65)⟩,⟨Z905,Z4484,Z905,Z905⟩,⟨(R Z1734 u42 42),(R Z5337 u124 124),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2646,(R Z6742 u74 74),Z2646,Z2646⟩⟩,⟨⟨(R Z253 u14 14),Z3780,Z7567,(R Z253 u14 14)⟩,⟨Z1101,(R (R Z4710 u120 120) u124 124),Z1101,Z1101⟩,⟨Z1939,Z5674,Z1939,Z1939⟩,⟨(R u53 Z2762 53),Z6923,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z517 u27 27),Z4086,Z7718,(R Z517 u27 27)⟩,⟨Z1288,Z5000,Z1288,Z1288⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u110 110),Z5970,(R (R u106 (R Z2185 u74 74) 106) u110 110),(R (R u106 (R Z2185 u74 74) 106) u110 110)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7109 u74 74),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z716,Z4233,(R Z7843 u110 110),Z716⟩,⟨Z1496,(R Z5159 u86 86),Z1496,Z1496⟩,⟨(R u48 Z2402 48),Z6314,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3263,Z7245,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3595,Z7447,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u91 Z954 91),Z4592,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1788 u39 39),(R Z5394 u124 124),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2678,Z6788,Z2678,Z2678⟩⟩,⟨⟨Z321,Z3828,Z7637,Z321⟩,⟨Z1160,Z4732,Z1160,Z1160⟩,⟨(R Z1975 u110 110),(R Z5706 u124 124),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z6973,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u4 Z563 4),Z4118,(R Z7747 u64 64),(R u4 Z563 4)⟩,⟨(R Z1338 u74 74),Z5045,(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨Z2221,Z6058,Z2221,Z2221⟩,⟨(R Z3074 u64 64),(R Z7146 u74 74),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z738,Z4268,Z738,Z738⟩,⟨Z1533,(R (R Z5184 u86 86) u124 124),Z1533,Z1533⟩,⟨(R u103 Z2444 103),(R Z6400 u64 64),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3352,Z7280,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3647,(R Z7473 u64 64),(R u68 Z162 68)⟩,⟨(R u68 Z999 68),(R Z4636 u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1836 4),Z5524,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2725 53),Z6837,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3864,Z7661,(R u68 Z361 68)⟩,⟨Z1181,Z4929,Z1181,Z1181⟩,⟨(R u103 Z2025 103),(R Z5824 u120 120),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u57 Z2922 57),(R Z7026 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4160 u86 86),(R Z7783 u110 110),(R Z621 u14 14)⟩,⟨(R u91 Z1387 91),(R Z5065 u86 86),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u48 Z2247 48),(R Z6142 u74 74),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3180 u64 64),Z7176,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z755,(R Z4304 u124 124),Z755,Z755⟩,⟨(R u91 Z1590 91),Z5223,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R u48 Z2477 48) u64 64),Z6528,(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,⟨Z3390,(R Z7306 u64 64),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3495,(R Z7397 u64 64),(R u1 Z16 1)⟩,⟨(R u65 Z854 65),(R Z4407 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u32 Z1623 32),(R Z5303 u120 120),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2602,(R (R Z6700 u64 64) u110 110),Z2602,Z2602⟩⟩,⟨⟨(R u65 Z206 65),Z3741,Z7519,(R u65 Z206 65)⟩,⟨(R u117 Z1067 117),Z4692,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z5574 u124 124),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2750 117),Z6901,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3970,Z7688,(R u65 Z431 65)⟩,⟨(R u57 Z1245 57),Z4973,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5864 u120 120),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z2946,(R Z7076 u74 74),Z2946,Z2946⟩⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u110 110),Z4192,(R Z7831 u64 64),(R (R u78 (R Z704 u74 74) 78) u110 110)⟩,⟨Z1469,(R (R Z5112 u86 86) u124 124),Z1469,Z1469⟩,⟨Z2334,Z6266,Z2334,Z2334⟩,⟨Z3237,Z7225,Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z35,Z3550,Z7429,Z35⟩,⟨(R Z915 u86 86),Z4494,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u106 Z1743 106),Z5355,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2660,(R (R Z6747 u64 64) u74 74),Z2660,Z2660⟩⟩,⟨⟨(R u78 Z269 78),Z3787,(R Z7587 u64 64),(R u78 Z269 78)⟩,⟨Z1135,(R Z4714 u120 120),Z1135,Z1135⟩,⟨Z1949,Z5678,Z1949,Z1949⟩,⟨(R u117 Z2787 117),Z6934,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z532,Z4092,(R Z7723 u110 110),Z532⟩,⟨Z1302,(R Z5026 u124 124),Z1302,Z1302⟩,⟨Z2189,Z5984,Z2189,Z2189⟩,⟨(R u57 Z3002 57),(R (R Z7114 u74 74) u110 110),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z720,(R Z4240 u120 120),(R Z7847 u64 64),Z720⟩,⟨Z1500,(R Z5164 u86 86),Z1500,Z1500⟩,⟨(R u48 Z2408 48),(R Z6334 u110 110),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),Z7255,(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3614,(R Z7452 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨Z966,(R Z4607 u120 120),Z966,Z966⟩,⟨(R u103 Z1802 103),(R Z5405 u124 124),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2683,Z6794,Z2683,Z2683⟩⟩,⟨⟨Z328,Z3833,Z7641,Z328⟩,⟨Z1164,(R Z4909 u86 86),Z1164,Z1164⟩,⟨(R u103 Z2008 103),Z5795,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2878,(R Z6981 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z580 68),(R Z4125 u86 86),(R Z7755 u110 110),(R u68 Z580 68)⟩,⟨(R u91 Z1370 91),Z5049,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2225,Z6090,Z2225,Z2225⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7157 u64 64) u74 74),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z742,Z4289,Z742,Z742⟩,⟨Z1553,(R (R Z5188 u86 86) u120 120),Z1553,Z1553⟩,⟨(R Z2450 u112 112),(R Z6434 u110 110),(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3359,Z7285,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3675,Z7477,(R u68 Z166 68)⟩,⟨(R u68 Z1008 68),Z4646,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1851 68),(R Z5529 u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2729 53),(R Z6852 u110 110),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3874,Z7667,(R u68 Z371 68)⟩,⟨(R u32 Z1187 32),(R Z4934 u124 124),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u103 Z2029 103),(R Z5828 u120 120),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u57 Z2929 57),(R Z7031 u110 110),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4168 u86 86),(R Z7791 u110 110),(R u78 Z629 78)⟩,⟨(R u91 Z1391 91),(R Z5072 u86 86),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u48 Z2259 48),(R Z6162 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3195,(R Z7187 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R u32 Z764 32),Z4310,(R u32 Z764 32),(R u32 Z764 32)⟩,⟨Z1594,Z5230,Z1594,Z1594⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6568 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3417,Z7332,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3505,(R Z7407 u110 110),(R u65 Z23 65)⟩,⟨Z879,Z4414,Z879,Z879⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5309 u120 120),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2610,Z6716,Z2610,Z2610⟩⟩,⟨⟨(R u65 Z213 65),Z3760,(R Z7538 u64 64),(R u65 Z213 65)⟩,⟨Z1087,(R Z4697 u124 124),Z1087,Z1087⟩,⟨(R u117 Z1917 117),(R Z5578 u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2754 53),Z6910,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z464 u42 42),Z4054,(R Z7696 u64 64),(R Z464 u42 42)⟩,⟨(R u121 Z1268 121),Z4977,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2123 121),Z5868,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2951 57),(R (R Z7081 u64 64) u74 74),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z708,Z4208,Z7835,Z708⟩,⟨Z1473,(R Z5130 u86 86),Z1473,Z1473⟩,⟨(R Z2345 u110 110),Z6286,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3245,Z7229,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3568,(R Z7433 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨Z930,(R Z4500 u120 120),Z930,Z930⟩,⟨Z1750,Z5362,Z1750,Z1750⟩,⟨Z2665,Z6758,Z2665,Z2665⟩⟩,⟨⟨Z295,Z3800,(R Z7619 u110 110),Z295⟩,⟨Z1150,(R Z4719 u120 120),Z1150,Z1150⟩,⟨Z1962,Z5686,Z1962,Z1962⟩,⟨(R u53 Z2808 53),(R Z6942 u110 110),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z546,Z4104,(R Z7728 u110 110),Z546⟩,⟨Z1310,Z5031,Z1310,Z1310⟩,⟨Z2207,(R Z6014 u110 110),Z2207,Z2207⟩,⟨(R u121 Z3036 121),(R Z7126 u74 74),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z725,Z4246,(R (R Z7851 u64 64) u110 110),Z725⟩,⟨Z1505,(R (R Z5169 u86 86) u124 124),Z1505,Z1505⟩,⟨Z2417,Z6350,Z2417,Z2417⟩,⟨Z3319,Z7262,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3619,(R Z7460 u64 64),(R u4 Z153 4)⟩,⟨(R u4 Z978 4),Z4616,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1815,Z5411,Z1815,Z1815⟩,⟨(R (R Z2713 u120 120) u124 124),Z6820,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨(R u4 Z340 4),Z3841,(R Z7648 u110 110),(R u4 Z340 4)⟩,⟨Z1169,(R Z4916 u86 86),Z1169,Z1169⟩,⟨(R u103 Z2012 103),Z5809,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R Z2884 u64 64),(R Z7000 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4134 u86 86),(R Z7762 u64 64),(R u68 Z592 68)⟩,⟨(R u91 Z1375 91),(R Z5053 u120 120),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2235,(R Z6102 u74 74),Z2235,Z2235⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7165 u74 74),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z747,Z4296,Z747,Z747⟩,⟨(R u32 Z1561 32),(R Z5192 u86 86),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u48 Z2459 48),(R Z6477 u110 110),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3376,(R (R Z7289 u64 64) u110 110),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3696,Z7481,(R u68 Z170 68)⟩,⟨(R u68 Z1015 68),Z4675,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1859 68),Z5553,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2737 117),Z6867,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3878,Z7675,(R u68 Z378 68)⟩,⟨(R u32 Z1196 32),Z4940,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u48 Z2047 48),(R Z5833 u120 120),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u121 Z2934 121),(R Z7035 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4172 u86 86),Z7806,(R u78 Z634 78)⟩,⟨(R u32 Z1405 32),(R Z5080 u86 86),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u106 Z2272 106),Z6178,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3206,Z7191,Z3206,Z3206⟩⟩,⟨⟨(R u48 (R u32 Z777 32) 48),Z4376,(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨(R u91 Z1598 91),Z5234,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6630,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3424,(R Z7342 u64 64),Z3424,Z3424⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3445,(R Z7361 u64 64),(R u1 Z9 1)⟩,⟨Z811,Z4398,Z811,Z811⟩,⟨(R u32 Z1609 32),(R Z5281 u120 120),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2582,Z6666,Z2582,Z2582⟩⟩,⟨⟨Z175,Z3722,(R Z7487 u64 64),Z175⟩,⟨(R u53 Z1032 53),(R Z4682 u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1871,Z5560,Z1871,Z1871⟩,⟨(R u117 Z2742 117),(R (R Z6880 u64 64) u110 110),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z396 1),Z3883,Z7680,(R u1 Z396 1)⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z4948 u120 120),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2083,Z5855,Z2083,Z2083⟩,⟨(R u121 Z2939 121),(R Z7051 u74 74),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4179 u86 86) u124 124),Z7818,(R u78 Z680 78)⟩,⟨(R Z1418 u27 27),(R Z5087 u86 86),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2304,(R Z6218 u110 110),Z2304,Z2304⟩,⟨Z3229,(R Z7198 u110 110),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3531,Z7421,(R u65 Z28 65)⟩,⟨Z890,Z4479,Z890,Z890⟩,⟨(R u65 Z1700 65),Z5334,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2635,(R Z6733 u74 74),Z2635,Z2635⟩⟩,⟨⟨Z228,Z3775,(R Z7562 u110 110),Z228⟩,⟨Z1098,Z4704,Z1098,Z1098⟩,⟨Z1933,(R Z5583 u120 120),Z1933,Z1933⟩,⟨(R u53 Z2759 53),(R Z6916 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z506,Z4068,Z7706,Z506⟩,⟨(R u121 (R u91 Z1277 91) 121),Z4997,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u106 Z2176 106),(R Z5958 u74 74),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2979 121),(R Z7105 u74 74),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z713,Z4230,Z7840,Z713⟩,⟨Z1485,(R Z5136 u86 86),Z1485,Z1485⟩,⟨Z2356,Z6302,Z2356,Z2356⟩,⟨Z3259,(R Z7237 u64 64),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3591,Z7442,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u91 Z945 91),Z4510,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1773,Z5391,Z1773,Z1773⟩,⟨Z2672,Z6781,Z2672,Z2672⟩⟩,⟨⟨(R Z307 u39 39),Z3823,(R Z7628 u110 110),(R Z307 u39 39)⟩,⟨Z1155,(R Z4727 u124 124),Z1155,Z1155⟩,⟨(R Z1972 u110 110),(R Z5703 u120 120),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2843 117),Z6957,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4112 u124 124),Z7735,(R u4 Z557 4)⟩,⟨Z1325,Z5042,Z1325,Z1325⟩,⟨Z2216,Z6034,Z2216,Z2216⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7141 u74 74) u110 110),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z735,Z4260,Z735,Z735⟩,⟨(R u32 Z1515 32),(R Z5181 u86 86),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u103 Z2441 103),(R Z6386 u110 110),(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3339,Z7275,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3641,Z7469,(R u68 Z159 68)⟩,⟨(R u4 Z987 4),Z4630,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1828 4),(R Z5416 u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R (R Z2718 u120 120) u124 124),Z6827,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩⟩,⟨⟨(R u4 Z351 4),Z3861,(R Z7656 u110 110),(R u4 Z351 4)⟩,⟨Z1178,Z4923,Z1178,Z1178⟩,⟨(R u103 Z2022 103),(R Z5815 u124 124),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u57 Z2918 57),(R Z7021 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z618,(R Z4154 u86 86),(R Z7778 u110 110),Z618⟩,⟨(R u91 Z1384 91),(R Z5059 u86 86),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2240,(R Z6122 u74 74),Z2240,Z2240⟩,⟨Z3175,(R (R Z7171 u64 64) u74 74),Z3175,Z3175⟩⟩,⟨⟨Z752,(R Z4301 u124 124),Z752,Z752⟩,⟨Z1569,(R Z5204 u120 120),Z1569,Z1569⟩,⟨(R u48 Z2469 48),Z6510,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3385,Z7298,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3489,(R Z7387 u64 64),(R u1 Z13 1)⟩,⟨(R u65 Z845 65),Z4404,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 Z1617 32),(R Z5289 u124 124),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2599,Z6677,Z2599,Z2599⟩⟩,⟨⟨(R u1 Z186 1),Z3737,(R Z7508 u110 110),(R u1 Z186 1)⟩,⟨(R u117 Z1062 117),Z4687,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1903 117),Z5565,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2747 117),(R Z6889 u74 74),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z3903 u86 86),(R (R Z7684 u64 64) u110 110),(R u65 Z427 65)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),Z4967,(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨(R u57 Z2100 57),(R Z5860 u124 124),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2943 121),(R Z7068 u74 74),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u110 110),(R Z4187 u86 86),(R Z7827 u110 110),(R (R u78 (R Z700 u74 74) 78) u110 110)⟩,⟨Z1447,(R Z5109 u86 86),Z1447,Z1447⟩,⟨Z2320,(R Z6232 u64 64),Z2320,Z2320⟩,⟨(R Z3233 u64 64),Z7212,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3540,Z7425,(R u65 Z32 65)⟩,⟨(R Z911 u86 86),Z4490,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1735,Z5338,Z1735,Z1735⟩,⟨Z2648,(R Z6743 u74 74),Z2648,Z2648⟩⟩,⟨⟨(R Z254 u14 14),Z3782,Z7576,(R Z254 u14 14)⟩,⟨Z1102,(R (R Z4711 u120 120) u124 124),Z1102,Z1102⟩,⟨Z1942,Z5675,Z1942,Z1942⟩,⟨(R u53 Z2763 53),Z6929,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z519 u27 27),Z4087,(R Z7719 u110 110),(R Z519 u27 27)⟩,⟨Z1293,Z5021,Z1293,Z1293⟩,⟨(R u106 (R Z2186 u74 74) 106),Z5974,(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨Z2999,(R Z7110 u74 74),Z2999,Z2999⟩⟩,⟨⟨Z717,Z4236,(R Z7844 u110 110),Z717⟩,⟨Z1497,(R Z5160 u86 86),Z1497,Z1497⟩,⟨(R u48 Z2404 48),Z6322,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R (R (R Z3311 u112 112) u120 120) u124 124),Z7246,(R (R (R Z3311 u112 112) u120 120) u124 124),(R (R (R Z3311 u112 112) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3596,Z7448,(R u68 (R u65 Z115 65) 68)⟩,⟨Z956,Z4598,Z956,Z956⟩,⟨(R Z1790 u39 39),Z5396,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2679,(R Z6789 u110 110),Z2679,Z2679⟩⟩,⟨⟨(R u103 Z322 103),Z3829,Z7638,(R u103 Z322 103)⟩,⟨Z1161,(R Z4904 u86 86),Z1161,Z1161⟩,⟨(R Z1976 u110 110),Z5790,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2847 117),Z6976,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z564 4),Z4120,Z7752,(R u4 Z564 4)⟩,⟨(R Z1339 u74 74),Z5046,(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨Z2222,Z6074,Z2222,Z2222⟩,⟨(R Z3075 u64 64),(R (R Z7148 u74 74) u110 110),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z739,Z4278,Z739,Z739⟩,⟨(R u78 Z1536 78),(R Z5185 u86 86),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u103 Z2445 103),Z6402,(R u103 Z2445 103),(R u103 Z2445 103)⟩,⟨Z3353,Z7281,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3651,Z7474,(R u68 Z163 68)⟩,⟨(R u68 Z1002 68),(R Z4638 u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1837 4),Z5526,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2726 53),(R Z6838 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3866,(R Z7663 u110 110),(R u68 Z365 68)⟩,⟨Z1182,Z4931,Z1182,Z1182⟩,⟨(R u103 Z2026 103),(R Z5825 u124 124),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u57 Z2926 57),Z7028,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z626 78),(R Z4165 u86 86),(R Z7786 u64 64),(R u78 Z626 78)⟩,⟨(R u91 Z1388 91),(R Z5067 u86 86),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u48 Z2248 48),(R Z6146 u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3181 u64 64),Z7179,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z756,Z4306,Z756,Z756⟩,⟨(R u91 Z1591 91),Z5226,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R u48 Z2478 48) u64 64),(R Z6532 u64 64),(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,⟨Z3412,Z7318,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3498,Z7399,(R u1 Z18 1)⟩,⟨Z859,(R Z4408 u120 120),Z859,Z859⟩,⟨(R (R u32 Z1628 32) u64 64),Z5306,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2605,Z6702,Z2605,Z2605⟩⟩,⟨⟨(R u65 Z207 65),Z3756,Z7520,(R u65 Z207 65)⟩,⟨(R u117 Z1069 117),(R Z4693 u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5575,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2751 117),Z6902,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z436 u74 74),(R Z4049 u86 86),Z7691,(R Z436 u74 74)⟩,⟨(R u57 Z1253 57),Z4974,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5865 u120 120),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2947 57),(R Z7077 u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z705,Z4198,(R Z7832 u64 64),Z705⟩,⟨Z1470,(R Z5113 u86 86),Z1470,Z1470⟩,⟨Z2336,Z6270,Z2336,Z2336⟩,⟨Z3242,(R Z7226 u64 64),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3563,(R Z7430 u110 110),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z916 u86 86),Z4496,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1744,Z5358,Z1744,Z1744⟩,⟨Z2661,Z6749,Z2661,Z2661⟩⟩,⟨⟨(R Z277 u86 86),Z3789,Z7595,(R Z277 u86 86)⟩,⟨Z1137,(R Z4715 u120 120),Z1137,Z1137⟩,⟨Z1950,Z5679,Z1950,Z1950⟩,⟨(R (R Z2805 u86 86) u120 120),Z6935,(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨(R u91 Z535 91),Z4100,Z7725,(R u91 Z535 91)⟩,⟨Z1303,Z5027,Z1303,Z1303⟩,⟨Z2194,Z5986,Z2194,Z2194⟩,⟨(R u57 Z3010 57),(R Z7116 u74 74),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z722,(R Z4242 u124 124),(R Z7848 u64 64),Z722⟩,⟨(R u32 Z1501 32),(R Z5166 u86 86),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u48 Z2411 48),Z6338,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),(R Z7256 u64 64),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3615,Z7455,(R u4 Z145 4)⟩,⟨Z970,(R Z4608 u120 120),Z970,Z970⟩,⟨(R u103 Z1803 103),Z5407,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2684,(R Z6805 u64 64),Z2684,Z2684⟩⟩,⟨⟨Z334,Z3835,(R Z7642 u64 64),Z334⟩,⟨Z1165,(R Z4912 u86 86),Z1165,Z1165⟩,⟨(R u103 Z2009 103),Z5806,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R Z2880 u64 64),(R Z6988 u110 110),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4127 u86 86),Z7757,(R u68 Z581 68)⟩,⟨(R u91 Z1372 91),Z5050,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2228,Z6094,Z2228,Z2228⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7159 u74 74) u110 110),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z744,Z4290,Z744,Z744⟩,⟨(R u32 Z1555 32),(R (R Z5189 u86 86) u120 120),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u48 Z2455 48),Z6442,(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3372,(R Z7286 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3677,(R Z7478 u64 64),(R u68 Z167 68)⟩,⟨(R u68 Z1010 68),Z4648,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1853 68),Z5530,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2732 53),Z6854,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3875,(R Z7672 u64 64),(R u68 Z372 68)⟩,⟨(R u32 Z1190 32),Z4935,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2030,(R Z5829 u124 124),Z2030,Z2030⟩,⟨(R u121 Z2930 121),(R Z7032 u110 110),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4169 u86 86),(R (R Z7793 u64 64) u110 110),(R u78 Z631 78)⟩,⟨(R u91 Z1392 91),(R Z5074 u86 86),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u48 Z2261 48),(R Z6164 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3197,Z7188,Z3197,Z3197⟩⟩,⟨⟨(R u48 Z765 48),Z4373,(R u48 Z765 48),(R u48 Z765 48)⟩,⟨Z1595,(R Z5231 u120 120),Z1595,Z1595⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6581,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3418,Z7333,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3506,Z7409,(R u65 Z24 65)⟩,⟨Z882,Z4416,Z882,Z882⟩,⟨(R (R u32 Z1632 32) u64 64),Z5312,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2611,Z6719,Z2611,Z2611⟩⟩,⟨⟨(R u65 Z214 65),Z3761,(R Z7551 u64 64),(R u65 Z214 65)⟩,⟨Z1088,(R Z4698 u124 124),Z1088,Z1088⟩,⟨Z1924,Z5579,Z1924,Z1924⟩,⟨(R u53 Z2755 53),Z6911,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4056,Z7699,(R (R Z465 u14 14) u42 42)⟩,⟨(R u121 Z1270 121),Z4978,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2125 121),(R (R Z5869 u120 120) u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2953 57),(R Z7090 u74 74),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z709,Z4220,(R Z7836 u64 64),Z709⟩,⟨Z1474,(R Z5132 u86 86),Z1474,Z1474⟩,⟨(R Z2346 u110 110),Z6288,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3246,Z7230,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3570,Z7438,(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z938 u27 27),(R Z4502 u124 124),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u106 Z1752 106),Z5382,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2666,Z6761,Z2666,Z2666⟩⟩,⟨⟨Z302,Z3801,Z7621,Z302⟩,⟨Z1151,(R Z4720 u120 120),Z1151,Z1151⟩,⟨Z1963,Z5697,Z1963,Z1963⟩,⟨(R u53 Z2810 53),Z6943,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4105 u120 120),(R (R Z7729 u64 64) u110 110),(R u4 Z548 4)⟩,⟨Z1311,(R Z5032 u120 120),Z1311,Z1311⟩,⟨Z2210,Z6018,Z2210,Z2210⟩,⟨(R u121 Z3037 121),(R (R Z7127 u64 64) u74 74),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z729,Z4248,(R Z7852 u64 64),Z729⟩,⟨Z1507,(R Z5171 u86 86),Z1507,Z1507⟩,⟨Z2420,Z6354,Z2420,Z2420⟩,⟨Z3321,Z7263,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3620,Z7462,(R u4 Z154 4)⟩,⟨(R u4 Z980 4),Z4620,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1818,(R (R Z5412 u120 120) u124 124),Z1818,Z1818⟩,⟨(R (R Z2714 u120 120) u124 124),Z6821,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩⟩,⟨⟨(R u4 Z341 4),Z3854,Z7649,(R u4 Z341 4)⟩,⟨Z1172,(R (R Z4917 u86 86) u120 120),Z1172,Z1172⟩,⟨(R u103 Z2013 103),Z5810,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z2885 u64 64),Z7003,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z599,(R Z4135 u86 86),(R Z7763 u110 110),Z599⟩,⟨(R u91 Z1376 91),(R Z5054 u124 124),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2236,(R Z6106 u74 74),Z2236,Z2236⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7166 u64 64) u74 74),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z748,(R Z4297 u120 120),Z748,Z748⟩,⟨(R u32 Z1562 32),Z5194,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u48 Z2461 48),(R Z6478 u110 110),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3378,Z7290,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3716,(R Z7482 u64 64),(R u68 Z171 68)⟩,⟨(R u68 Z1016 68),Z4676,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1860 68),Z5554,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2738 117),(R Z6868 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3879,Z7676,(R u68 Z379 68)⟩,⟨(R u32 Z1197 32),Z4943,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u48 Z2050 48),(R Z5834 u120 120),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u121 Z2935 121),(R Z7036 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4174 u86 86) u120 120),(R Z7807 u64 64),(R u78 Z635 78)⟩,⟨(R u32 Z1406 32),(R Z5082 u86 86),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R (R Z2293 u112 112) u124 124),Z6182,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨(R Z3207 u110 110),Z7193,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u48 (R u32 Z778 32) 48),Z4386,(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨Z1599,Z5249,Z1599,Z1599⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6638 u110 110),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3425,(R Z7349 u110 110),Z3425,Z3425⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37245 ok37245)
