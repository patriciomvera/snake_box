import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s33350 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391803) (lf 846759199626461206) (lf 90117)) (node (lf 2885984291) (lf 131948912361479) (lf 2885984291) (lf 2885984291)) (node (lf 17114325179) (lf 963869282075836468) (lf 17114325179) (lf 17114325179)) (node (lf 131957033337000) (lf 1022435873675477028) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 1253521) (lf 3506539) (lf 7674674287159932289060) (lf 1253521)) (node (lf 6862972516324592599178) (lf 113255335444508) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8560262142083443769540) (lf 17046683732) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1974385) (lf 127558584336488) (lf 1974385) (lf 1974385))) (node (node (lf 5436219409) (lf 1080950780913909790) (lf 990900782289698876) (lf 5436219409)) (node (lf 11216124826914795094032) (lf 10604019742) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62127843434513) (lf 1144050658619408462) (lf 62127843434513) (lf 62127843434513)) (node (lf 16712130775) (lf 5903633721598635327502) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805780629) (lf 2031751) (lf 10805780629) (lf 10805780629)) (node (lf 12819161239) (lf 8043744281021662281772) (lf 12819161239) (lf 12819161239)) (node (lf 14564384921) (lf 1022407284896333838) (lf 14564384921) (lf 14564384921)) (node (lf 3178761) (lf 6789122476433113088020) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597573) (lf 3342663) (lf 1044917583902130198) (lf 1597573)) (node (lf 774711505958748292) (lf 86868263944220) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8338874188302428700867) (lf 9372080995515052818484) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1941731) (lf 1022424879364341808) (lf 1941731) (lf 1941731))) (node (node (lf 11476787339) (lf 3219847) (lf 846767995719483430) (lf 11476787339)) (node (lf 103915728511141) (lf 981902372551442460) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698504387) (lf 16912449636) (lf 14698504387) (lf 14698504387)) (node (lf 16175177905) (lf 7231790286609372577804) (lf 16175177905) (lf 16175177905))) (node (node (lf 12013707411) (lf 94564711235591) (lf 120959030509630) (lf 12013707411)) (node (lf 3959857203) (lf 8855364983772758523934) (lf 3959857203) (lf 3959857203)) (node (lf 16174948497) (lf 8855419057754612645974) (lf 16174948497) (lf 16174948497)) (node (lf 16711884985) (lf 6936696425724523053070) (lf 16711884985) (lf 16711884985))) (node (node (lf 119859250970770) (lf 963883578881130574) (lf 119859250970770) (lf 119859250970770)) (node (lf 12416622745) (lf 119858445107246) (lf 12416622745) (lf 12416622745)) (node (lf 16980353243) (lf 1022418280415428628) (lf 16980353243) (lf 16980353243)) (node (lf 3178773) (lf 7674674278363839266836) (lf 3178773) (lf 3178773)))) (node (node (node (lf 565253) (lf 3424599) (lf 828750298675085344) (lf 565253)) (node (lf 7046766631) (lf 1080962874132037660) (lf 7046766631) (lf 7046766631)) (node (lf 98530627489893313900199942) (lf 136351924781114) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8389533805) (lf 1022425979681292348) (lf 8389533805) (lf 8389533805))) (node (node (lf 774698310208405636) (lf 86870344319004) (lf 990899681972748336) (lf 774698310208405636)) (node (lf 1433647) (lf 1135039055815114780) (lf 1433647) (lf 1433647)) (node (lf 121509793800333) (lf 963882477289128012) (lf 121509793800333) (lf 121509793800333)) (node (lf 811059) (lf 6936723446222775697420) (lf 811059) (lf 811059))) (node (node (lf 83572884127876) (lf 98962757812231) (lf 936857580453101638) (lf 83572884127876)) (node (lf 33538930286613) (lf 9298122870339612098590) (lf 33538930286613) (lf 33538930286613)) (node (lf 12544308436063486623812) (lf 9372081016405773746266) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 14020088513050675347516) (lf 7674638246268285353998) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 34636831121423) (lf 131948912214021) (lf 34636831121423) (lf 34636831121423)) (node (lf 12819325107) (lf 8855364992568851546158) (lf 12819325107) (lf 12819325107)) (node (lf 1810649) (lf 1022420479572934678) (lf 1810649) (lf 1810649)) (node (lf 3211553) (lf 882786897133862932) (lf 3211553) (lf 3211553)))) (node (node (node (lf 335879) (lf 3342687) (lf 8560181050895361425440) (lf 335879)) (node (lf 15637881001) (lf 819228) (lf 15637881001) (lf 15637881001)) (node (lf 5436416069) (lf 139651667968076) (lf 5436416069) (lf 5436416069)) (node (lf 7584211047) (lf 124807723860036) (lf 7584211047) (lf 7584211047))) (node (node (lf 113811198828687) (lf 918821194328277022) (lf 990899682509619256) (lf 113811198828687)) (node (lf 131403519221903) (lf 1116988375703076894) (lf 131403519221903) (lf 131403519221903)) (node (lf 100949364644899552838074382) (lf 963883576800755790) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1728691) (lf 7969849200743446724620) (lf 1728691) (lf 1728691))) (node (node (lf 7895918115861830975622) (lf 14362001415) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002857885867424759972) (lf 9371756731943835041836) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 118211661586583) (lf 1022408384273760268) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114718399) (lf 8560181040999756775438) (lf 17114718399) (lf 17114718399))) (node (node (lf 10671546511) (lf 1135024762768031830) (lf 10671546511) (lf 10671546511)) (node (lf 103916399665325) (lf 112162266251316) (lf 103916399665325) (lf 103916399665325)) (node (lf 107598678076773038304280644) (lf 1022425977802244128) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440941) (lf 720658410059857942) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 90119) (lf 3244349) (lf 990899680227917846) (lf 90119)) (node (lf 11476983971) (lf 1144046255204073479) (lf 11476983971) (lf 11476983971)) (node (lf 12819226783) (lf 1144013269855010868) (lf 12819226783) (lf 12819226783)) (node (lf 909421) (lf 1022418281623388198) (lf 909421) (lf 909421))) (node (node (lf 1646745) (lf 3408241) (lf 990895283120865316) (lf 1646745)) (node (lf 26941055082509) (lf 113256543404060) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214723) (lf 131955757547606) (lf 5302214723) (lf 5302214723)) (node (lf 62129454063665) (lf 6936615359831718608908) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14026940559) (lf 136350046150686) (lf 936852082894962748) (lf 14026940559)) (node (lf 132503030849709) (lf 138549069316126) (lf 132503030849709) (lf 132503030849709)) (node (lf 12396716465226405969936) (lf 117654589980756) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2023639) (lf 6936651389728249266190) (lf 2023639) (lf 2023639))) (node (node (lf 14563942553) (lf 16912539772) (lf 14563942553) (lf 14563942553)) (node (lf 1107989974287270054) (lf 1080958476085919788) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1117012018962432152) (lf 1022424877082640398) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3293449) (lf 7969714097152671875092) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597575) (lf 3490125) (lf 738678306127511584) (lf 1597575)) (node (lf 1368103) (lf 11543085084) (lf 1368103) (lf 1368103)) (node (lf 55530505183301) (lf 117660227125306) (lf 55530505183301) (lf 55530505183301)) (node (lf 1958115) (lf 1044959919931719728) (lf 1958115) (lf 1958115))) (node (node (lf 1155085) (lf 3441021) (lf 828759094768107568) (lf 1155085)) (node (lf 130304812916909) (lf 136353803845660) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535388921925) (lf 16912449638) (lf 44535388921925) (lf 44535388921925)) (node (lf 132506789224625) (lf 8559955859918876213260) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14161207443) (lf 1144008871808172039) (lf 990900782826569796) (lf 14161207443)) (node (lf 3959840787) (lf 963857187447930910) (lf 3959840787) (lf 3959840787)) (node (lf 6107603027) (lf 117654590095446) (lf 6107603027) (lf 6107603027)) (node (lf 1040507) (lf 990879888481452046) (lf 1040507) (lf 1040507))) (node (node (lf 18143888187405) (lf 113258623959118) (lf 18143888187405) (lf 18143888187405)) (node (lf 136901614280873) (lf 16644423726) (lf 136901614280873) (lf 136901614280873)) (node (lf 52232909938767) (lf 1022425976996937748) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293461) (lf 7010609506107596963860) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1613957) (lf 3227993) (lf 7674692299359418548256) (lf 1613957)) (node (lf 3825606697) (lf 12482723868) (lf 3825606697) (lf 3825606697)) (node (lf 118211393167559) (lf 8855419042361449857082) (lf 118211393167559) (lf 118211393167559)) (node (lf 7315693645) (lf 138003474776124) (lf 7315693645) (lf 7315693645))) (node (node (lf 918828891648401540) (lf 229383) (lf 936845485825196080) (lf 918828891648401540)) (node (lf 26941189316623) (lf 1144052852273938460) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707800064226900869260) (lf 1135019264605716556) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056437) (lf 792710506539778060) (lf 2056437) (lf 2056437))) (node (node (lf 1237015) (lf 12483338298) (lf 8560262136579375169606) (lf 1237015)) (node (lf 93091568025198314593337364) (lf 9371927861033094037534) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 138555109113956) (lf 1761367) (lf 1761367)) (node (lf 16980484317) (lf 990893082621181966) (lf 16980484317) (lf 16980484317))) (node (node (lf 52228882882575) (lf 139646433132551) (lf 52228882882575) (lf 52228882882575)) (node (lf 33539064504365) (lf 981880382318870574) (lf 33539064504365) (lf 33539064504365)) (node (lf 1810593) (lf 1022435872735952918) (lf 1810593) (lf 1810593)) (node (lf 3326241) (lf 990910675210141716) (lf 3326241) (lf 3326241)))) (node (node (node (lf 335897) (lf 3424613) (lf 8560226086891635212320) (lf 335897)) (node (lf 3959808043) (lf 16912449564) (lf 3959808043) (lf 3959808043)) (node (lf 7047094345) (lf 13825245262) (lf 7047094345) (lf 7047094345)) (node (lf 8523735143) (lf 124809335324742) (lf 8523735143) (lf 8523735143))) (node (node (lf 7600842271574581174406) (lf 927828393717252126) (lf 120958627856440) (lf 7600842271574581174406)) (node (lf 131403384938639) (lf 7600869293167915466782) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912858267791) (lf 9371909873022863589454) (lf 114912858267791) (lf 114912858267791)) (node (lf 8389566549) (lf 882782499087351820) (lf 8389566549) (lf 8389566549))) (node (node (lf 3825410071) (lf 14630838362) (lf 3825410071) (lf 3825410071)) (node (lf 9002857885867424645268) (lf 113261241024556) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108004270019068054) (lf 1022420478901846028) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2089201) (lf 120955809284110) (lf 2089201) (lf 2089201))) (node (node (lf 855771900802154638) (lf 119855693725786) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 103916332548268) (lf 119858847760436) (lf 103916332548268) (lf 103916332548268)) (node (lf 108203214782563847118798918) (lf 138003474546720) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178801) (lf 738672808569372694) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 286731) (lf 3547567) (lf 990900779739562006) (lf 286731)) (node (lf 29140078370853) (lf 837756396002066460) (lf 29140078370853) (lf 29140078370853)) (node (lf 1144019321196232862) (lf 8855419039062914973748) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 909411) (lf 1022425978204897318) (lf 909411) (lf 909411))) (node (node (lf 1006739467) (lf 3359091) (lf 1044956070835716132) (lf 1006739467)) (node (lf 90673421238059478307651596) (lf 1144027563506122780) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6107521035) (lf 14630568026) (lf 6107521035) (lf 6107521035)) (node (lf 16175194345) (lf 7969633027961332547596) (lf 16175194345) (lf 16175194345))) (node (node (lf 11879587985) (lf 1144001175697211422) (lf 120958896291900) (lf 11879587985)) (node (lf 132503030833297) (lf 7896125284738862252062) (lf 132503030833297) (lf 132503030833297)) (node (lf 16174948559) (lf 1080983764853276756) (lf 16174948559) (lf 16174948559)) (node (lf 16712114409) (lf 7969669057857863204878) (lf 16712114409) (lf 16712114409))) (node (node (lf 14698143891) (lf 17046757502) (lf 14698143891) (lf 14698143891)) (node (lf 1107989973884518550) (lf 98967723868206) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1558312547588464714) (lf 124809334865934) (lf 1558312547588464714) (lf 1558312547588464714)) (node (lf 3260685) (lf 7231862348601457147924) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335443) (lf 3211601) (lf 7674638256163890004000) (lf 1335443)) (node (lf 11342766243) (lf 95663149137948) (lf 11342766243) (lf 11342766243)) (node (lf 97926681115941660810297348) (lf 131953878499386) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1859787) (lf 1022425979412856888) (lf 1859787) (lf 1859787))) (node (node (lf 42334217805837) (lf 3359103) (lf 7674692308155511570480) (lf 42334217805837)) (node (lf 130303739076749) (lf 136354072313884) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249124496039062568972) (lf 139654083887216) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 958563) (lf 6493974566855176880140) (lf 958563) (lf 958563))) (node (node (lf 29139004465171) (lf 963865986829303854) (lf 990906280384790596) (lf 29139004465171)) (node (lf 12148170899) (lf 136350045732894) (lf 12148170899) (lf 12148170899)) (node (lf 14698602707) (lf 1144031961552830550) (lf 14698602707) (lf 14698602707)) (node (lf 2089211) (lf 990882087504740366) (lf 2089211) (lf 2089211))) (node (node (lf 1279055281669775380) (lf 136353267359822) (lf 1279055281669775380) (lf 1279055281669775380)) (node (lf 94905178124558541550665770) (lf 7896125293534955274286) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 52232909873183) (lf 124809334915092) (lf 52232909873183) (lf 52232909873183)) (node (lf 3227927) (lf 990895282047123476) (lf 3227927) (lf 3227927)))) (node (node (node (lf 319495) (lf 3391835) (lf 8560136014899087638560) (lf 319495)) (node (lf 11879653543) (lf 1080966172666970140) (lf 11879653543) (lf 11879653543)) (node (lf 963880284776317062) (lf 113263388508236) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315497005) (lf 1022431477373730878) (lf 7315497005) (lf 7315497005))) (node (node (lf 81604190059559036492267526) (lf 16643227655) (lf 120958090985520) (lf 81604190059559036492267526)) (node (lf 91277957880799342247591950) (lf 9371720695450234617886) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1695823) (lf 9372026965513663807564) (lf 1695823) (lf 1695823)) (node (lf 2056439) (lf 7010609501709550452748) (lf 2056439) (lf 2056439))) (node (node (lf 10256777031044749778950) (lf 963872583764852794) (lf 972891875030270032) (lf 10256777031044749778950)) (node (lf 103916265447589) (lf 9298239963929923944478) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232641372183) (lf 1144052852273938534) (lf 52232641372183) (lf 52232641372183)) (node (lf 2089087) (lf 990896381156114446) (lf 2089087) (lf 2089087))) (node (node (lf 10551960982613844549646) (lf 117656670486614) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 68723570860077) (lf 136351119605806) (lf 68723570860077) (lf 68723570860077)) (node (lf 1712289) (lf 137998776385558) (lf 1712289) (lf 1712289)) (node (lf 3260709) (lf 6493974572352735019030) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1187975) (lf 3408231) (lf 1044956070567280672) (lf 1187975)) (node (lf 11611234467) (lf 963882476215304220) (lf 11611234467) (lf 11611234467)) (node (lf 14564270279) (lf 138552290541646) (lf 14564270279) (lf 14564270279)) (node (lf 8523735087) (lf 124809335406672) (lf 8523735087) (lf 8523735087))) (node (node (lf 2214731791) (lf 963857187447488519) (lf 7674701321951836094524) (lf 2214731791)) (node (lf 8781505959783715651726) (lf 9297969747952281223198) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 936862535504150670) (lf 9298140911126400680014) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7852433461) (lf 120955675066380) (lf 7852433461) (lf 7852433461))) (node (node (lf 5972893717) (lf 835591) (lf 5972893717) (lf 5972893717)) (node (lf 12819308711) (lf 11543543852) (lf 12819308711) (lf 12819308711)) (node (lf 1777753) (lf 1022431474018287628) (lf 1777753) (lf 1777753)) (node (lf 2040049) (lf 6124994653782087483412) (lf 2040049) (lf 2040049))) (node (node (lf 10625473221738958618640) (lf 136354072682586) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1564735) (lf 16644472884) (lf 1564735) (lf 1564735)) (node (lf 62129454243941) (lf 1022413883442593828) (lf 62129454243941) (lf 62129454243941)) (node (lf 3309873) (lf 6936768487716607623190) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342661) (lf 990910675344359446) (lf 77978150488493595035746308)) (node (lf 88255274414894044227608580) (lf 86867055984668) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 14161584323) (lf 136351522275380) (lf 14161584323) (lf 14161584323)) (node (lf 811051) (lf 1044959919260631078) (lf 811051) (lf 811051))) (node (node (lf 1155211) (lf 3539315) (lf 8560081975002093977638) (lf 1155211)) (node (lf 97318390292621) (lf 131948912214044) (lf 97318390292621) (lf 97318390292621)) (node (lf 13758980235) (lf 139652607492186) (lf 13758980235) (lf 13758980235)) (node (lf 132507191877809) (lf 6493920523659648335884) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1204243) (lf 11543814188) (lf 882809986878046270) (lf 1204243)) (node (lf 1080961229026328720) (lf 927828390294700062) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16174948557) (lf 1144046255204073556) (lf 16174948557) (lf 16174948557)) (node (lf 136905641238713) (lf 6051252710184853962766) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14698373267) (lf 112156897542151) (lf 14698373267) (lf 14698373267)) (node (lf 1405154423310975000) (lf 112161863598126) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 14832853195) (lf 1022405086275698708) (lf 14832853195) (lf 14832853195)) (node (lf 3244303) (lf 6936768486617095995412) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1089541) (lf 3342673) (lf 7010591498306157215776) (lf 1089541)) (node (lf 1384489) (lf 918833285130780700) (lf 1384489) (lf 1384489)) (node (lf 112163408068740) (lf 1117004870256787514) (lf 112163408068740) (lf 112163408068740)) (node (lf 1663147) (lf 124809335210040) (lf 1663147) (lf 1663147))) (node (node (lf 81000834017453136398098436) (lf 3473791) (lf 8560136023695180660784) (lf 81000834017453136398098436)) (node (lf 8707655931444491223180) (lf 138546787418140) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323589) (lf 9298086866831360507980) (lf 130306155323589) (lf 130306155323589)) (node (lf 974931) (lf 7674566187574735667212) (lf 974931) (lf 974931))) (node (node (lf 83417800140907063963435012) (lf 927840488210939956) (lf 120959433162820) (lf 83417800140907063963435012)) (node (lf 12550824099) (lf 963857188387471390) (lf 12550824099) (lf 12550824099)) (node (lf 14698569875) (lf 136354072395866) (lf 14698569875) (lf 14698569875)) (node (lf 1711436586065756268) (lf 7674593210272011567118) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1302559) (lf 117656670355540) (lf 1302559) (lf 1302559)) (node (lf 11585104751532957909034) (lf 9298077843139431333934) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825364418591) (lf 1022405086409916438) (lf 69825364418591) (lf 69825364418591)) (node (lf 3375389) (lf 7674701299961603538964) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1368199) (lf 3539291) (lf 8560145022098342395936) (lf 1368199)) (node (lf 12416524453) (lf 13825064988) (lf 12416524453) (lf 12416524453)) (node (lf 4899528773) (lf 13691043916) (lf 4899528773) (lf 4899528773)) (node (lf 16980484269) (lf 1022425980218163268) (lf 16980484269) (lf 16980484269))) (node (node (lf 113810124972175) (lf 810734803271188510) (lf 990895284463042616) (lf 113810124972175)) (node (lf 105015240155303) (lf 783713202218582046) (lf 105015240155303) (lf 105015240155303)) (node (lf 52232238784527) (lf 136353266958414) (lf 52232238784527) (lf 52232238784527)) (node (lf 2056419) (lf 990895281510252556) (lf 2056419) (lf 2056419))) (node (node (lf 10671546515) (lf 13825531982) (lf 120960775340120) (lf 10671546515)) (node (lf 134702591025317) (lf 98967589650476) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441748119) (lf 1022398488668962828) (lf 119311441748119) (lf 119311441748119)) (node (lf 14093884496544902398014) (lf 990899679691046926) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12819112095) (lf 1080981567373705302) (lf 12819112095) (lf 12819112095)) (node (lf 68723570810909) (lf 1135043457217167406) (lf 68723570810909) (lf 68723570810909)) (node (lf 1859779) (lf 1022413883174158368) (lf 1859779) (lf 1859779)) (node (lf 3227943) (lf 7305631311597431685142) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1187973) (lf 3342697) (lf 6936768495413189017636) (lf 1187973)) (node (lf 12550791339) (lf 1080976068271767580) (lf 12550791339) (lf 12550791339)) (node (lf 15638012101) (lf 835668) (lf 15638012101) (lf 15638012101)) (node (lf 17114718415) (lf 124809066037336) (lf 17114718415) (lf 17114718415))) (node (node (lf 3288473613) (lf 86870344892446) (lf 7969876248729490063420) (lf 3288473613)) (node (lf 62125695688749) (lf 113260301500446) (lf 62125695688749) (lf 62125695688749)) (node (lf 1071970524325265550) (lf 1144027563506303054) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 138555110105268) (lf 6936642382528994508814) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 10268893333) (lf 16107233392) (lf 10268893333) (lf 10268893333)) (node (lf 16577405095) (lf 139649520484396) (lf 16577405095) (lf 16577405095)) (node (lf 1549287205854838808) (lf 1044959917515800588) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3416479) (lf 990874391325884436) (lf 3416479) (lf 3416479))) (node (node (lf 10805829785) (lf 131948912345095) (lf 10805829785) (lf 10805829785)) (node (lf 69823216607263) (lf 9371864822732938641460) (lf 69823216607263) (lf 69823216607263)) (node (lf 13282128667113555558440) (lf 1022424878559035428) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3227961) (lf 828744801116946454) (lf 3227961) (lf 3227961)))))) (node (node (node (node (node (lf 155653) (lf 3473723) (lf 990896381692985366) (lf 155653)) (node (lf 11208532131) (lf 16644087910) (lf 11208532131) (lf 11208532131)) (node (lf 105015911243935) (lf 98962758074420) (lf 105015911243935) (lf 105015911243935)) (node (lf 136355079848104) (lf 124805576376356) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 1384593) (lf 3539307) (lf 990893084097576996) (lf 1384593)) (node (lf 1417261) (lf 963883575726948380) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 119861129461846) (lf 1663051) (lf 1663051)) (node (lf 62129856913489) (lf 127558583386206) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9731956877) (lf 1080950779503951879) (lf 891816086621175868) (lf 9731956877)) (node (lf 11216124826914660876304) (lf 10604036126) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 62127843418129) (lf 9372081009808703979598) (lf 62127843418129) (lf 62127843418129)) (node (lf 2040055) (lf 6124994650483552600078) (lf 2040055) (lf 2040055))) (node (node (lf 12416393365) (lf 16912449541) (lf 12416393365) (lf 12416393365)) (node (lf 16577454247) (lf 9298122878036193493036) (lf 16577454247) (lf 16577454247)) (node (lf 136903762043081) (lf 1022408384407977998) (lf 136903762043081) (lf 136903762043081)) (node (lf 3211529) (lf 6936696429023057936404) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1138823) (lf 3375437) (lf 6789140497428692369440) (lf 1138823)) (node (lf 810740302977712260) (lf 1080950779503951900) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1613893) (lf 112162668904506) (lf 1613893) (lf 1613893)) (node (lf 2056429) (lf 1022431476434206768) (lf 2056429) (lf 2056429))) (node (node (lf 13624270987) (lf 3375485) (lf 990896382766727206) (lf 13624270987)) (node (lf 97318390243469) (lf 117654455762972) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698504331) (lf 17046683748) (lf 14698504331) (lf 14698504331)) (node (lf 132507057660081) (lf 7674512144379207122956) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14161191059) (lf 94564845453319) (lf 1044956072580546622) (lf 14161191059)) (node (lf 3557187619) (lf 1117005967889383454) (lf 3557187619) (lf 3557187619)) (node (lf 8855378520966094717072) (lf 1117012568717344854) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 136904835801273) (lf 7231844330904412749838) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 119859250970762) (lf 963883579015348302) (lf 119859250970762) (lf 119859250970762)) (node (lf 16711622837) (lf 11677761582) (lf 16711622837) (lf 16711622837)) (node (lf 139103053766861) (lf 1022420479438716948) (lf 139103053766861) (lf 139103053766861)) (node (lf 3195157) (lf 7969822183543728963604) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1155205) (lf 3473751) (lf 8560118000500578123808) (lf 1155205)) (node (lf 3288670245) (lf 136351521865756) (lf 3288670245) (lf 3288670245)) (node (lf 98531217785703672605851654) (lf 8043744288718243676218) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584194637) (lf 1022431477239513148) (lf 7584194637) (lf 7584194637))) (node (node (lf 918813498284261508) (lf 98959536390151) (lf 8560172052492199690288) (lf 918813498284261508)) (node (lf 26941189349415) (lf 1144046255204073500) (lf 26941189349415) (lf 26941189349415)) (node (lf 130306960629901) (lf 8855401037858544992332) (lf 130306960629901) (lf 130306960629901)) (node (lf 679987) (lf 6936768482219049484300) (lf 679987) (lf 679987))) (node (node (lf 810731505810817156) (lf 1144013269854748677) (lf 8560226107782356140102) (lf 810731505810817156)) (node (lf 31339638464533) (lf 9371909846634584522782) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308436063486623764) (lf 16643833956) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1711436585663037500) (lf 990888684574605326) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 52229017165839) (lf 131948912214023) (lf 52229017165839) (lf 52229017165839)) (node (lf 12819325099) (lf 9298086850338686091310) (lf 12819325099) (lf 12819325099)) (node (lf 14832836769) (lf 1022424877619511318) (lf 14832836769) (lf 14832836769)) (node (lf 3244321) (lf 891794096388620308) (lf 3244321) (lf 3244321)))) (node (node (node (lf 204817) (lf 3514795) (lf 7969930276531855818784) (lf 204817)) (node (lf 1400875) (lf 835612) (lf 1400875) (lf 1400875)) (node (lf 5973286981) (lf 13825114190) (lf 5973286981) (lf 5973286981)) (node (lf 8523751535) (lf 1044959921273897028) (lf 8523751535) (lf 8523751535))) (node (node (lf 6420178585566483398790) (lf 918821194462494750) (lf 990906279579484216) (lf 6420178585566483398790)) (node (lf 96218744414351) (lf 9297942726354516951070) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912858300615) (lf 8855401038958056620110) (lf 114912858300615) (lf 114912858300615)) (node (lf 9224480056518695862450) (lf 990896381021896716) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1253401) (lf 14362402902) (lf 1253401) (lf 1253401)) (node (lf 9002857885867424759956) (lf 102266124582956) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116066455) (lf 792710506875322380) (lf 135804116066455) (lf 135804116066455)) (node (lf 1148555360443678910) (lf 990906276760911886) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 12819095703) (lf 1135024762902249558) (lf 12819095703) (lf 12819095703)) (node (lf 139100906021045) (lf 113261777895476) (lf 139100906021045) (lf 139100906021045)) (node (lf 107598678076773038304280612) (lf 1022431475360464928) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3457325) (lf 8560009908611962896406) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 155655) (lf 3309885) (lf 882787996645490710) (lf 155655)) (node (lf 8338730055520019054755) (lf 1144046255808168048) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 17114325167) (lf 963869283149594676) (lf 17114325167) (lf 17114325167)) (node (lf 893027) (lf 1022420480646676518) (lf 893027) (lf 893027))) (node (node (lf 1646761) (lf 3441009) (lf 855774095462613028) (lf 1646761)) (node (lf 33538393350157) (lf 1080977167783411740) (lf 33538393350157) (lf 33538393350157)) (node (lf 6107553867) (lf 16644751446) (lf 6107553867) (lf 6107553867)) (node (lf 13577312605488510992464) (lf 7231763265011608305676) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10805715085) (lf 1134993975837704197) (lf 990910677894496316) (lf 10805715085)) (node (lf 132503030849705) (lf 139648580960286) (lf 132503030849705) (lf 132503030849705)) (node (lf 14027448525) (lf 1080981565829988436) (lf 14027448525) (lf 14027448525)) (node (lf 16712130793) (lf 7231799294908138962958) (lf 16712130793) (lf 16712130793))) (node (node (lf 14564139161) (lf 17046683653) (lf 14564139161) (lf 14564139161)) (node (lf 1107989974287270038) (lf 1080958476085936172) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1794139) (lf 936826794463068174) (lf 1794139) (lf 1794139)) (node (lf 3326217) (lf 990879888884105236) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1204363) (lf 3440975) (lf 6936723457217891975200) (lf 1204363)) (node (lf 10846892702916925472774) (lf 918828887084204060) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 55531042054213) (lf 119859250413626) (lf 55531042054213) (lf 55531042054213)) (node (lf 2056431) (lf 1022420481854636088) (lf 2056431) (lf 2056431))) (node (node (lf 42333143932939) (lf 3473789) (lf 8560118009296671146032) (lf 42333143932939)) (node (lf 130304007577741) (lf 1135024762163740700) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388872717) (lf 17046683750) (lf 44535388872717) (lf 44535388872717)) (node (lf 16174948529) (lf 7010438364923710062604) (lf 16174948529) (lf 16174948529))) (node (node (lf 1466515) (lf 11678031918) (lf 891820484667686980) (lf 1466515)) (node (lf 1482931) (lf 981871586225848350) (lf 1482931) (lf 1482931)) (node (lf 5704933443) (lf 136353803960406) (lf 5704933443) (lf 5704933443)) (node (lf 1007707) (lf 720654012013346830) (lf 1007707) (lf 1007707))) (node (node (lf 33537319477269) (lf 113258623975502) (lf 33537319477269) (lf 33537319477269)) (node (lf 1116994424494424216) (lf 138550143057966) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 69825364451415) (lf 936830092997951508) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326229) (lf 7231970434992514236436) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1105927) (lf 3277145) (lf 7969840204539308245024) (lf 1105927)) (node (lf 7046832169) (lf 927843783054671900) (lf 7046832169) (lf 7046832169)) (node (lf 118211393151171) (lf 9298239979323086733370) (lf 118211393151171) (lf 118211393151171)) (node (lf 7315693613) (lf 1044959920737026108) (lf 7315693613) (lf 7315693613))) (node (node (lf 1171471) (lf 1105948) (lf 8560226095687728234544) (lf 1171471)) (node (lf 34637904994319) (lf 94568603549726) (lf 34637904994319) (lf 34637904994319)) (node (lf 8707854109071898132620) (lf 1080976068271980620) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007267) (lf 6936804511016068513804) (lf 2007267) (lf 2007267))) (node (node (lf 10256524826167014998022) (lf 12483354682) (lf 120959567380550) (lf 10256524826167014998022)) (node (lf 93091568025196665124454420) (lf 86868264517662) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232775721031) (lf 1144052852273938532) (lf 52232775721031) (lf 52232775721031)) (node (lf 16980484285) (lf 828740403070435342) (lf 16980484285) (lf 16980484285))) (node (node (lf 52231030431767) (lf 981902375437156438) (lf 52231030431767) (lf 52231030431767)) (node (lf 33539064504349) (lf 9298122879135705120814) (lf 33539064504349) (lf 33539064504349)) (node (lf 1777873) (lf 124809334931478) (lf 1777873) (lf 1777873)) (node (lf 3178789) (lf 120956211937300) (lf 3178789) (lf 3178789)))) (node (node (node (lf 598041) (lf 3457381) (lf 972865486751203360) (lf 598041)) (node (lf 3959775267) (lf 17046683676) (lf 3959775267) (lf 3959775267)) (node (lf 7047159881) (lf 13825261646) (lf 7047159881) (lf 7047159881)) (node (lf 7449927759) (lf 124807858077766) (lf 7449927759) (lf 7449927759))) (node (node (lf 7600842271574514024582) (lf 86870344761374) (lf 1044956072177893432) (lf 7600842271574514024582)) (node (lf 7010555477762724118670) (lf 7896017198347805163550) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 113813078204559) (lf 981897975310270542) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389566517) (lf 990900779068473356) (lf 8389566517) (lf 8389566517))) (node (node (lf 5972893719) (lf 819205) (lf 5972893719) (lf 5972893719)) (node (lf 12819308723) (lf 11543412780) (lf 12819308723) (lf 12819308723)) (node (lf 9076770979996205891734) (lf 1022421578413490188) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16980582641) (lf 1044956069359321102) (lf 16980582641) (lf 16980582641))) (node (node (lf 1318945) (lf 119855693742170) (lf 1318945) (lf 1318945)) (node (lf 138551150198964) (lf 12080414772) (lf 138551150198964) (lf 138551150198964)) (node (lf 108203214782563847118798886) (lf 124805307940896) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211569) (lf 6789149499130388987926) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548875) (lf 3178821) (lf 891795195900248086) (lf 548875)) (node (lf 55528894308389) (lf 10603446300) (lf 55528894308389) (lf 55528894308389)) (node (lf 4765294659) (lf 1117012566435643444) (lf 4765294659) (lf 4765294659)) (node (lf 909387) (lf 936839988602601510) (lf 909387) (lf 909387))) (node (node (lf 2885787659) (lf 3391859) (lf 6789194543922755797030) (lf 2885787659)) (node (lf 90673421238057828838834188) (lf 117653516222492) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13893214411) (lf 131956025983066) (lf 13893214411) (lf 13893214411)) (node (lf 132507192074417) (lf 990869992742436876) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14027071633) (lf 1144001175226662919) (lf 1044956072446328892) (lf 14027071633)) (node (lf 797232803100295312) (lf 918821192247902238) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14027448465) (lf 1144034160575987796) (lf 14027448465) (lf 14027448465)) (node (lf 16712114393) (lf 990874390923231246) (lf 16712114393) (lf 16712114393))) (node (node (lf 12550660235) (lf 927853682350473292) (lf 12550660235) (lf 12550660235)) (node (lf 1515577) (lf 7600869301964008489006) (lf 1515577) (lf 1515577)) (node (lf 1558312547387064394) (lf 124804099981326) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3293453) (lf 7674584206371291693076) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597587) (lf 3244369) (lf 990888685782564896) (lf 1597587)) (node (lf 11745435815) (lf 1080959575597105180) (lf 11745435815) (lf 11745435815)) (node (lf 97926681115943860034904068) (lf 16644522042) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1859755) (lf 936849884207251512) (lf 1859755) (lf 1859755))) (node (node (lf 80999653353768227677749252) (lf 3383707) (lf 7969840213335401267248) (lf 80999653353768227677749252)) (node (lf 130304812884109) (lf 1135026961187029020) (lf 130304812884109) (lf 130304812884109)) (node (lf 12249124497688531337228) (lf 16913465468) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 958547) (lf 6789122472035066576908) (lf 958547) (lf 958547))) (node (node (lf 29139004497941) (lf 12080685108) (lf 936856480941473860) (lf 29139004497941)) (node (lf 1532083) (lf 1134993975838146590) (lf 1532083) (lf 1532083)) (node (lf 14430134467) (lf 9298239994716249522262) (lf 14430134467) (lf 14430134467)) (node (lf 2056411) (lf 738668410522861582) (lf 2056411) (lf 2056411))) (node (node (lf 1279055281669775372) (lf 1135020364721520718) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 11585104751533025091634) (lf 8043699246124900122670) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 69825364451359) (lf 138003474448404) (lf 69825364451359) (lf 69825364451359)) (node (lf 3277079) (lf 846758100114833428) (lf 3277079) (lf 3277079)))) (node (node (node (lf 581639) (lf 3440987) (lf 7231979448788838760480) (lf 581639)) (node (lf 12416524455) (lf 136351924568092) (lf 12416524455) (lf 12416524455)) (node (lf 963883583378350214) (lf 13690896460) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 16175177933) (lf 1022435875420307518) (lf 16175177933) (lf 16175177933))) (node (node (lf 81605370651179753903570950) (lf 139646903238684) (lf 1044956071641022512) (lf 81605370651179753903570950)) (node (lf 91277957943850287122169870) (lf 95668115193886) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 52232238784583) (lf 9372081008709192351820) (lf 52232238784583) (lf 52232238784583)) (node (lf 2023651) (lf 7231970430594467725324) (lf 2023651) (lf 2023651))) (node (node (lf 118207768879251) (lf 13691297868) (lf 8560262142076933308496) (lf 118207768879251)) (node (lf 103916265447573) (lf 9372026940224896368670) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038939215151174) (lf 1135043461646352496) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69826975096895) (lf 855762000834707470) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 10551960982613777367054) (lf 117654589980679) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 68723570860061) (lf 1080959575597563950) (lf 68723570860061) (lf 68723570860061)) (node (lf 120960776274080) (lf 1044959918186889238) (lf 120960776274080) (lf 120960776274080)) (node (lf 3309861) (lf 6789122477532624715798) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1253511) (lf 3424615) (lf 1044923081460269088) (lf 1253511)) (node (lf 12550774955) (lf 981896874993221660) (lf 12550774955) (lf 12550774955)) (node (lf 15638012103) (lf 139651802185806) (lf 15638012103) (lf 15638012103)) (node (lf 7449731119) (lf 124808529166416) (lf 7449731119) (lf 7449731119))) (node (node (lf 3288473615) (lf 963857190736281630) (lf 7969849227131725791292) (lf 3288473615)) (node (lf 8781505959783715618958) (lf 9371756724247253647390) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8781587041621250719886) (lf 9371927887421373104206) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16980582645) (lf 1044956069225103372) (lf 16980582645) (lf 16980582645))) (node (node (lf 3825475609) (lf 16107044869) (lf 3825475609) (lf 3825475609)) (node (lf 12819308695) (lf 131952938975276) (lf 12819308695) (lf 12819308695)) (node (lf 48934106603545) (lf 1022435872064864268) (lf 48934106603545) (lf 48934106603545)) (node (lf 139654890193136) (lf 6789077440436839301140) (lf 139654890193136) (lf 139654890193136))) (node (node (lf 10625473221738958618640) (lf 1135026961791287386) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 34638576082975) (lf 138550545711156) (lf 34638576082975) (lf 34638576082975)) (node (lf 57731273498665) (lf 1022418281489170468) (lf 57731273498665) (lf 57731273498665)) (node (lf 3375413) (lf 990888685111476246) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1138821) (lf 3162439) (lf 972859989193064470) (lf 1138821)) (node (lf 99517413499043) (lf 963857187447488540) (lf 99517413499043) (lf 99517413499043)) (node (lf 13624729795) (lf 1117024661063729204) (lf 13624729795) (lf 13624729795)) (node (lf 614443) (lf 1022418282294476848) (lf 614443) (lf 614443))) (node (node (lf 11476770955) (lf 3252619) (lf 990893084231794726) (lf 11476770955)) (node (lf 103915460059301) (lf 16643686428) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893198019) (lf 835684) (lf 13893198019) (lf 13893198019)) (node (lf 132507057856721) (lf 6789068428839538032652) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1543675923) (lf 918828887084204039) (lf 990906279982137406) (lf 1543675923)) (node (lf 1080961229026295952) (lf 7896134291938117009438) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14027432081) (lf 138555109113940) (lf 14027432081) (lf 14027432081)) (node (lf 136905641107641) (lf 6125039686479826386958) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14698373259) (lf 1080976068271767559) (lf 14698373259) (lf 14698373259)) (node (lf 171527639466008) (lf 113261375242286) (lf 171527639466008) (lf 171527639466008)) (node (lf 14698569931) (lf 1022407285298987028) (lf 14698569931) (lf 14698569931)) (node (lf 3260687) (lf 990888684977258516) (lf 3260687) (lf 3260687)))) (node (node (node (lf 106501) (lf 3375445) (lf 7674674284960909033504) (lf 106501)) (node (lf 2751782949) (lf 98961684070428) (lf 2751782949) (lf 2751782949)) (node (lf 112163609419908) (lf 7896134307331279798330) (lf 112163609419908) (lf 112163609419908)) (node (lf 9224444023323630321834) (lf 124806918553656) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 95117487743115) (lf 3506559) (lf 990896383437815856) (lf 95117487743115)) (node (lf 8707709976289488486540) (lf 16643833884) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724033677) (lf 981896874993287244) (lf 114912724033677) (lf 114912724033677)) (node (lf 974899) (lf 990879888347234316) (lf 974899) (lf 974899))) (node (node (lf 83418980732527781374738436) (lf 98964972666932) (lf 1044956072983199812) (lf 83418980732527781374738436)) (node (lf 12550824083) (lf 963857188521689118) (lf 12550824083) (lf 12550824083)) (node (lf 981902380672499858) (lf 136354072412250) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 14020088513050675347516) (lf 7969741115451901263886) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 18144022421519) (lf 117656804573268) (lf 18144022421519) (lf 18144022421519)) (node (lf 12819341499) (lf 927837186387722286) (lf 12819341499) (lf 12819341499)) (node (lf 69825364353055) (lf 1022407285433204758) (lf 69825364353055) (lf 69825364353055)) (node (lf 3490077) (lf 990896381558767636) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1630343) (lf 3162463) (lf 7305793446681575456800) (lf 1630343)) (node (lf 15637749925) (lf 688156) (lf 15637749925) (lf 15637749925)) (node (lf 5436416071) (lf 131955086458956) (lf 5436416071) (lf 5436416071)) (node (lf 15906480301) (lf 1022431477776384068) (lf 15906480301) (lf 15906480301))) (node (node (lf 113811198713999) (lf 10604290078) (lf 846777891324133432) (lf 113811198713999)) (node (lf 97318524477583) (lf 783713203292323870) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232104534087) (lf 1144027563506171982) (lf 52232104534087) (lf 52232104534087)) (node (lf 2056403) (lf 846753702068322316) (lf 2056403) (lf 2056403))) (node (node (lf 118208171532435) (lf 1089620) (lf 1044956074325377112) (lf 118208171532435)) (node (lf 134702591025301) (lf 7896017206044386557996) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804250415303) (lf 1022399588180606988) (lf 135804250415303) (lf 135804250415303)) (node (lf 14093884496544365527102) (lf 882783598598979598) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88521357582479) (lf 136353803845637) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723570745373) (lf 1144050656471924782) (lf 68723570745373) (lf 68723570745373)) (node (lf 1859747) (lf 1022418281220735008) (lf 1859747) (lf 1859747)) (node (lf 3260711) (lf 7674566193072293806102) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1253509) (lf 3359083) (lf 990888686051000356) (lf 1253509)) (node (lf 11745452171) (lf 136353132675100) (lf 11745452171) (lf 11745452171)) (node (lf 14564335817) (lf 16107044948) (lf 14564335817) (lf 14564335817)) (node (lf 17114718383) (lf 1044959922616074328) (lf 17114718383) (lf 17114718383))) (node (node (lf 5435957261) (lf 86870344908830) (lf 990899682778054716) (lf 5435957261)) (node (lf 11215841098488869093392) (lf 10603888670) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1712209) (lf 1080977167783608398) (lf 1712209) (lf 1712209)) (node (lf 8523800679) (lf 7010429358823966933006) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805780631) (lf 2031621) (lf 10805780631) (lf 10805780631)) (node (lf 16577405079) (lf 8855355984270085161004) (lf 16577405079) (lf 16577405079)) (node (lf 1549287205720621080) (lf 1022398488803180558) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 3449251) (lf 675621314274443284) (lf 3449251) (lf 3449251))) (node (node (lf 10805829777) (lf 16643817479) (lf 10805829777) (lf 10805829777)) (node (lf 1432179320012783646) (lf 7896134304032744914996) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 13282160193960348811304) (lf 1022425978070679588) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3277113) (lf 7305757412386998288406) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 286725) (lf 3506491) (lf 855766398881218582) (lf 286725)) (node (lf 11476967587) (lf 139646903238758) (lf 11476967587) (lf 11476967587)) (node (lf 140200551866543) (lf 1080962874132299828) (lf 140200551866543) (lf 140200551866543)) (node (lf 1117024664621220008) (lf 1044959919126413348) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 1646737) (lf 3285391) (lf 8560118002699601379364) (lf 1646737)) (node (lf 24741897609229) (lf 981897974504865820) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302231115) (lf 14362116182) (lf 5302231115) (lf 5302231115)) (node (lf 62129856716849) (lf 5460875833932270125068) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10805715087) (lf 1080950781048127518) (lf 7969930291925018607676) (lf 10805715087)) (node (lf 97318524526761) (lf 131951999451166) (lf 97318524526761) (lf 97318524526761)) (node (lf 12396576851988690042896) (lf 981902372551442516) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 17114783959) (lf 6493929531958414721038) (lf 17114783959) (lf 17114783959))) (node (node (lf 14563877013) (lf 16912523388) (lf 14563877013) (lf 14563877013)) (node (lf 16577454231) (lf 9371909854331165917228) (lf 16577454231) (lf 16577454231)) (node (lf 16711885001) (lf 1022413881966198798) (lf 16711885001) (lf 16711885001)) (node (lf 3227913) (lf 7010483405318030360596) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1204359) (lf 3440973) (lf 6936714450018637217824) (lf 1204359)) (node (lf 810742502000967812) (lf 1134993975837704220) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 55530505150531) (lf 113262180548666) (lf 55530505150531) (lf 55530505150531)) (node (lf 1941707) (lf 1022435874480783408) (lf 1941707) (lf 1941707))) (node (node (lf 1400971) (lf 3391869) (lf 6936804530807277813808) (lf 1400971)) (node (lf 130304007577765) (lf 117654589980700) (lf 130304007577765) (lf 130304007577765)) (node (lf 8043708269824413548682) (lf 16107044966) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175145169) (lf 990873291277369356) (lf 16175145169) (lf 16175145169))) (node (node (lf 1237139) (lf 1080958476085460999) (lf 1044939574134685758) (lf 1237139)) (node (lf 3557187603) (lf 9298086841542593069086) (lf 3557187603) (lf 3557187603)) (node (lf 1728595) (lf 9298140915524447191126) (lf 1728595) (lf 1728595)) (node (lf 9187586568371679461560) (lf 7674566188674247294990) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 119859250872458) (lf 981897977390645326) (lf 119859250872458) (lf 119859250872458)) (node (lf 16711622825) (lf 11677777966) (lf 16711622825) (lf 16711622825)) (node (lf 16980353229) (lf 1022421578950361108) (lf 16980353229) (lf 16980353229)) (node (lf 3227925) (lf 990893083023835156) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1220741) (lf 3178841) (lf 7010609512704666730528) (lf 1220741)) (node (lf 3825541157) (lf 1135006070465789980) (lf 3825541157) (lf 3825541157)) (node (lf 98531217821732469624815622) (lf 8855401027962940342330) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584194605) (lf 1022435875286089788) (lf 7584194605) (lf 7584194605))) (node (node (lf 7527046280383705464964) (lf 229381) (lf 8560181059691454447664) (lf 7527046280383705464964)) (node (lf 26941189349391) (lf 138555109113884) (lf 26941189349391) (lf 26941189349391)) (node (lf 8707854109071898132676) (lf 1080976068271964236) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 111830139851395718072385586) (lf 7674638245168773726220) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 98966046916740) (lf 1144013270325116980) (lf 990910678565584966) (lf 98966046916740)) (node (lf 33538661720085) (lf 8855419026968287068190) (lf 33538661720085) (lf 33538661720085)) (node (lf 12544308434414017740820) (lf 139646433280100) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16980549853) (lf 792711606051405838) (lf 16980549853) (lf 16980549853))) (node (node (lf 52231030448159) (lf 16644087892) (lf 52231030448159) (lf 52231030448159)) (node (lf 9224227824150620029098) (lf 9371873826633658515502) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1810641) (lf 1022425977131155478) (lf 1810641) (lf 1810641)) (node (lf 3277089) (lf 990906277163565076) (lf 3277089) (lf 3277089)))) (node (node (node (lf 335889) (lf 3375461) (lf 990906277968871456) (lf 335889)) (node (lf 3154485291) (lf 16107044892) (lf 3154485291) (lf 3154485291)) (node (lf 7047028805) (lf 117661569302606) (lf 7047028805) (lf 7047028805)) (node (lf 7584211023) (lf 1022431477910601798) (lf 7584211023) (lf 7584211023))) (node (node (lf 7600770206283894702214) (lf 927828393583034398) (lf 936849883871707192) (lf 7600770206283894702214)) (node (lf 105015105872015) (lf 98966650126366) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912858300559) (lf 1117010369157185614) (lf 114912858300559) (lf 114912858300559)) (node (lf 2007157) (lf 7305793435686459179020) (lf 2007157) (lf 2007157))) (node (node (lf 1677910037) (lf 14630821978) (lf 1677910037) (lf 1677910037)) (node (lf 9002839869819446395028) (lf 9371783753541599313964) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108004270019068102) (lf 1022413881831981068) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2089213) (lf 990910674807488526) (lf 2089213) (lf 2089213))) (node (node (lf 12819095695) (lf 1144031962022789206) (lf 12819095695) (lf 12819095695)) (node (lf 139100906021037) (lf 12080283700) (lf 139100906021037) (lf 139100906021037)) (node (lf 107598678076771388835266596) (lf 1022435873407041568) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522861) (lf 6125057705276382412822) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 286727) (lf 3309887) (lf 8560172038198548529174) (lf 286727)) (node (lf 1351717) (lf 1144052852743716988) (lf 1351717) (lf 1351717)) (node (lf 17114325151) (lf 8855401024664405458996) (lf 17114325151) (lf 17114325151)) (node (lf 893003) (lf 1022421580158320678) (lf 893003) (lf 893003))) (node (node (lf 7379454317793767374980) (lf 3457393) (lf 8560145024297365651492) (lf 7379454317793767374980)) (node (lf 33538124849165) (lf 136353266909212) (lf 33538124849165) (lf 33538124849165)) (node (lf 5302214667) (lf 138552827412566) (lf 5302214667) (lf 5302214667)) (node (lf 13577312605488510992432) (lf 7305550241306580729868) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11879456909) (lf 1134993976442454046) (lf 972880879913992252) (lf 11879456909)) (node (lf 132503030849681) (lf 7600977379558972555294) (lf 132503030849681) (lf 132503030849681)) (node (lf 132505178595533) (lf 136353803845716) (lf 132505178595533) (lf 132505178595533)) (node (lf 16712130777) (lf 7305586271203111387150) (lf 16712130777) (lf 16712130777))) (node (node (lf 7969822190145161576596) (lf 17046741118) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1107986675349635222) (lf 9298239971626505338924) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 12765696389844703002698) (lf 1022431474152505358) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3195149) (lf 720657310548230164) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335435) (lf 3457359) (lf 6789194540624220913696) (lf 1335435)) (node (lf 10847144904496058220550) (lf 1144008871808172060) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 55531042086981) (lf 12483067962) (lf 55531042086981) (lf 55531042086981)) (node (lf 1958091) (lf 1022421581366280248) (lf 1958091) (lf 1958091))) (node (node (lf 24740957921293) (lf 3506557) (lf 7231970450385677025328) (lf 24740957921293)) (node (lf 103915460010125) (lf 1144031961552699420) (lf 103915460010125) (lf 103915460010125)) (node (lf 12249124497688531386436) (lf 16644964464) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8892402629997261095088) (lf 990874390789013516) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1728659) (lf 11678048302) (lf 8560181070686570725444) (lf 1728659)) (node (lf 12550840499) (lf 86868264386590) (lf 12550840499) (lf 12550840499)) (node (lf 5704933395) (lf 1144031961552814166) (lf 5704933395) (lf 5704933395)) (node (lf 1007675) (lf 8560009904213916385294) (lf 1007675) (lf 1007675))) (node (node (lf 33537319477261) (lf 1080977169192976462) (lf 33537319477261) (lf 33537319477261)) (node (lf 1531963) (lf 139649654702126) (lf 1531963) (lf 1531963)) (node (lf 52232909938719) (lf 1022431474555158548) (lf 52232909938719) (lf 52232909938719)) (node (lf 3162391) (lf 7674692292762348781588) (lf 3162391) (lf 3162391)))) (node (node (node (lf 122887) (lf 3342681) (lf 990895282852429856) (lf 122887)) (node (lf 7046897705) (lf 963872580610506780) (lf 7046897705) (lf 7046897705)) (node (lf 7896134315035445444742) (lf 9372026955618059157562) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8389501005) (lf 1022424880303865918) (lf 8389501005) (lf 8389501005))) (node (node (lf 43432789811215) (lf 113258623778844) (lf 990910677089189936) (lf 43432789811215)) (node (lf 34637770743847) (lf 7895981169550786134046) (lf 34637770743847) (lf 34637770743847)) (node (lf 8707854107422429315212) (lf 136353132888140) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007251) (lf 990893082486964236) (lf 2007251) (lf 2007251))) (node (node (lf 84023517438318590189256710) (lf 918836587491065914) (lf 1044956073117417542) (lf 84023517438318590189256710)) (node (lf 101716973740197) (lf 1080950779504525342) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232775720983) (lf 138555109113958) (lf 52232775720983) (lf 52232775720983)) (node (lf 16980353213) (lf 990895281644470286) (lf 16980353213) (lf 16980353213))) (node (node (lf 52231030431759) (lf 981902375571374166) (lf 52231030431759) (lf 52231030431759)) (node (lf 68723570860085) (lf 8855419035764380090414) (lf 68723570860085) (lf 68723570860085)) (node (lf 14564335777) (lf 138003474464790) (lf 14564335777) (lf 14564335777)) (node (lf 3195173) (lf 1044956069761974292) (lf 3195173) (lf 3195173)))) (node (node (node (lf 598057) (lf 3506533) (lf 8560262115688654241824) (lf 598057)) (node (lf 3959775243) (lf 927853678659469340) (lf 3959775243) (lf 3959775243)) (node (lf 13490512069) (lf 131955220676686) (lf 13490512069) (lf 13490512069)) (node (lf 7449927727) (lf 1044959921408114758) (lf 7449927727) (lf 7449927727))) (node (node (lf 1187857) (lf 86870478979102) (lf 1044936275599802424) (lf 1187857)) (node (lf 8781505959783715651750) (lf 810734801190813726) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131405532684431) (lf 8855419053356566134862) (lf 131405532684431) (lf 131405532684431)) (node (lf 7852564565) (lf 990906276626694156) (lf 7852564565) (lf 7852564565))) (node (node (lf 2214797333) (lf 1089636) (lf 2214797333) (lf 2214797333)) (node (lf 12416606375) (lf 117659287601196) (lf 12416606375) (lf 12416606375)) (node (lf 1108004270018969750) (lf 1022424876948422668) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2072825) (lf 1044913185855619086) (lf 2072825) (lf 2072825))) (node (node (lf 18144022470681) (lf 1080983766262743130) (lf 18144022470681) (lf 18144022470681)) (node (lf 138551150198956) (lf 12080431156) (lf 138551150198956) (lf 138551150198956)) (node (lf 108203214782563297027211302) (lf 1044959918857977888) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3244337) (lf 990883187553255446) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 286739) (lf 3195205) (lf 990906277297782806) (lf 286739)) (node (lf 55528894341157) (lf 918821190502694940) (lf 55528894341157) (lf 55528894341157)) (node (lf 13356277955) (lf 136351522258996) (lf 13356277955) (lf 13356277955)) (node (lf 909355) (lf 1022431475763118118) (lf 909355) (lf 909355))) (node (node (lf 5033271307) (lf 3424627) (lf 6936768496512700645414) (lf 5033271307)) (node (lf 97318390292645) (lf 6711574556) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980291) (lf 16644784218) (lf 13758980291) (lf 13758980291)) (node (lf 16175194321) (lf 639588119208902668) (lf 16175194321) (lf 16175194321))) (node (node (lf 14027202705) (lf 1144001175831429150) (lf 1044938474623057980) (lf 14027202705)) (node (lf 1080961229026328744) (lf 8855355976573503766558) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 132505178595473) (lf 136355548889172) (lf 132505178595473) (lf 132505178595473)) (node (lf 16712114361) (lf 675618015739559950) (lf 16712114361) (lf 16712114361))) (node (node (lf 14698143883) (lf 963882479369502796) (lf 14698143883) (lf 14698143883)) (node (lf 1405154423310975000) (lf 8043591159733843034158) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 12765696389844703002698) (lf 1044959917650018318) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3326221) (lf 990882087907393556) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597603) (lf 3260753) (lf 792721501656055840) (lf 1597603)) (node (lf 11745419427) (lf 136351119163420) (lf 11745419427) (lf 11745419427)) (node (lf 918844288368394372) (lf 138550948364346) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 2056395) (lf 1022431476971077688) (lf 2056395) (lf 2056395))) (node (node (lf 81000833945388945089052676) (lf 3408255) (lf 990895283926171696) (lf 81000833945388945089052676)) (node (lf 6936768500368374268044) (lf 1144034160575987740) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724082829) (lf 17047683198) (lf 114912724082829) (lf 114912724082829)) (node (lf 958515) (lf 6936696424625011425292) (lf 958515) (lf 958515))) (node (node (lf 46731190542357) (lf 12080021511) (lf 8560226106682844512324) (lf 46731190542357)) (node (lf 1466531) (lf 1144001175227105310) (lf 1466531) (lf 1466531)) (node (lf 14430134419) (lf 1144050659156279382) (lf 14430134419) (lf 14430134419)) (node (lf 2056379) (lf 6936723447322287325198) (lf 2056379) (lf 2056379))) (node (node (lf 1279055281468375052) (lf 1144027563976278094) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 11585104751533025091626) (lf 918829988206706734) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 69825364418639) (lf 124804502634516) (lf 69825364418639) (lf 69825364418639)) (node (lf 3293463) (lf 8560136008302017871892) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1171591) (lf 3473755) (lf 990896382364074016) (lf 1171591)) (node (lf 15637749927) (lf 1144016568389681180) (lf 15637749927) (lf 15637749927)) (node (lf 963883583311200390) (lf 117661435084876) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175177901) (lf 124809335259198) (lf 16175177901) (lf 16175177901))) (node (node (lf 81605370723237347941498886) (lf 139646432673799) (lf 1044931877553291312) (lf 81605370723237347941498886)) (node (lf 105015240155307) (lf 7527055295275178770462) (lf 105015240155307) (lf 105015240155307)) (node (lf 44535523106831) (lf 963883575726997582) (lf 44535523106831) (lf 44535523106831)) (node (lf 2023635) (lf 7674692288364302270476) (lf 2023635) (lf 2023635))) (node (node (lf 10671562903) (lf 13691314252) (lf 120960238469200) (lf 10671562903)) (node (lf 134702859493557) (lf 9372080983420424912926) (lf 134702859493557) (lf 134702859493557)) (node (lf 103367511432038389123694614) (lf 9372081028500401651824) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 14093884496544902529118) (lf 7305793436785970806798) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10805829783) (lf 117656804704342) (lf 10805829783) (lf 10805829783)) (node (lf 33538661785629) (lf 136351119622190) (lf 33538661785629) (lf 33538661785629)) (node (lf 827491) (lf 1022407286104293408) (lf 827491) (lf 827491)) (node (lf 3162407) (lf 6936696430122569564182) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1384583) (lf 3457383) (lf 8560036937906308562980) (lf 1384583)) (node (lf 11611234443) (lf 112156897542172) (lf 11611234443) (lf 11611234443)) (node (lf 14027399365) (lf 14362001492) (lf 14027399365) (lf 14027399365)) (node (lf 16175194319) (lf 1044959922079203408) (lf 16175194319) (lf 16175194319))) (node (node (lf 5435957263) (lf 981871589245796382) (lf 990896384243122236) (lf 5435957263)) (node (lf 8781505959233624260750) (lf 102265185058846) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071971074416656526) (lf 113256543584334) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16712114357) (lf 5534689832924518449166) (lf 16712114357) (lf 16712114357))) (node (node (lf 5972959257) (lf 16107217008) (lf 5972959257) (lf 5972959257)) (node (lf 16577454265) (lf 16644407340) (lf 16577454265) (lf 16577454265)) (node (lf 12691760790363645214744) (lf 124809334849548) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3162371) (lf 7010438369321756573716) (lf 3162371) (lf 3162371))) (node (node (lf 1297054836638023696) (lf 1144034161046044762) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 69823216705583) (lf 139650057355316) (lf 69823216705583) (lf 69823216705583)) (node (lf 62129454243881) (lf 1022420480512458788) (lf 62129454243881) (lf 62129454243881)) (node (lf 3424565) (lf 792716004097916950) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204357) (lf 3227975) (lf 120956346155030) (lf 1204357)) (node (lf 99517413531813) (lf 981871586225405980) (lf 99517413531813) (lf 99517413531813)) (node (lf 14161600707) (lf 9298239976024551850036) (lf 14161600707) (lf 14161600707)) (node (lf 109412288176133264657432618) (lf 1022420481317765168) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 13624254603) (lf 3449251) (lf 8560118003799113007142) (lf 13624254603)) (node (lf 95119232770189) (lf 138546787287068) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698537163) (lf 16107044964) (lf 14698537163) (lf 14698537163)) (node (lf 132507057856689) (lf 6936642381429482881036) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10134659219) (lf 927836090164428844) (lf 936853182406590526) (lf 10134659219)) (node (lf 1080961228892078224) (lf 8043708244528061857822) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 132505178579089) (lf 139654620758100) (lf 132505178579089) (lf 132505178579089)) (node (lf 16712016089) (lf 6493974567954688507918) (lf 16712016089) (lf 16712016089))) (node (node (lf 102265185779850) (lf 1144026464464650316) (lf 102265185779850) (lf 102265185779850)) (node (lf 1405154423310975000) (lf 11677630510) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1126020867820241098) (lf 1022408384810631188) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3293455) (lf 792714904586289172) (lf 3293455) (lf 3293455)))) (node (node (node (lf 172037) (lf 3424597) (lf 7969822190140798730272) (lf 172037)) (node (lf 3288670247) (lf 98962757812252) (lf 3288670247) (lf 3288670247)) (node (lf 1630279) (lf 1117005969768431674) (lf 1630279) (lf 1630279)) (node (lf 1941613) (lf 1044959920468590648) (lf 1941613) (lf 1941613))) (node (node (lf 112711552835723) (lf 86870344318983) (lf 855780692532379696) (lf 112711552835723)) (node (lf 8707709974640019669132) (lf 138546787434524) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121510062301325) (lf 136353132740684) (lf 121510062301325) (lf 121510062301325)) (node (lf 1007667) (lf 720652912501719052) (lf 1007667) (lf 1007667))) (node (node (lf 83418980840614172431630340) (lf 963869285229969460) (lf 7969930297422576746566) (lf 83418980840614172431630340)) (node (lf 1482805) (lf 8855401012569777553438) (lf 1482805) (lf 1482805)) (node (lf 64327403610181) (lf 1144034160576086106) (lf 64327403610181) (lf 64327403610181)) (node (lf 1711436586065756220) (lf 990883187016384526) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 34636831121431) (lf 119855693643860) (lf 34636831121431) (lf 34636831121431)) (node (lf 12685107379) (lf 7896134300734210031662) (lf 12685107379) (lf 12685107379)) (node (lf 12913148743045081579550) (lf 1022408384944848918) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3490079) (lf 8560145015501272629268) (lf 3490079) (lf 3490079)))) (node (node (node (lf 139271) (lf 3244383) (lf 990899680899006496) (lf 139271)) (node (lf 12416589993) (lf 14362001436) (lf 12416589993) (lf 12416589993)) (node (lf 5973286983) (lf 16644669516) (lf 5973286983) (lf 5973286983)) (node (lf 1135039063399170220) (lf 1022435875822960708) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 113810124955787) (lf 10603446279) (lf 990896383974686776) (lf 113810124955787)) (node (lf 105015240155279) (lf 783713203426541598) (lf 105015240155279) (lf 105015240155279)) (node (lf 52232104501263) (lf 8043744299713359953998) (lf 52232104501263) (lf 52232104501263)) (node (lf 1859795) (lf 8560136003903971360780) (lf 1859795) (lf 1859795))) (node (node (lf 14429642899) (lf 1106004) (lf 127558113624158) (lf 14429642899)) (node (lf 103915996881045) (lf 8855247897879028072492) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441649815) (lf 1022405085738827788) (lf 119311441649815) (lf 119311441649815)) (node (lf 115457101795695841518534718) (lf 7969885230639977381902) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 105014166282391) (lf 136353804230742) (lf 105014166282391) (lf 105014166282391)) (node (lf 11658617006051033448476) (lf 102266661453876) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 59930430971941) (lf 1022420480244023328) (lf 59930430971941) (lf 59930430971941)) (node (lf 3309863) (lf 7969714098252183502870) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1384581) (lf 3391851) (lf 8560081973902582349860) (lf 1384581)) (node (lf 12550758563) (lf 1135019264605519900) (lf 12550758563) (lf 12550758563)) (node (lf 15638077641) (lf 2031700) (lf 15638077641) (lf 15638077641)) (node (lf 16040714415) (lf 14764761182) (lf 16040714415) (lf 16040714415))) (node (node (lf 3288604689) (lf 86868263944199) (lf 882808887366418492) (lf 3288604689)) (node (lf 91882494582086001678942224) (lf 117658348077086) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 62127843434573) (lf 1144027563506319438) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523800663) (lf 990873291411587086) (lf 8523800663) (lf 8523800663))) (node (node (lf 12416393367) (lf 2031749) (lf 12416393367) (lf 12416393367)) (node (lf 12819259543) (lf 9371873825534146887724) (lf 12819259543) (lf 12819259543)) (node (lf 14564384969) (lf 1022399588314824718) (lf 14564384969) (lf 14564384969)) (node (lf 3514795) (lf 6051252713483388846100) (lf 3514795) (lf 3514795))) (node (node (lf 88521290481808) (lf 139646903238756) (lf 88521290481808) (lf 88521290481808)) (node (lf 12819325103) (lf 8043708256622689763380) (lf 12819325103) (lf 12819325103)) (node (lf 136355549880520) (lf 936838889090973732) (lf 136355549880520) (lf 136355549880520)) (node (lf 3309881) (lf 7969840199041750106134) (lf 3309881) (lf 3309881)))))) (node (node (node (node (node (lf 548869) (lf 3522875) (lf 8560145016600784257046) (lf 548869)) (node (lf 12013838499) (lf 1144046255673950320) (lf 12013838499) (lf 12013838499)) (node (lf 140200551866527) (lf 136351522127924) (lf 140200551866527) (lf 140200551866527)) (node (lf 1117024664621220008) (lf 1022413883576811558) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 1384601) (lf 3375473) (lf 7674692301558441803812) (lf 1384601)) (node (lf 33538393350181) (lf 113256409186332) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107537483) (lf 14362132566) (lf 6107537483) (lf 6107537483)) (node (lf 62129722695761) (lf 5903597691702104670220) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11879456911) (lf 136350046134302) (lf 990906279847919676) (lf 11879456911)) (node (lf 97318524526737) (lf 16644292638) (lf 97318524526737) (lf 97318524526737)) (node (lf 12396716465226540187664) (lf 117654455763028) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2089207) (lf 6789077437138304417806) (lf 2089207) (lf 2089207))) (node (node (lf 12416458905) (lf 16912449543) (lf 12416458905) (lf 12416458905)) (node (lf 855785096216887446) (lf 9371927868729675431980) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 16711884953) (lf 1022420479036063758) (lf 16711884953) (lf 16711884953)) (node (lf 3260681) (lf 7674566191972782178324) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335431) (lf 3457357) (lf 7010501426313609642016) (lf 1335431)) (node (lf 810742502202318980) (lf 1144001175226662940) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 46734412161093) (lf 12482936890) (lf 46734412161093) (lf 46734412161093)) (node (lf 1941675) (lf 124809335144496) (lf 1941675) (lf 1941675))) (node (node (lf 1663115) (lf 3416479) (lf 990893084902883376) (lf 1663115)) (node (lf 103915728511117) (lf 1080981565829988380) (lf 103915728511117) (lf 103915728511117)) (node (lf 1679437) (lf 2031718) (lf 1679437) (lf 1679437)) (node (lf 16175145137) (lf 666609716973174796) (lf 16175145137) (lf 16175145137))) (node (node (lf 12013723795) (lf 1144008872278605868) (lf 7674737355146901635140) (lf 12013723795)) (node (lf 3959840803) (lf 9371873817837565493278) (lf 3959840803) (lf 3959840803)) (node (lf 5839167571) (lf 9371927891819419615318) (lf 5839167571) (lf 5839167571)) (node (lf 1024123) (lf 7969714093854136991758) (lf 1024123) (lf 1024123))) (node (node (lf 981886983952547978) (lf 981897977524863054) (lf 981886983952547978) (lf 981886983952547978)) (node (lf 16711622809) (lf 131953073193006) (lf 16711622809) (lf 16711622809)) (node (lf 138553297944780) (lf 1022424877485293588) (lf 138553297944780) (lf 138553297944780)) (node (lf 3277077) (lf 828743701605318676) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1351813) (lf 3211609) (lf 7231970441589584003104) (lf 1351813)) (node (lf 7046766629) (lf 1144013269854748700) (lf 7046766629) (lf 7046766629)) (node (lf 113812943986883) (lf 1117010367815008314) (lf 113812943986883) (lf 113812943986883)) (node (lf 8389501029) (lf 124809335242812) (lf 8389501029) (lf 8389501029))) (node (node (lf 918828891447050372) (lf 1089564) (lf 990906279042613296) (lf 918828891447050372)) (node (lf 34637904994343) (lf 139654620758044) (lf 34637904994343) (lf 34637904994343)) (node (lf 8117504253868195217548) (lf 136353132871756) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023669) (lf 990888684440387596) (lf 2023669) (lf 2023669))) (node (node (lf 98966248267908) (lf 1144013269854748679) (lf 972886377472131142) (lf 98966248267908)) (node (lf 93091568025198314593337380) (lf 9298140884738121613342) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544308436063486509076) (lf 1144046255204073572) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16980549821) (lf 8560081961807954444302) (lf 16980549821) (lf 16980549821))) (node (node (lf 34636696838159) (lf 139646903238740) (lf 34636696838159) (lf 34636696838159)) (node (lf 1548349) (lf 963865983540953134) (lf 1548349) (lf 1548349)) (node (lf 14832771233) (lf 1022431474689376278) (lf 14832771233) (lf 14832771233)) (node (lf 3293473) (lf 936830092662407188) (lf 3293473) (lf 3293473)))) (node (node (node (lf 598033) (lf 3391845) (lf 936836689732173856) (lf 598033)) (node (lf 3959791659) (lf 2031644) (lf 3959791659) (lf 3959791659)) (node (lf 5973352521) (lf 119860592590926) (lf 5973352521) (lf 5973352521)) (node (lf 7584210991) (lf 1022435875957178438) (lf 7584210991) (lf 7584210991))) (node (node (lf 7600842263877932630150) (lf 927828389891653639) (lf 990910677626060856) (lf 7600842263877932630150)) (node (lf 131404458746023) (lf 7527082316872943042590) (lf 131404458746023) (lf 131404458746023)) (node (lf 131405666967751) (lf 9298122896727891165262) (lf 131405666967751) (lf 131405666967751)) (node (lf 8389566565) (lf 7969876222341210996748) (lf 8389566565) (lf 8389566565))) (node (node (lf 2214797335) (lf 14630469639) (lf 2214797335) (lf 2214797335)) (node (lf 9002857884217955877012) (lf 112161729380396) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 972895731106496662) (lf 1022418279878557708) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2089209) (lf 972855591146553358) (lf 2089209) (lf 2089209))) (node (node (lf 105014031999119) (lf 1144031962157006934) (lf 105014031999119) (lf 105014031999119)) (node (lf 139100905971885) (lf 117659824472116) (lf 139100905971885) (lf 139100905971885)) (node (lf 57731273252903) (lf 124809335013408) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457327) (lf 990882088041611286) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 155659) (lf 3350935) (lf 7674737329858134196246) (lf 155659)) (node (lf 55528894275619) (lf 783713199668314140) (lf 55528894275619) (lf 55528894275619)) (node (lf 140200551768223) (lf 9298122882434240004148) (lf 140200551768223) (lf 140200551768223)) (node (lf 892971) (lf 1022424878693253158) (lf 892971) (lf 892971))) (node (node (lf 1138699) (lf 3482023) (lf 120957285679140) (lf 1138699)) (node (lf 90673421238059478307651620) (lf 1135020364117164060) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6107521091) (lf 139652339056726) (lf 6107521091) (lf 6107521091)) (node (lf 13577312605488510795824) (lf 7674485122781442850828) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14026940557) (lf 1134993976576671774) (lf 8560262131081817030716) (lf 14026940557)) (node (lf 132503030833321) (lf 918821191039942686) (lf 132503030833321) (lf 132503030833321)) (node (lf 14027448521) (lf 1144031961552699476) (lf 14027448521) (lf 14027448521)) (node (lf 16712130745) (lf 7674521152677973508110) (lf 16712130745) (lf 16712130745))) (node (node (lf 12550660243) (lf 17046683655) (lf 12550660243) (lf 12550660243)) (node (lf 1107989974287171734) (lf 9372080991117006307372) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1558312547588464722) (lf 1022435872199081998) (lf 1558312547588464722) (lf 1558312547588464722)) (node (lf 3244301) (lf 8560009907512451268628) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597579) (lf 3178833) (lf 6936768493214165762080) (lf 1597579)) (node (lf 10847144907794660253702) (lf 11677319196) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 97926090784102505085681668) (lf 12483084346) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1958059) (lf 1022424879901212728) (lf 1958059) (lf 1958059))) (node (node (lf 42333143965709) (lf 3539325) (lf 7305757426680649449520) (lf 42333143965709)) (node (lf 130304812884133) (lf 119853613269020) (lf 130304812884133) (lf 130304812884133)) (node (lf 12249124497688531386380) (lf 138554572243056) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 974965) (lf 675616916227932172) (lf 974965) (lf 974965))) (node (node (lf 1220629) (lf 95666437783598) (lf 7969930296323065118788) (lf 1220629)) (node (lf 12148170915) (lf 1080950779504394270) (lf 12148170915) (lf 12148170915)) (node (lf 6107619411) (lf 1135024762163871830) (lf 6107619411) (lf 6107619411)) (node (lf 2072827) (lf 7305649321597894688782) (lf 2072827) (lf 2072827))) (node (node (lf 33537050976269) (lf 1080977167783411719) (lf 33537050976269) (lf 33537050976269)) (node (lf 34638576115755) (lf 7600977388355065577518) (lf 34638576115755) (lf 34638576115755)) (node (lf 69825364451407) (lf 1022435872601735188) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211543) (lf 7969840197942238478356) (lf 3211543) (lf 3211543)))) (node (node (node (lf 188423) (lf 3359067) (lf 846764697184600096) (lf 188423)) (node (lf 11342766245) (lf 102261292744732) (lf 11342766245) (lf 11342766245)) (node (lf 927851487757353094) (lf 9372080998813587701818) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 8389500973) (lf 936853182742134846) (lf 8389500973) (lf 8389500973))) (node (node (lf 43433863667727) (lf 8926167068) (lf 8560262124484747264048) (lf 43433863667727)) (node (lf 34637770711055) (lf 8043555122140730982430) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854109071898083468) (lf 1135019264605732940) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007219) (lf 828739303558807564) (lf 2007219) (lf 2007219))) (node (node (lf 10256777027746147745798) (lf 102263507550266) (lf 990910679236673616) (lf 10256777027746147745798)) (node (lf 103915996995749) (lf 1080950779504541726) (lf 103915996995749) (lf 103915996995749)) (node (lf 48934106488855) (lf 139654620758118) (lf 48934106488855) (lf 48934106488855)) (node (lf 9335178535360133824700) (lf 846754801579950094) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10551960982613844549654) (lf 117656670470230) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 33539064438813) (lf 1117012566032990254) (lf 33539064438813) (lf 33539064438813)) (node (lf 1777825) (lf 124804636852246) (lf 1777825) (lf 1777825)) (node (lf 3227941) (lf 1044916484390502420) (lf 3227941) (lf 3227941)))) (node (node (node (lf 79791760605869320014184452) (lf 3359079) (lf 120957017243680) (lf 79791760605869320014184452)) (node (lf 11745468587) (lf 112155823800348) (lf 11745468587) (lf 11745468587)) (node (lf 14027399367) (lf 16644685902) (lf 14027399367) (lf 14027399367)) (node (lf 8523735119) (lf 1022435876628267088) (lf 8523735119) (lf 8523735119))) (node (node (lf 1140973581) (lf 963857190602063902) (lf 7231979464182001549372) (lf 1140973581)) (node (lf 8781442908838841073806) (lf 8855247890182446678046) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1071971074416656582) (lf 1117012568180473934) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 7852564533) (lf 990910674673270796) (lf 7852564533) (lf 7852564533))) (node (node (lf 3825410069) (lf 1089638) (lf 3825410069) (lf 3825410069)) (node (lf 12416606359) (lf 119858310889516) (lf 12416606359) (lf 12416606359)) (node (lf 1108003719927611542) (lf 1022425976460066828) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2072817) (lf 5903633724897170210836) (lf 2072817) (lf 2072817))) (node (node (lf 18144022470673) (lf 136354072666202) (lf 18144022470673) (lf 18144022470673)) (node (lf 138551150149804) (lf 131953475846196) (lf 138551150149804) (lf 138551150149804)) (node (lf 1908841) (lf 1022408385884373028) (lf 1908841) (lf 1908841)) (node (lf 3260721) (lf 747680007824130070) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 548883) (lf 3260741) (lf 936831192174034966) (lf 548883)) (node (lf 88253503491431971867082756) (lf 927828389891653660) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13624713411) (lf 1144013269855141940) (lf 13624713411) (lf 13624713411)) (node (lf 811083) (lf 124809335062566) (lf 811083) (lf 811083))) (node (node (lf 9597722763) (lf 3473779) (lf 990888686185218086) (lf 9597722763)) (node (lf 103915728511147) (lf 6845792284) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698520779) (lf 138553095848026) (lf 14698520779) (lf 14698520779)) (node (lf 16175194289) (lf 6051198665889813790732) (lf 16175194289) (lf 16175194289))) (node (node (lf 7674638256168252850316) (lf 810742494416699399) (lf 990899682912272446) (lf 7674638256168252850316)) (node (lf 8855234388183685070992) (lf 9298077834343338311710) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14027432137) (lf 1135039055815114836) (lf 14027432137) (lf 14027432137)) (node (lf 136905641238745) (lf 8559964868217642598414) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14698373279) (lf 981896877879017548) (lf 14698373279) (lf 14698373279)) (node (lf 171527639564312) (lf 102266258800686) (lf 171527639564312) (lf 171527639564312)) (node (lf 14832853203) (lf 1022399588717477908) (lf 14832853203) (lf 14832853203)) (node (lf 3162383) (lf 6936723450620822208532) (lf 3162383) (lf 3162383)))) (node (node (node (lf 7158066364012550996100) (lf 3293521) (lf 6936804522011184791584) (lf 7158066364012550996100)) (node (lf 783718705347707014) (lf 12080021532) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 109964384813188) (lf 139650460008506) (lf 109964384813188) (lf 109964384813188)) (node (lf 2056363) (lf 1022435875017654328) (lf 2056363) (lf 2056363))) (node (node (lf 81000834017446539126980612) (lf 3441023) (lf 846773493277622320) (lf 81000834017446539126980612)) (node (lf 8707709976289488486564) (lf 16643817500) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121510062301381) (lf 139654889193596) (lf 121510062301381) (lf 121510062301381)) (node (lf 974947) (lf 7010483400919983849484) (lf 974947) (lf 974947))) (node (node (lf 46732801187861) (lf 918833288956182580) (lf 8560262135479863541828) (lf 46732801187861)) (node (lf 1466515) (lf 8043744273325080887326) (lf 1466515) (lf 1466515)) (node (lf 14698569923) (lf 9372081014206750490710) (lf 14698569923) (lf 14698569923)) (node (lf 2072701) (lf 7305658328797149446158) (lf 2072701) (lf 2072701))) (node (node (lf 10478020867438799912972) (lf 1144027564110495822) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 11585104750433446281258) (lf 8855355985369596788782) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 52232641437727) (lf 1044959918052671508) (lf 52232641437727) (lf 52232641437727)) (node (lf 3326231) (lf 7231979442191768993812) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1237127) (lf 3490139) (lf 855771896439357472) (lf 1237127)) (node (lf 11879653541) (lf 13690830876) (lf 11879653541) (lf 11879653541)) (node (lf 1646665) (lf 119860458373196) (lf 1646665) (lf 1646665)) (node (lf 16980484301) (lf 1044959920871243838) (lf 16980484301) (lf 16980484301))) (node (node (lf 81605370723245044590043142) (lf 774706006252159006) (lf 7674692312553558081592) (lf 81605370723245044590043142)) (node (lf 97318524510351) (lf 7600842271570151194654) (lf 97318524510351) (lf 97318524510351)) (node (lf 61029271347279) (lf 1080977167783460942) (lf 61029271347279) (lf 61029271347279)) (node (lf 2023603) (lf 7969840193544191967244) (lf 2023603) (lf 2023603))) (node (node (lf 14429659287) (lf 13825515598) (lf 1044956073788506192) (lf 14429659287)) (node (lf 101716973625493) (lf 95669054717996) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441748167) (lf 1022395190134030348) (lf 119311441748167) (lf 119311441748167)) (node (lf 14093884496544902529086) (lf 7674728318260832927758) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10805829775) (lf 1080981567239487574) (lf 10805829775) (lf 10805829775)) (node (lf 68723570810925) (lf 1135002771931316270) (lf 68723570810925) (lf 68723570810925)) (node (lf 843875) (lf 1022408385615937568) (lf 843875) (lf 843875)) (node (lf 3211559) (lf 7231844335302459260950) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1646727) (lf 3309929) (lf 6789194542823244169252) (lf 1646727)) (node (lf 11745452195) (lf 112157031759900) (lf 11745452195) (lf 11745452195)) (node (lf 14564270277) (lf 14630469716) (lf 14564270277) (lf 14564270277)) (node (lf 16175194287) (lf 124809335472216) (lf 16175194287) (lf 16175194287))) (node (node (lf 2214731789) (lf 86868129726469) (lf 7674728343549600366652) (lf 2214731789)) (node (lf 1450033) (lf 112160789856286) (lf 1450033) (lf 1450033)) (node (lf 1071971074416623758) (lf 136353267089486) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16980549813) (lf 5903624714399380570126) (lf 16980549813) (lf 16980549813))) (node (node (lf 5973155865) (lf 16107044871) (lf 5973155865) (lf 5973155865)) (node (lf 12416508055) (lf 138550008840236) (lf 12416508055) (lf 12416508055)) (node (lf 12691760790363645214744) (lf 124803965763596) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3195139) (lf 7969669061156398088212) (lf 3195139) (lf 3195139))) (node (node (lf 1297054836503805968) (lf 8926314596) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 69823216705567) (lf 8855355988668131672116) (lf 69823216705567) (lf 69823216705567)) (node (lf 62129454227497) (lf 1022421580024102948) (lf 62129454227497) (lf 62129454227497)) (node (lf 3178809) (lf 990893083158052886) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1335429) (lf 3260743) (lf 1044956069896192022) (lf 1335429)) (node (lf 6641602578041397330052) (lf 86868129726492) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14161633475) (lf 9372026952319524274228) (lf 14161633475) (lf 14161633475)) (node (lf 1958125) (lf 1130506872374657072) (lf 1958125) (lf 1958125))) (node (node (lf 1171595) (lf 3187075) (lf 990895283255083046) (lf 1171595)) (node (lf 103915460059277) (lf 139646433132572) (lf 103915460059277) (lf 103915460059277)) (node (lf 13893197963) (lf 2031716) (lf 13893197963) (lf 13893197963)) (node (lf 16175177937) (lf 7010429357724455305228) (lf 16175177937) (lf 16175177937))) (node (node (lf 1220755) (lf 963864887183458348) (lf 990910678028714046) (lf 1220755)) (node (lf 1466419) (lf 927828391368441886) (lf 1466419) (lf 1466419)) (node (lf 16174948553) (lf 1144052852273938516) (lf 16174948553) (lf 16174948553)) (node (lf 16712016057) (lf 6789122473134578204686) (lf 16712016057) (lf 16712016057))) (node (node (lf 119857371824266) (lf 113258623828046) (lf 119857371824266) (lf 119857371824266)) (node (lf 12416622761) (lf 117659421818926) (lf 12416622761) (lf 12416622761)) (node (lf 14832853197) (lf 1022413882368851988) (lf 14832853197) (lf 14832853197)) (node (lf 3326223) (lf 6936804515414115024916) (lf 3326223) (lf 3326223)))) (node (node (node (lf 303109) (lf 3490133) (lf 990893083829141536) (lf 303109)) (node (lf 3825541159) (lf 98962892029980) (lf 3825541159) (lf 3825541159)) (node (lf 56630687948871) (lf 9371873833230728282170) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584194661) (lf 1022424880169648188) (lf 7584194661) (lf 7584194661))) (node (node (lf 112711552868493) (lf 139646903238663) (lf 8560145030894435418160) (lf 112711552868493)) (node (lf 8707709976289488437388) (lf 136355548889116) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306155323533) (lf 1144026463994544204) (lf 130306155323533) (lf 130306155323533)) (node (lf 811091) (lf 8560009903114404757516) (lf 811091) (lf 811091))) (node (node (lf 810731505810817156) (lf 981883683739484212) (lf 990906280519008326) (lf 810731505810817156)) (node (lf 33538930286629) (lf 1117010365935960094) (lf 33538930286629) (lf 33538930286629)) (node (lf 48933972254741) (lf 1144050659424714842) (lf 48933972254741) (lf 48933972254741)) (node (lf 1711436586065690684) (lf 6936768483318561112078) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 52229017165847) (lf 8926298196) (lf 52229017165847) (lf 52229017165847)) (node (lf 12685107371) (lf 927837187461464110) (lf 12685107371) (lf 12685107371)) (node (lf 14832836817) (lf 1022418280549646358) (lf 14832836817) (lf 14832836817)) (node (lf 3178785) (lf 990899680093700116) (lf 3178785) (lf 3178785)))) (node (node (node (lf 204807) (lf 3318163) (lf 8560172043696106668064) (lf 204807)) (node (lf 15637815465) (lf 14630469660) (lf 15637815465) (lf 15637815465)) (node (lf 7047028807) (lf 138552156323916) (lf 7047028807) (lf 7047028807)) (node (lf 1957999) (lf 124809335308356) (lf 1957999) (lf 1957999))) (node (node (lf 113811198697611) (lf 10604306462) (lf 8560145035292481929272) (lf 113811198697611)) (node (lf 131404458762415) (lf 8855220868584682405918) (lf 131404458762415) (lf 131404458762415)) (node (lf 100949364644900102929465414) (lf 963883576666538062) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1859763) (lf 7231979437793722482700) (lf 1859763) (lf 1859763))) (node (node (lf 14429708439) (lf 14362386518) (lf 14429708439) (lf 14429708439)) (node (lf 6936804533563976614036) (lf 9297969755648862617644) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415255) (lf 1022407284762116108) (lf 135804250415255) (lf 135804250415255)) (node (lf 17114783935) (lf 990900779202691086) (lf 17114783935) (lf 17114783935))) (node (node (lf 105014166282383) (lf 136353804247126) (lf 105014166282383) (lf 105014166282383)) (node (lf 11658900734476825231388) (lf 8855274923874838855732) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 57731139018789) (lf 1022424878290599968) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375405) (lf 990879889018322966) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1646725) (lf 3457387) (lf 6936804524210208047140) (lf 1646725)) (node (lf 12550758539) (lf 1144026463994478620) (lf 12550758539) (lf 12550758539)) (node (lf 15638143177) (lf 16912449620) (lf 15638143177) (lf 15638143177)) (node (lf 1144046262788145326) (lf 15235514462) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 5436088337) (lf 86870479126558) (lf 7969885255928744820796) (lf 5436088337)) (node (lf 11216124826914795126800) (lf 119857371365406) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62127843434569) (lf 9372026966613175435342) (lf 62127843434569) (lf 62127843434569)) (node (lf 7986798679) (lf 666610816484802574) (lf 7986798679) (lf 7986798679))) (node (node (lf 14563877015) (lf 2031623) (lf 14563877015) (lf 14563877015)) (node (lf 12013854871) (lf 1080958476085788716) (lf 12013854871) (lf 12013854871)) (node (lf 16711885015) (lf 1022405085873045518) (lf 16711885015) (lf 16711885015)) (node (lf 3383707) (lf 6493974571253223391252) (lf 3383707) (lf 3383707))) (node (node (lf 2617548835) (lf 139647037456484) (lf 2617548835) (lf 2617548835)) (node (lf 12819325087) (lf 8855364995867386429492) (lf 12819325087) (lf 12819325087)) (node (lf 136355549880488) (lf 1022431475628900388) (lf 136355549880488) (lf 136355549880488)) (node (lf 3359035) (lf 990895282181341206) (lf 3359035) (lf 3359035)))))))
set_option maxRecDepth 524288 in
private def p33350 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21aa94ec7310e6a0b74208529b8cd217a23c2c89b0f0a01ba94cc83903e6203c3e452638a0e498c037529795a60fd457a526980de49a410b529586d20e32949c6e70c8e17541b28363041a0f1c2f1873b252321a444e88a8a51f05f404642d985b208da93ac1f524ea15e2946c8450f5b227c3d6528b8b0e0232936c18724d9224e45388930d8949760f98847a4ba1ec22bdc57b0276211c3d1c8a10f4515ee231857aa51349cc3c152878f8607da942c17307354a0e3f8885f0f39470608d814c8f1b47043c6528188a213e2290c521011949fe65b927d87ea2eaa93dc05700b20e4293cc6ef112b227444a86c49093226c42452778f7e1e5e44f8796a4eb212492ec89b0f85349693a925d1a4949d62d585b519e120c6418927391421e32938c15f071949be0c4926d82220232935c05700b20e32934c7cd0f05499e2bd878780de1e1c4255263a4c61e12932c84924c7226c419526180aa0bd23e7c89b0f9d27fe4fe89ff0119497e0c5808c83471b6c368925e8343068c01581a0a4bf15fc2b4525d8b5e339a92dc3090cee0bc292cd1650dd2183439c4595876a201c2ca52578a621074226525587220e24092817d02c1201e403881110b1210644e8840904b1cb441248b19022201a43ac88f10e91ffe45887ff0eaf1ca43ab86bb0761494e8c988a2a4a3188c30f840d22bd493e8fd863aa49b1bec3348754a497041c0725249887e17a28fed1c723f9491e2ff924584ba0eaa921c493098949063e2923f8f0e01ba91ec7c30ff3226c3fc47fd90be1ff291dc663109d48e63a08754a46f198c3aa487f90fe187291ac655093a4872452c537006d1de63bc88a48eff0ccc8f047418e5622c445a877f0ef2228c4288740a467038427a484f8e56471c42791fca46309cc8ea522f8e6a09e4202867b078a1b5c3b1484f909e1d543bf86af11461ce2916c8b3109d47f639585910b1e184c8fe475b8e521d6a915c66f0eb548a633a91b4a38f1c9c45888b50efe1de44518851245145b639a916c873b01bc8e3839ca45316442c7860d0d661ce2913c125033d475639a833323a9489639a84070ec50c66384856e862b0c640418314a4471cd4200915ea4431c240af8390a43f1c241c8456d82be159e2b686d50acd487633a863aa437127c24d8036a4331ca439c9217a3be485639486fb0cd21d5a2f6c5d70bd9484e24991ec980f1ba460347438dd21d0a908c5db046d21ee3bf887b0c39215e32a9061056e0c2411b477d8efa215a907c64d241b16bc394920b0e72228c3bf884f11624602905c5af091619bc39486af0d661d548c8858ca413229c4285207814e06642508036a40b126424a8036a323464442852038066067a20fc0a7083e04b401b52018be217aa8ffd1db116d47f635c8754a3f717642ed8036a3f31bf42da8754a3ef22ac413c88f104d47d632284fd090a02c425751f38d1a47c645288a7111147be8b18886a3db196c8da51eb890e1ca445a877910a222c43bf88a30e721acc2c651e98cc6479e3948756a3cb038413c840305e1478e13c82f0a3c31c240af838aa3bf472c45851dd8dc215ba8edc89d10e54766086831aa3af187442a888f10fd47561ff83c4a317462c3ae51d38a621c240af856e8eab1ca43aa51d183160eaa8e7c5c303d1473642791cb9166228a3f3c88f0fcd0e6e1cd91c980de471e3fd8787910a1e1a8e2c3370dc604a41c551c3882a113a1b4c047049e080c111435f86be1b3c1b440c180860a9c06051c191421f02091c0f703e1048609181210dc546fe19683c4a37b1c240b0506d86560e2a834c0450dea051a831d06920da11a4831506988d6119c83451bb840608828dcc36306be1bd412d8602a0c3094412782b6a0bf378422d8de2a0b7416c830845920bd416e22f846520b546de236846f098946d639a82730c7546ce02182b1097e03128d8c05904a602328d7c249072904fe08f8183027d46b6137865b092e18ea8d5c18703f946a602d84730119469e153831ca34b04b40218140a347047c1ab813ea343466c061865b056d467e1dd819ca33b11f438f86a50c09466e02180c08f9b22843e6400180260024000806f08821e0440dc89f1035466628b808ca2f31c9c3ff88050efe1df445188570e83163c2c886b30c1a1d02412c3b70d86164a149c21507aa0a4a3f0c11d02891dee3999178852710b437680b10baa1794434877b0fc22094149861b09612206414861d0efa22028cbc67d09f1160e38085830ac946560c88195006d464e45987fea3231de445a518f889600da149c6510525463639483f50ce209a43ad918ba2e60ed28b5c5d50dde192c8b5518982be15a28c3c32d06cd46163d8889b0f31460e38486e2a3031ca4337848b0eaa1ae42c6517f8e520fdc1e78267076945f619986e2a2f71ccc2989179893a16728bbc6eb0c9e0f5c39d51758e6a0ccc1e251718e5245c28b4c3b30d6a45a28b8d1710efe228c39e86af0d6a1d641d99173916a20064538800a2e31ca43ff88b107661aec3ac429381620a4a8b7c321076145b61998279078945ae10a85e4a2d30ed4307873a8c131ca442788510efe1de445188b50e7218243aa51678f2e227c417487d8c3a22d4453887ca2cb1cac294858ca2c722cc4585161883611528afc7070ec533d6330866519e917fe0408087063917f62fe808b0bfd) (ReplayFast.packedGroup 6 0x113298cc73b24a60eca98bc64724194c5609291bca62710f4277531187b21cea974c6e925d14c3e217881900dd224e44988b4a61b09e417a5249885a4922985c09f01c54c2613086048fbb1e0c3ee822aa60f060c0a1530584f20f12981c09f01d54c063c187f10601472e32491caa49349248b252ffa39a1cea97ec64f0e75229e9048779114d4bee37a8362a5f3053c97bc7ad0eed4bd604f924aa5e7027c07252f1824a0672977c50b25db124c27752eb8bc2150441f886ca5d3193439c52e184d24b82949c64d25264b9e8e68738a5c712742d0859ca5c30f4c39d92b9a4a60ed294dc10901d14a4e2979281890e1632936c59f0b39496612f8600a4ab122c2c652498a8220f442943038f061fc418151eb8a6216728e5c42d0bc1470613483b8a34f041c07444f18c5a13c28d1c41508a146863ba8776a2cb121c8b2519f80a64b8a439c03b10e5462639392928b2b1cb42ca518180aa4b828b7c023250145a619b92b8904b121c41248b3a4f64952453c72724b1215e02c88569143010c8d0489f8e4e45a244ec6ff2491226e32091ea913316bc8c045eb8bae17aa44bc70923112246396916e911f013c8e0488d8bae4a6a16cc05905b1221612e926c91071ca48e5487f8306468a437c099233d219e08691a6876b1cb41da45e18baa178209cc03d027117a62eb85e8842f00fc10b442f808210ba218c041086102de01d80b6816700ec05940b5807602d205cc03b0171053e027814e829b013c0a64151809e05420a5c04f029504f601e813c81a3013406840d5809a0352069c04d01a5035e02680d6845b0144116422b80a208aa219c0410865086601f8218845f0144117413b807a04ea221c0530885111602984448883014c22047598e521d62431c8a710cd1e264598788906b22cc4374817910a205a3edc8850fb51f4644287d08f2322143c847ef910a1fba3cdc8850f35207e4428834903b221440f47d991361f623d8c89b0f611e9644d87a49023226c40e47e590221f9241fc863107d20a643188288f7b218c3de47bb90c61eea43cc88f10fd21a6447888c8feb22743fa483d913a20f2430c89d10d1203e40788609033203c40c4877901e21e2426c80f109920e640788389043203c410485f90be21da406c85f1019202e42f880a8fe3217c3f847dd90be1f723e9c85f0fa500664508018902b228440a4775913e1dd242dc89f10b51f5644f87d48d8b2264362478b912e1b123c4c8910d891876441861c80df1e2c03747838f1201ba3c0c78300dd1dde3c0806e80331ddc00c52e5885a192437684b101520af410685e4a3170fd4338872904d2462a900c6610bae4802361c5b307ee0ecc3618729076a186c35d86150eba214645a88a710a21632915c72924550ec639683b087731cb41dc43b38e5a0eca1dbc72d076d1ce639387388e7f1c9c39f475d8e521d722c8c72b0b211636395858c8b1f1cac2c745938e56164a2f1c5d50bc517962ea85e48527194414952d380b64b4a96ac05b25a94b4602a92d0a497015492552bb8a1a4aea92bc05b24ad496e137925aa37b015c8de40c1821a03028e1c05b2385479633e91e4a3f319bc8fc51bf8e6a46fa8ddc24f237504fe022813ea367043c8d9519d84c2467211bc059046d114602d845088ab016c22a444f80b6113a226c05b0899114e02d8452a2c3016c8b047638e621d8a8afc73122bd088602382208b3b1ccc2ce40c78086031a061c0430185082e2ed820a884317642104145808a05120a0c0450281039e02a80e681d7015407547e1808a1f820b0c05702c103a602a80e881c7015407140e580aa0392062c0430189032602180c8828701140a14147808a051a10fc047043d089e02382268447011c1114225808e089221ac049086910e60248438886f012421b443b809210ea1e2c735078945de39391768e9f1cbc3a744e580aa1392961c7272585009e0238026a54f1954953521180b248423bac77500314b8e080845b24c54b8607180a10147028c31d52df995e2eac17c8b76a5bb11442ec841d0dc54b6e319827f04fa1b8c96cc5330a6a00da2bdc171008215ea96bc033005612922f5c6690bd5139608484e525a14b5627192d38836113a968c0a301c94b3e13c83fd05e14b3602a805905dd4b2e96585b50b762d02965cb25259316e467352c78c96085414752c586660ffc91052c38e561ca46a05055a0aa4b0602d8566a57f176c3198223057134be37d86fd1a5d4ade1d392b6a11f457484785df22714af6338866917ad4a06017849f2501415638085670ad210742274ee39dc63eec0d49054a517161494552bb8cea124c27a52b9a4f600c4092823707214ade1d2808ca56b3f2c0d48ef0a05340a47c683432081009e03a802704453f0e7e38eff09aa3f0a959c023004a067a958c703074e05541c550538e4e414a957c16f07354ab637386470e771c9c39d47e3911e1f8a955c48b22c94aa633a851109ed1cf6393873ca2df09a48b74297852e18ea8e5c52f0b56163a829c73b0fff472c3ff482d911e20b27dbc5ab0ea93b7e022804300923edc82981a91dbd15ee29f857a8aaf155c37152a78086011c184826f05714a8e37a92a2a54b3c7c1a18ef6a5470114023832b07460d92950c23b1c314a26944806e90e701bc94480b8905721cc44e882aa53f0ccc1c4486b911e)) (q (ReplayFast.packedGroup 6 0x521e40b884aa90b127427a45638ac2158c37153f38f8607d28ded1bd27e5520e101821ea90304348cd547f867209f41e2547d8cb60af2a3dc70f0e2a1b8aa3ccf2b1fc2071c82b4eb59da207340e28e891d6a51de082930aa8eb18e413e88a50b3951ce1309419830e5062453c5290b5e229aa38c259044d51be0188222a8db1c0c1c5546b8efa22ec8fc5469a6461d5244ec5d71139519e0bd8160a8cb1ce48e69254a44b19e491254638cf2457aa30c8351145517e2988564a8bb086ca224fb78dfa3eda943c785250d516e381917d8e6a45f2a2cc2370711515e24e84eea8ab0cac384838aa89f09cca27545381f20bec05992730fd55146198812106cd0ec68f386150761513e1f89174a89b21ec3ef478b90f21e2aa25c609086a10542b2544990d62152414c5e1095a20a44365447887e47e42da88b9105a137a921c7310e0e4fea5d1c50b248503ae32080eb17455116196918706c2060c0a0486390c62222a21c5f10bc1510636a8724a87f1c0c1d1906ca87b1bac1e6873aa3df47bc3aa535f8e6a4d7aa1dc6e90e7150e6018802b02a64ee2a1bc343042d50d609481270dc550ce04b81032336030c9f180e32863124c33e940ca85f0414a16c1d703f950aea108776a85314fc08d813c899f187c31684c8898f133c31284c6a53303fc94c8504a84f04e4a12c3950ffa1ea2a11c181028150863d687d5029608ac0dc82c101c5507e01d80fb0eed50762ad8450a83706a409d54198e3e0eaaa0bc723282b11fc3014821842610c227bc8210f6d10be29f8413085d13c627884f6a827014c027901285fb1e0c3f882fc8f2b10bc40c8794a71f021c9c7541182960054115540f8c3e18b4265540d8cb64da23d5c8190f55502e08e8140a7a319049e8540988be1e12a03c32b27994776384815f23ba4882a02c6250c720ada25fc6590dee1d3a1c7c4b5097e18ea1c3c38f0dae0e1aa01c1710236153c0a75401933e16bc4de53ff825602641de81a4a7fb04ac37153fb86561b8a3e9c207044501ae035806700da085c3e987a90f264fe609c800f01654fde08f8140a7eb0dec1b786e2a7e70dfc37153f18e1215a29f7c4b708694fb604c80c2a7d702940cf539782724e5c0a653e9882a10d29f3c337006d4f9604880d4a7c7025c08180e48eaf458c8c98756a7c31b7c369838ca7bf1cb49ee8879100622e43ab53dd8d6e1b049edd1e727b345cc1d853d781364f5608780c2a31f4b649dc856502b6463a9e9c25704454f468f98738a79f096411053cd8e060e229e5d23f00de1ecc410814f002e11029e4c46701fe498a9dec09723354a76298856890bf19d428684930ca613bc9de86750a1a124c27a865310be079494e53c781e603c481853c583060d4c1d553c381fe03d478e53a18a7e28ea7c8c03d008200fc7c8485f8926143433a885f0e3e0984301847309dd217e28686750ca61ab442f81e525754bb62338e7490bf124c97693a109e920de42f8836a7431b4c36c8493020e0b749d080e32346025c264529d820e0b7494e9180a7831f4c3c153bf9b8e153473953bd8d5a1dc413093bb88e6180a9dcd2d90ad14c7e375931ea76f1bec90a91ff11194ed63708568a74b09a416951a388da468a9d0c25d00b6124c9d0844b089202340be85690dba4e9421b84c8a76707fc10b53b1854608829d7c6dd0ad14eb66db83451c094eae1e78a36a7534ea41e483cb14514ea65b183d514914e9631d84f505324e929d3c745086e13129d2c2dd020e0c4a9d1c3d914514e86024804309914e7e327873ea73b1cd41999182a73706140a35399820a03a29cbc7a30f5d4e5604c819ea72719c43ae4349826e0d229c8c33307154bf61ed86e925f94d863249360a71f020418d538d890e12c29c5c1370a894a369468576a71304b429d802f033d4e1e96d83c4a70b06c409b8bfe906303ec2848831016d4e0e326873ea70304940b0537fa2d208dc016819e9a2b099468a52fb87464bea9bec0a909914dee10a86ef0bc54de61fc9374a6ef0f3444853758ce21d6a97dc32b25f54dce374873ca6e30cd411b536f86560e8c1b0536d84de0aea9b5c26f05e14da6137863a96f719345bd53678c8e193c5c453658a52163a9b1c67b080a1d8a9b0c42d0bc94d7e19692db237d4d761de86e2a6b7486c31d53598e72477c3ac53578c9e1ce29aac6eb0dd230125e9c67117a54c463759310a2f30f4c8bc86c296f7193c5bd524187b21bac39e4d15819e19cc169480990121e9409c4c4b8dd234523c4c7891145307692081f097bf18e415d4b8d971a30741e58c4a971b0f641e98bde96bb2d741ec83d517192d7660e83db16b9493e0cd81990786493a9a9c54f22954d461968362a69f0eec0d0534d8b964d3480dd01b03763d9a9a6c5d10b9641aa9a5c2af0c754d263d18780a68f183439c534587c61d3a9a1c321076d4d0613383b4a67f19f431d533d8a4e150299dc27307894ce619686e2a66f22d43bc8738a66b191c075c6e70e71028605080eaa66709cc8df53318136466a997c21b056d4cb629488a6a4db125c9365325915a1eec0d94609883210d22c6c6090b1a1834309873923be1d52453c6e9114e18242c688b526494cae8b98758a65320444195327a2c61634992c6130ea94c8e8ef873aa643081c10f531f826e0f642a2873b263b20fc456531b882a) (ReplayFast.packedGroup 6 0xd848fd8119269225041ef8df3068a290a1efc16d2a2620241ef53498dbe1b2c1b08e2b2a26290a10cd519050654947258e2b049a05cca9382a301324fb455d8df523f6130425e93492a26049471f8e431b82177c07f804f0431549e9fb94feaa4b54640d5894127ee53f2a91c041009a03c41ce49418dbe1b2c14182a327da2aec1b08d9b098212f49a48db71b4236b46d38245067e177c0b980ff12820862a8cc6330dbe176c36582bb056e2aeca8c55218bb64f4aa8fc14106c533ee67d86590d9653942e0874eaa3b04040798d8c99f7196436594e50e9e176467d85a50871525ea4b8362aa330d8c11154978716502e0bc940a99f702ec32c86cb29ca1d3c67d876f0b9237946ef86df0bb61b2c0208463292e0cf41b08363043a011c9d885c90bfa376c6f68d5d02ee093408f814100e605e48fd8db9013e013c6bf80ef0739525e2ed95190b92376c6ee8341067e36646ea94970445546e2078762aa3317242fe8c151bd9545e0bd93e0aa27544c6d1833f1b35544e1a083431be933ee05d86590d9653943a786290c660a0c15d82b719f6525c2e48ddb1bca377c6ec81770082544c23182490d02545c3568de30c060404239830300a63782a89d5132a2f12f463e8c5d2a2b10b464f55138bfa37646f68de32a231a246565497810e08740a34cfb8cb218cca7282b7057602ec365874f0c5218c436f85db0bb20d8c1118369298a022c041876f0b8a33ec22785a5292e13d267dc5c919f502eea6d80ba9837104c60d4cd58a7e3352a87c4bd01854f062ec93a09bdf091c1208dee84334f0410c5503808200fc6fc54f988d2119472d526983fe49a29fcc18327ed02ee32c94e50d961d3c2e4876f01754eb607b80ff1ae134ae3d193f88177196436594e50e9e169432c86cb29ca1d3c31980bb057a53e415b825d1a56060c0869502a743130421c4d2b8dbe1764365836729e20eac0c5817d1a56390626084349a571b4c36e856b2a1e39046d48db71b2e369c6d78d9b0a9e177c6954e418dba1b2c369856b0dbe0d9c9d08e411b8238fc722854f0a7e34329d0c1ab152e398c73d93ad2741543e36e86cb0da615ac36f83671bba36646f08dd51b7252fc6f2854f068a300205dc6590d9653943a785c501754d2601e80411b4d02eea51835729ca02ec151934929fe299aa80c10705ba0c6aa7fd4fd1ad206a46d154fd835654029a4cddd1bda36646ae81af152d418e344830299f718a431884ef1bda378c6f08dd71bd637643448cfa8177196431994e50576528c1ab94f90d961d3c2ec85a50b8210e4a85950d29460d5ca7f80ff0902418c12c804707420234081951129ea53f4a51835704b2011c1d0808d02065444a7a803d1c0e02ec8fd8119067a05d409294cb2692543aa88c6290bb608dc1b8936aaa1f05d409c813d035614fc71f550d804601c406154f58c5218c427794f51b69542e36986dd0aca18a431884ef1b32378c6f08de5297e33546f5550986ae528aa7cc65929ca1b2c3a785c529f1540ea698140a9f7102c3b154f98cb218cca729503057653ec365874f013253e2a83c051009a360aa7cc5d9089e0214a7c5505812e039aa81c6dd0bb253ec22784710116021422a86d30c5218cc36f831b2a06541416e922125e5541617a83730ad1540e1bb8568a9f7196436594e50e9e18a431886330dbe53ec12e85a109ea041c18d82dd01c20f140d05501835a3562a7dc6590d9653943a7863329f60aeaa7ece4529fa39ea831d06329fe11a42338e7aa93f1a24a4f4e079c0e38a411e8e189c0f092c1208e06a9ff390c73a8dad29fb06ac54b54fb8c5218c427a8103012e53e62d280c2a33f1a248cf54f78f6605328cfc4d3007a33ec6eb8e0702da467aa7acdb71b5a367c6ce86891b5233ee26985e719f553ce0418081075553c6044808b075553be73894ed8d12389a9f9c0fd27e53356269854b19a953ae0bd81dd03f9526603c94989b4b369429f8e4ca9d306040a354e7993e329ca4ac5f11959306e2a59494983317c46534c15983230542f88c1aa9cb1d343b6876f1529538e08f8144a9c3295c52d842d14c1537e5f28beb085a2f82a6ec79701a1536e3b785fca9b311d4a5e54d784c2180c04483aaa947176ca5154d5a3261fcaa69c02b01855346274844ea99f0da49f054cd82ce0532a65c053009e3712a64c0fd06054ebe36993aea98f036427a54c58bb6530e12d8222a983096c15c52eb8c9210b497554bf9bbe14fc6f254bd8bb210daa56c0790106043c08a92bea93f0b2417e526b896e11d421a4abf8da61b7c9354abb808a527a55bc6d30dbe176c1c5838d081208da54bcab7157e17c455d4a958bfa329c64f94ad1959206654a8a98886701bc40c8432952b2a5c2f88a94a977290451f85f1147952e603b80750c0152de6ba81a91b6152d6a4d8724a9671764a58c477086d52be6f38d7503524e6c6d854ad8be23a029f9c78527e552ae0c5808d04ba52a612c82b8a94f08dc1c654a5832a06448fd54a384b2088aa50ce6b1cf2153c6e7549f823e527604c91faa93702240438600a933020c088810b257d525e04b80c2a91711cca45528da51a053a3c3c7870ae9525623384d308824ca428247838f061ff48d754938c3e189c1785491903a212aa47c17f0aba52362388588a917095430149fb8bbe27eaa44c415086d))) (q (q (ReplayFast.packedGroup 6 0x109ca0d55518312044cab353f186f642bca2890ad08e63e640b2804f007a01b4012803127e2563404080ed0eee1e143d6878f2b2240bcaa48113020a3b0c8588f3f2aa20a0c110558d82ca013c01e806d003a00cc8d4959d0f66563491f559d831240bcac8c119216e06fc0a5558d831240bc23980ff01e242c479f84e92b13160422653f1a7e242caab5c4510a92053aa37d57102954fc6a2890ad1f32059408c803104460cf4ac6481581f642c2066c54f009e01b408c802b0f421e9c40d87ad247e1104aa180ed09a20334409c1b92b210dee1bd845910290dee7cc8165007a0dec859881322cf154485b481388fe013c0368119004a00740a787b3247e03b40468189205e03fc85886a52a6513de27b844486f700c4019959f28061ebc3d1816528520cf4111435782ca013c036802b08fa11e485890ad283e204c761406d86f63fc41ab90a5049a42e48b38473215e11fc859854f08f242b4209847d216201b40348119029e1ecc40e844109a642da8b3c11f06ae42941229079047200c48b38222a51b4b649f851b9831255228b3c357214a093485c83312371425611b86770c09211e0eb94328e33459c283437983ee07d40d495711d850d6ea66884703e90d5e0158025003a00c40198e1d1c3e0cdc1ab90790476091c84a90b906f20d6cacd92d90dc61c64a454821831655aa1adc35720f208ec84a8379048e42e41bd8ff100da01a408c8e1d1c3e42bc1ad87190e4604848598f990a9e4a3429f8815a8a242b21adc35720f2091c85c8239282a42bc859811906f63fc4034854f029e1ebc40a87a306ae41e412390b906b6514485684132b3a01b403494290a7e2082a28c0332aad0d6e1ab9079047642541bc824721720dec7f880690066387470f833d28a20d6cad0435786f63fc40348119006656241bc8709212a090485c95952166566c857854f029e1ebc3d1946f067a0d5cad0cf992852567eaab90aca8df08e4a37559d827e3e62acdc47308a1562670f8e1d025a00c411c9588ab33170c85a55978982030aacac18b0e4611fc2c4558da8521e843d6958b829e153485b437b8472387470f958d214a0ddc1bd90950476562c83c558dab1a08fc122909506d241e2ac9c10b0185563e085919aab1b563485c8241049a42541bb90a4ab1b0cf408e8f9900da01a411c81190056387470f958f286a1bd4ac68602ab23039479f558f823a049c363837b06c55636042847308fa11fc23c90af216242cc856853f027a1e9c40b842f094e12ac0618ec2ab1704a40189589869a088aac3c1bb2b0b04947f85583886a42b220ac41508da10d2ac0c0fb095602d2abfc7052a8d55f622d8440aaf707549c05579812203bc0695577a86a0582abac37d070a1b8aab9c7c103ed55c670e8e1f037206eca198f3ea76740bc0fa87bf0f5a4eca94cc0972ae129ce23084ab035229cc94c85a914e155c608180c2aadf1544220556d86ea0dac371491584b646a2488c91512220232ab5c261075555a604c88a0aa6f047ca9b540980a65022ab3c01d004a0232ab2c01b004602321acc12102810d361ac834d0dc5558e22d84d30a0934ae9398d2aa0d3050c8348120a61f014c209930eaac30d34111555f84c2180aaaec1bf2999556e1a9813e8137026c04e863aaab313640e180d2aaaf11e421b5483849e520a404c03d1011555601e817108ce2022527ca4f147a0f3455c555383ca4c2aaa8c091095602daaa7c17f2701553650b8a1d0b5e289aaa5c10323355526021810b0119551e33c8762897f0f9c25f5545883210e2170c4eb09da18ea16bc2d705c218ea409c457010a204c21784a70185550e2a7814caa8300d411b553f810e0224302553d88e64b4aa9dc035044554e61228394aa6f06140a04007903a48fc0038440aa6b0b6c11b802d01cd54ce23e8600aa630104231923e94230d6c09f4a0f944e28441fa8a0eaa5f0adc15e810d0185418683082d907150e5e0b98396aa5b05140a08357030a1c92a95c09f23f554a62f88a62aa4b52ec51c8a3b147a10b4731549daa1a5272a89c6332a49467e02a807105ea0c6a715c3f715c93686a898df31c560d146d04e318c5218c42778e0703d6386c71e8e351c62467c71d552781e2363205dc76d0175549615e95210575548e3448de2a9f30e8ca5148198a7e2062a72cd9902e23792a6dc1652767046c0a553498da61b7c0ef81db072133362f88ccca54353e473184611ce937be6f792a11c09361e1a293b299f71a9c2fe494182ea05b46d74809a47e1e9c09d42198206025c07140bba9ca18cc32c80bb04320af412b82ba84331964a7280bb01061b2c67d874e8177196436594e50e9e02ec10c807119f601cc01286590d96539431986df0bb60af4a8f82228433196436594e5017618cc36f85db2a320864040810d1011086632c94e50d961d3c10c863307be02344a08cfb8b4a4fb24a0c1630cb2539405d85d90d96086421b94db19f618cc1ef86df0bb60af4111833d06c6047c0c291fb013e299c4a08a431c9638fc6b48e451b0e11ac126804101ee01341ce4a43835a35e46b68d731aae11ac1269522928338ac0d68d6687bf011c02182bc8433536c67d80bb0cb21b2ca72874f0c661b7c2ed873700ee01fc04280890116115ca8c821907be202615e822327ee0d8a1efc6df0d960a0c15180991576) (ReplayFast.packedGroup 6 0x390608292f29c3f1ef445d4e1d805e00cc0ce484b8d9e0e2a1d9c3cb0765208608588178132466a40acf6722a213548a348138cb6466c263480988c2104c269956e8f53468c278406d8aba114200ed585003a00cc045806d0a9211440369167215d1e4609693fc8abf02442af413b81de3b0a036c06d02761744817455f81de02d2036d0b100da05942af406d80da157e08f8f9889c70a7431d442789a655f2036c03d009e01b4019842709c61ea491f90ad08d2555c85c44e3827640bc70e8e1f01f603d476188471e7d109e3d98119029d04ee027806d023200cc0b3811f1f3200f409d90b101fe157c97c437b8f66053a09dc11f1f32059c08c802b06f6138ca6687af0f4604ec213879121591ff61c780c28f530104230923e803b047c00e4791806649ac85a471788e202322afc45708c24f5200ec1250039147691f884b0af10d5e25d80c2819b06e40fe401d9fe200741ab90b3019a0464ac5401d803a42e41ab90b3019a1edc42690b70a9a11ac2bc4357819a007485c8f99007a01b408c9599205e0d5c85880ff08d2147409281a91fe23b0c02795712835147600e90b906ae42c42349599205e03347cc9585007a01b485b80ff009e06fc60e435786ae42bc238803329a256641ab90af019a007485c902f1e7e03c4ac3804d006600ac7cc84e308e201b485a851d08ca4fbc856451d807a30721abc3570b9642c2271c1a91d8642d425bc10f2a1d0dee0df90b686f31c4c386943486af01b400e90b9019a3e6401e9599205e03fca0487c3024a0de47f842bf837250ca0a9c4a7086903367cc816d02e246cc817401d9f320094066801d02da05c481788132165007606682bf06f641e47cc8025003a054c1ab90b308fe204c81784b7011a162407681030a923cfcac3925d111e561225bc025102605fc0c58ff1214a0d0c08c81390f421eb4a37902e86af054c06682bf1f32046401984b702761e9c40b8357094e4ecc8568463085e4eec85743579f320afc27180cd006612dca69806d023203b408795552161054e06682bf06f641e47cc803302a60d5c85984b78a7e42b485a84791c810d5e0368119096d054e1bd82bf0e3e3e6483c90a506be0d0c51d40cd819a1c447cc82bf09c63b0c1ab80cd0abe42cc0b88717023204ec3d386c700da00cc28e81530f222024aaa953108ba42c485690af089a181c28684348f23559c85980f701f603bc81790b11e7e05ec3c887a9215d1c5e036811908ae11f440a880882a715241ab82bf02323e64066855f216605c409d87a10f5a1474ab38153029e3fc228ec11902e204ec3d384e300da00cc07695552a6242c485686070a3a10d22afc4e300da0464012801d006611fc38b8437215a04947f8816502761e843d6855f011a16240768549101211848589551216e5574817455f82ca5672066cf991c3a387c066816502e205bc7f890b3214a157ca1a40cd9d860d5c15f8f990232009400e80330276033407680f701f603bc81790b11e7e11f4aa8808d216605ec41087a99fe21e843d694028f23009400e803309d250e422640cd9d860d5c15f81191f32138c1bd907900da00cc4048457019a129c3c884632b051e467cc837b20f20afc7618357019a129c271811900da202422b813b0f421eb401990b32b06115c0198e1d1c3e116423090af21625074aa89435205e56447f840cd89c60464036880908ae04ec3d487fd0f4e1e44012801d0066387470f80b50026024479f8125025a04ac7f886e3019a42cca0e90af08b642c4084808d031642949ebc3432a71033608c806d1012115c09d803d0066555406690b11043534485743579f3200cc1ab90b30a7e567a271c04f09c63fc21abc2bf06f641e47cc90b52b0a01b408c816506ae12de39190a50686509a1abc16502320d5c09c833d06862084852435788fe04643d087ad2b3a170c81785890a92557485b42bf86f63e6415f84b7216a04947f8941906ae00cc29f93d5886e42b29d9c4c12169204e23f91b8896f04d401e806d005600cc81781a91d8642d409293f11fe2013c1ab8e41215a12dc8588461247e1f141bc44b7821e12f49eb88a0857f0dec83c8f990056204c0928ff1057e40bc0d48ec3216a55c49d990b327e250942338463216242b425b93d4a84b0594027803d00da0464a0dd23f0f66052a9f8c0ed01fe4fb425e90b0a76740bcab8816502324eccace818b0f5e42943d1834302794ece0b2956701da4eca15fcf99102604947f8837b20f242d415f956727e250662e190b2a7e3044c85880ed02ca013c01e806d0232119c91f87a7027a0cf41a1941921490afe7cc837b024a3fc40b2907900da04640c390a50686509409e40cd88ba033215ac2b50c4e0afa409d58506af11fc859817108f242b423990af082611f48588457010a0464015854f06ae206c3d6957d2a86134426a881286f70decac251b3ab3242ca2afc55f2b29138e0198053215e0574acd44278a7e42cc2df90b486f73e64019837b215e11cca2890ad27e21184858842729a23cfa213c16508c642cc00e811908c242c485b84732aa240bca0d91a92b3a1ebc01580311c3a387c2138ec32366562427184e70c760a741105589803a46a423980332b11109e0488426a83706fc23090b100ce0594084810f1e7e3b0c0d48091084e1f040f944278352019c93987a3016a)) (q (ReplayFast.packedGroup 6 0x4f92341c42d0dda1754243864310d6209c43c91cb0d0612b29b7c6f526dd58d620491e0ac6705147cc5631900e0ed2b17c5310dc558b6335887aac5748b4af456298b26186c1da56278c360edab12c67d093a18eab11c0990349411e21b84c69f57411c0d48faaac4307640fe561f8f2206928cad58d2329587685a95d51db15346a6895e8ac37538c7d256198dfe2252b0bd48f09e10ee6294866704d21cb432195e92bfa1adc36083b8ac2b098c43c56138cf257ba1dcc72d10a6216444a88b10c320ee2b08c5290916164aafec4872bf9583e8398f2d03923f8aaf7c4932bdd583602380430569102e33d840b22bd582e28b84369993190c31f8cc8ac13142c24984caac0f1b0443c516d87de45b2b02d0e309563b32b01d4f3235558060588651052157fe0438081062557f68eb95e8a09b3ec476c81a920993f5e32888789e473c8c0e48fd69e4f3f740e48f26abf73c847ea81c9209d57e60d7904cabef094c1d555f59e523f7c0e4906eaa1f3c7c80081c31e113c7e0df81bb1e9d3c1e78390411fa6072478f4f07aa1e3fe40e18f06abe73dbc7c681c91ded4cce1f09332abe314a42d89254abdf142c27a55ed8cf2488aaf5c62f24455766376842d2bb257a629495e2abcf4e3cadd55e590d6209c9724ea9835606b475455e3890e164aaf0c09b01853a6e0d581ad1d35577eaac819eabbb54bc04c82bcabb70f94918486390c61a32aecd4490bc9575e2499232abab043406455d38c3e18b42624417882e10e2ae8c6571745573e333868cab9b3d3482681bb1ffd572e1fe916ca40700bc90155c980de20e428255c781623b1aae2c0852b8702240fe55c184a608daadfc10f102d20d641a8886ab7b05fc0b055bb822207f2ac3d5870b3956e60538099099556de8738fa50a7e4382adac5290b2534fe15d929926d534f602b805503d134d669f8d010b5234d2698cd3d1a6216a467e48a58e6a1b8c3c8819b114956ce176924b05e956c62c4817f03160e1aad7d1750c5e457aad6c08704a605041b255ab90ea17b2ad4c3330a62066c29b88b3046a00daad3d0cd1f3614fc86055a586124792ad1c6fd1a195686329867509264aec277954b29121322919c67d2465209624986532576552c265461d890e187443c88b110aa2092428cfb70a5e16ac428551faaaa461aa37c5a528dd461e196951f023e461c9e78362aa3f0cb4a228221010e0964a8f532f84e24cbaacfc17d02c1567606c84f0ab3304740b0559584ee08d410545e38c8e1b9c2f15591894600daac6c53709421672ac5c49723d95626329849724da561e36e863aa333146c8cc55858cea13d2ac1c6552afb09cc15b4d1b8dce346aab8c265258d55be2988896aac309cc8ba475984de195431d45958b661d6c3ac86150c261ae42ca52298caa12749144e1f8ce216ec0678e1f0eb95566298926ca8fb196ca3e93d3057555560168031033d513617c8265289a0a42aa8c099018d4c8e1eb826505f245dc96387e58fca22ba290d32323cd147e28f8520a4a750f4929937687670c841d94eb583723ad29c3c735270d493e39a924e90fb1ca443e41a78c6a069a003c45d000d4c3e22c930ea33f01d48cf547584fe51d2a8cc6212a31509e0b79426a74f195c9d353c982ea4f2296dc73525b54b7602d92dca88f02049fb443188ba10c29f7c45d27dd4cf6374933ca87301eca1c54178cde511a9eec261282d184630893dca4931bb492452bf8c424afaa9ac0f52ab1425612a90949b0f08ec6c3549d80865272a1bc1072a6910be22e842ea85305aca1453ab848a50da1e4c3c927554e8e1eb93a2aa2711cc22750ad87c642b2a6ec2592ac14d8e3829362a9331884a4c54ad8c4252b2a03c6212a254f961d19406913b19ac44e53c781de4f929d8c25727614f0e07a93c6a6cf04049e14b7b8c822dea447c64126cd17ae37d85ea911b0594447487f8df6223216cc25105b1219e022887e8fd30974433430181e60c04a6e87e8a8a3040ca28554b812e552aaa1c18127ed52262369488aa0b040ca825539881a518a98dc46d26354b5623792d4a38711b48e151bb808e46eaa98c67d01c20bd243ec5d710fa48520d3c791014e069aa87c1bb037e3d2a8b3c40122e90cc619891669f3f06a47cf536d86124db2a69c8b1115e1cf2a68c807076d521e8c8875ca4bf097492f457784be181a218c16b0826153c21894870aed28460c18a10a923043c064546f8cae1d3a508ca1106b1514604b93e3288719f407153cb8cfa4c2a1bdc54b06f652442ba437b8a96134c220400780a6153c9e5800700060deaa12c08b010a0c6aa0ec04f02d61e12051c27b05d2028aa0dc4d90392035aa0cc6750d5a500e31284f4a7fb15fc2b353f18caa1ab29f7c54b0af14f560868816a777041c98553b38c5e18e427c44bd821e12f49f653398d02148a92ec61f0c5e0ada8f8c10901cd46ce05380a50c750d5e0878356a2cf0cbc01b51518cea124c329863aa28f066401b4d278e6a4ce2679c2d7020e4602674c48509592d268f8868e9687176436e86d30aca2c9e237844e85e70bcc5a18b270b522d22179c2f319d216c469342f38b6e16b467942eb85e618bc17542d38cce0b4a85cc5d70cc221ea856d1bf0dee189c3a7481390261312852c17b02c214e42ce5079915621ac2f24e1f9c3e07427b3c63f2885) (q (ReplayFast.packedGroup 6 0x5d0eaf491cd25d15d0634e863a8fff19c413483f507a61ffcb61573f80a60144b66573d820a038aa43c5ab290e220ab94c48b2e512f16332866717895cee36686c70b3a18b43b14d498be23522142c28509615ce68b2944926c15cde33c84eea5e3027c97857358cc616e437e8754ae6713bcb98c47108a15cbe04f819ca5cf1c0439246b98c9a1ae435792e725015cb6088831cae5716ec91557298cde2142b93c66310a15c9624e9702ae471bf491b57218e061c92b8fc0e12466465c2878450ac2b1de499a52938b564a4a8eec209071922168ef92e88adb057c384867d01c210240f4961523ba08d4119971f277215b42b480a508921b84178888507155c7e0c4808d08e211ec27851dd881247749109531089609ec9f3561581c219f408981112c295c7620a856cae3700b401881a4a82314c49715269847649a23ecc7b10fb25042b8cc09101a15c5e15393d4ae2b1b8c3c885970349497e23b804900aa041c92f5713821a0c72b88c6530a321ab21bdc45d06f55c3e33293d0a67f09e499f570d8a5e16a492a570b8bc64a4499a570986120ae2b83c48710f116561fb8594ad871ba4b6155f9835257e2b12c7332c495c162889584a83703d4a0d543980e650e2b78c6fd2de14d863769360ad9b1becb6656978ca65a5a8e5c6ed239533263208cc89a371bb468d537b8c964deaa6ec20729b950ae028942a948705cc5214bd78106181a5e5cbcb17ae10fc5e152b5a56a41baa1ec85310b222544588619076d143628684ee8c17182ca1e570181125c02b81c0e1232d22062428880ae030204291539782364e5ab74c5a10a625ba43a756ff8cc61a2a7ebc66f1fad4d6e33a935aadfb140426f56fb83563de2b2cc64d2cb15be631684ccade71cb4338826910f133a639682670c8a21e2362c72f19d11b0eb7985af0d89165636191730b295bde33b82eeadeb16d464156f38cde16bc3ae56f18cde16d43ae56ef84de0bba152ce1d089d0a5614a82a50c75345617c8d14949716d452556ed819e16ec7a956eb84ca0be4b0052b987a64ae4b614ce98cfa33a2a8fc6f72a3d5ba63638568adcf190439c5445865a0d9c08f9444adcb04dc7e556e388961082b57c4970b464f6cb5755ab80620672421d5ab10853f5e2428fd6adc3220c8c8d1911f6d5b7e3318fb6adbb46cc0d256db878e0ed2ad0c50d2b41581e1e782670c8a581aac9c0992b255abe32b96aea9ab0c841338215076e53541a553db8d9a1672995c3f50ce209a49ed517f87ee45fc2dc932aadb314c49ce565781c219f4b0ad2330c720bc2246d6150c5a47aa244c673090a21ea1d7c48b2cad0ca631782ba864f195415c40198cd2175c1fa8875075e0ca41938879091a122426d80192d9a21fc3eb824104555b5e454883d0a855b5607b81f4ab235634ac8859cada7572ca1883eeada319bc2dd8754ad9f195415d562d8bae58b2b66c6690bd95b2e0e2924ca68f48243bc93472b695b26ae5947f046d5b1e0678efead8b22b492056c387a61cf2b60c49723d5534e1e694d2ad7f0c843c4943ca86f0944a1b56bd820a039218bc251062d4f9e19a93e6ad77511c9f656b98a621ccc3a3935c869f0d3c37156b788ea13bab5ac08508695ace023804506cd58563828762ab3305e4acc487d8cd221f2972c82710d61754324961525c934fe1378655061234fab58c5af25555abe2d1874ead5b19d428686ac87631ca41d856ab8b564cb2b54c0e125755a9e33891e6ad4b198c3208520a35b1ccc33b91ac9f2b1d347ca56a383d20384b4e46c5a3224952308d1ff0bd90ec630886c5112a22c445b83b08c23186430856a183d2027c07354d3a9a62242b4fc5b326591d6633b8758ad3b15a42b38533089d58fe2b485670db61b7429a853300b658fab4dc19b033247eab4cd22d2c2157c697395f0acf71434b3d48258a1a2092b1fd63f0c755a5e286969589261322b49c40d22bd5a461f29560a5ef4bdc0a64a1186c228441b3561fa366587ab47c40d23c14da6227856699d3196405d9368978311dc21d4881910233a256fcadf2a722f02b46c7052a3719eca8d52498a524922b45c15f03d156cead98235240d4b3613c867706124b34953873307fa0bb40cd8199046a47ec9038758ad13080c15c56878a32194c2cf9685892e132ab41c5d70cd6122c43c56818e1249c2b3fc6db0dba4542b3ec6d306660ffc0c9927b031e47eab3dc4930cea194c27792bb291259ec26452db8e124b6ab3dc0bd017e038ab3cc17d248959de76c82892111582e265960b099959d62049496ace711ac28e5607ac0e0edab38c59f232959be37487270a4e5862b36c5ef2cc959ae3449124acd315fc380929caccf502ca1f56658e061bd41d18724a6fb4df40da54418d9a5102b31c4690f0959862168ce8acbf04dc4a24e538b2e516a6d2cda51ca55976231851cabaf142caeb565b8d9e1b5c3925659890a21e2b2bc67310f159568c9922d0a5258a2b29c6390571594611587db8fb61ecab27c08b046d593621e85ecac9729e4aac8aa6ac93080c1c65647840608dab22c70528bd590eb2185c90b8a419ab21d1550ba241baad7c4012b5d459e1399166906b227441a868cac33175cb0c564182420512acac3352b2958fe13d8277006d58f627e8ce8ac771e440ce5639893a48ca431c6ed0c86218c8e55637846a) (ReplayFast.packedGroup 6 0x4b14ae0877e8e371c6c2b44cd1a7ce460a60fc6c70d9a485a5ffd1551ed213548a54bf78a1613c218cc5310631282e3828531242d25ce24e9772922b01cc03b858888f711c423d84ee8a8f0f64bb5452d808e2452295d787186214b42a38cb1032e14aa2a3c5471aaa281c50591a11a8e2b0c1428c1f1a3204dcaac85a119a25634216843929c63efa2a3c5470b7632bc29892e318d9151e0cb8b048a5b30c4bc38cb10a5a151c2dd8bf707e207144ba95590e1214c490b8199033647ecb6c828526aa564401b8c7b17fe55841e38bef18b625dc5328973015632725ffc2850dca55645bd8739115a1eec9c2844b15162ffc1ec8cd6a70b17045545355850a1b94a3f83c70e7a22b43dd8a6518f606c409b8bee99af335c9c28a8a97ef14c4384921717ee0a1469385d90bb606640cd8975006d485e02b805b0add2fdeaac854926aa592c5fb8ccb242e49029aad3550c9a486465251a1ad365b622a3d785160914b6bc29787196214ae64485b91609083e10785b90b6a2c82107cb3d0b76338a057c59f0a16131a055c1372eb622b43dd81b5015602bc0d888a9107a22ac43586e90c9a10b4b479361263e151c123846b041e14ac296817523415e2632d8ba2a8bb47ec39982850dc614dca2e80369df304dc77c57878ece32b2bc2c1971861387e1fc8e1e92bb256c4ae808c8193030c064865501351c5e02d8716af0719643a75341879e4d02bc0d0fb1f6214fc885577f87a2099c1fa977d8ce21ababbdc50f0ba55de632783db0e7545c61e99170aeef0e240f1838caeeb06a476857738cf213e2bb8c52f24a95dbe90a91ff0bd55db623784508ebb1bf42dc875c8763149c37e83b0a6870f2c9a153d98b621642829c107063512c613484b08d5f414c35786b527b11abe8f386af20a55dae320873aaed31924373873aaecf1904929576584b60882992d32522ed128625084208b1b14bc2d586fd0b195d7e378813706955d6e3269310aea7026401b520787c2481ab17c7332c5d20aeb66882b09c15d3604f81e894230a145085207850a0cb4b599206ab5b093cad65747892e14eab2ac3d32ca91436249850cae8b014493457098d165854444536d8caa4db2b82c6530a32596624b859f0989341668291caac530f4c535533d87e64b82903d20726654c9e2d497469c83075c7204fab83de02bc0d94ed39f563b4a98ec94912561ffc46352e5878e4ab2928c42d25d24c7499e523da45a56d2682d29125d12cae6828b2b0b562ca2682c5b30b7234128d6c2450bc5427e91693269faf49346544ee7889613ba554c6cd0d8e15924bfd23d072920de24e97048deb44840e08f688d93493465345fb8dfa2aa2259d1df0eb512c61f983b4850b1bd4bad828519690d362d89758850b0a1425884b3069a1bd4ad08c6e89675d34b149745262e5d4a258c2852ebe5d14ba98647069a1bd436584b118de17ec1f8933318660fd45d491ad096517ee37a84b118de5d14ba986472de2322caac84b3a41a3252258c6f52e8a5d4c323834d0dca1b2c36486752862484c5338ba918660fd49704355a16a3d34164909e850b1bd463e97452ea60d5437a8c5d2ea60d34ba286f5050a12cc4359361041a10b441386470e4e17546378b750cde121432a9659096217ec13180a92e122ea2259c86b2e8a472c2f797530fce191c393834d0dea1b2c33a851116ea19549f882f706122ea42fd8483096517ee33885d51fae4b92259c671236a13d461980cb07ea4e92142d75325d222b43dd886b2e8a4d848e58247007e10b441386470e4e0d3434085d50dea1b34142976324a217ec28886750d0212ca2fdc82710f212b4258866908d203ec2fd88370a0d12ce4bf82830906121c64a877b14ce55442e084ef07b602c4a4481b309664f247735251ae8a5d4c323842d10d64d842ea8727050a49427ebc3e12de630ca142c827090a0a147eb57638c360a12bb0c10d27d95d7e45a87792e8a4cd4ba94b238b5e2c8a275c63909d60bd2440c42d11010ebe13483aeaebb10b4804575b8ed20d32bacd2ff255559eeb3d95a0aeaf09cc1f091d4ae9714a42168544ae931b34363856ead571444b1c4843829208a442185548def0f4c29086bb26310d361a687510dea1bdc3b956298dea32528fbc63f085a47dc97455f18dfa5aaa674c5d507a233a445592aca4a31bd463744058cc61d6a1a6c6f5069a31bcaf8974b2e925d4cba286f50d961b1caa386792bde032c1f88cad18fa14a499a88ab11461f9c916919324a230cc909840516ea2ea413282f905a549469289628abe31bd4bab8c94869b0d3437a95f1160d5d5eba5974d8d9a49b2ba3c52928c957c6ba297530c8e5d2c37a86e52e9a57c4ba357558be22272ba3c6cd2e8d5d4e37a86f719655d2e37b86f52e9632caba8c5f122695d2eba5974cae9f509408a8522ae9b1bd463e51f7a3ee58f2ba5d74b2e8a1bd499a88ab10d6317460c91caae971bd465657498dea32d2b47d1cb25221cea1a6c6f5196a1b1ca8d86f5195a2ea41a6953918dd49461e98a66869b1bd41a68ca686ab22ac99a434d8cca5d1431f86f70dea32cc36786cd0d961b2436385f12c2a21c4444889d0d1a322c17b82f9081a457c928968f16ea18bc1aa834d056d5d1e9368c94ae8b1bd464f524fac7217143bd460788e6096c30352078786493caee821b240d))))) (q (q (q (ReplayFast.packedGroup 6 0x40423082b705720f1c0548a6b07d659f458581b71bb638ec0e283bb1c5906de65185e3131e0d0c4458173036d218604280830c0111e62c284790eda17f223cc5850bde32c436f85db0d9611e4bb28cb7111e328c5bc86e7156e108c2f08861115245dc9568bf5078e0d8255bccab0cc2328c31886211902341463084c509f65c22521c5d92aad11e665b8cb10b0a160c65585fd0e3a17bc36986dd0c4219046518479190234146308ba3106a31cc2b28c8f087e39a223cc6e70bde18cc310842308f21784300886104b622a497282b69117328c4c591ad073520d62ec95128b0716142fe85ef196218a431882f704be4964a8f808508fa11cc18e84f301761b742c1888b1a8a352c67c8cf51a5a190441a488b9116354467e86e72e1d222e31f86610d1a222c44491db0ef24cd4681889d1a6d229e6518cab196e1e0e33086e727a1161665888a70b0a380c6518abf1c0a290c7408e3d048a17643a685a50b92392c21c833f0f05290e6588e03156e229c2c2935f19462afc71e86df0bb21b2c18a8cdb26aa1d342d285c906c2572c72584392baa37b49d48a432a494d566588e0326a94d7e7018cb10b824d566518abf1d01380e658876d0b09353e65185f1195534c65d682f916f1336ea778314957f17c46a745858ee61b4c31486310dbe1b6431086cb0e4a4d542c285c10b964b74a5e84ef098a328c65b8c7318c247dc6404ab7914e32c436986290c621b7436f86d90c421b2c55b872526aa16142e085cb25ba1674a5e84ef098a2afc17b8cdb1d06380c73085df1945336e698866119b6328c6308d138be2218a66dcd0f19b616a46894abf81761b4c3658ab70e4a172c31086310b82161431486df26aa1b6496e84ef0dba16744538abf0c660adc15c804315760d9473f82f32cfa0faa55bc0bb0ee5229e36986df156e0da41c68125008e2afc8fd8099008e2afc8fd85db156e08941b482232a42229ca0353558da61b2c2bf8724914f1b7c36983890776027cbbb88a708212ade0238abf0da61b7c2ed86cb26be2adc1b1946104ae088405d935502f2548c183808d2cea1b4c36595990ee615f439255238da61b7c2ed823707125ddc208551f820e53bc18d53558da618cc36f86210bb64d52a77c6d30dbe0b7416d8388a8c31b7c3658ab706c6502c9f080592376093ca8c4783994632ac4c7898b190217c471e8e291bda398c0b980fd08561e0aa1bc6d30dba173c2b254038bb60a849eec25704412ade55b8cb4a73b53bc74053879bda548c6ec53858be23a0a55bc6d30d961c9431486310dba18cc36f86d90b82172c2c2857f25ba16742778e7f05e65ddc8dd824f05422adc90881e126fb0e04178535f8da61b7c9af83e123760eec1c4535f8d964d4408f80472cfa1b4ca9686210d961dcc05d874f0b42547a9aad06127c14d1e8dd93e083bb07f41c481dd07194b1631886210bb211d4912c4cb0871468672b81c11b2a460e092952a8abb157427748a78c5218cc11982ee8feb597c469477f850a5acc9af471b8cee4b3a1a4c34912b659f496283ff0efe094c384815f0e6a5b241df871b07c60eac0c581870fea07a42b3874b05c11fd604487f48e370d2438d8cb28feb062cb4e471b8fea1c6c96283ff0efe094cb6483c70692065c3848c9518fa32d439e922511465a6463747f5869232cc3748c7c8e37229c8c192c507fe1dfc12996c9078e0d244ad82290e120ccc93d819702be32b46598c950c825dac455920d10ea31bcb6687f50b0210f42be871b0119229e8c186fb07fe1dfc96282532d920efc1a4895b2cfa065c39a8c7d19663254453974318de454462e51838692329a7cac6412419355692691ff2d991fd6b66843d0acd1bce2f893b686931fd413983ff02be50fc39a895b2cfa1c2419992b120d25a4437983c706921dfc9628253045249ec0cb877127fa1c7c21e8d5514b631fc5f28c791f2a49026aac43d2306355451b8a6914c61bc49a388712d99460e64b8c910dd21cf47cad4612d993556a44843d1aaa2fcc6578ca9194204dc2f88fcf1f9a16bc2e485a718e207a432d82e09aab1ba439e93472e86228c4568871245a1eecb6695b517da316424181370cb646649be4d19815206d23fac76d0fe927ce5d082f916dd1fd637983ff02be50fc1f746f38fea47521a4c76712b659f41ff877f06661c2493d92c506925a443799387273a14cc29a8193006e08d43a6871f0ed60c544f98bad195632c465182f90be2434a4f9c34907fe5a443b38b7886930d243b38cb686931d9c1a449ef806a113a3fad2c507fe1dfc12983bf2d911c6e06c959d022607a2336c61f28050d261ff877f02be50fc3848bf519020d24366871a86930ccc1ff8197193214a44f786eb12b659f43bf8393258a08a4384927b02be4e742998535032600dc5358235026e2eb4655866d24824d1c4548871107a1fd42a183490ae21aecb26856693df0f1c1eb956116f1256e66b95cb078e057cb4692c50452065c68c895b13e627ac4fa89bd0dd21cf445588752d9a10f49fe89ee92b734640af83ff19ae5a3403f877f258a1c246aa968b01c20ba4a1b96a30e421dcc9ee971112b5355668c8043009217442e484c712b7256c4c2974312a5351e1f795ca9a33231c66b95cb07c624cc1ff969119ae572c48c895b008a011c09b8f95042a25b266bc3ff003e) (ReplayFast.packedGroup 6 0xbfc028822f24e600f40b69499035237e411d87850f8607cc0e08e4d03ce0dcc6e14585ae2e176c9d88df902f2383c11587cd1c7e0c4e6c3828327a9047611587cd02f2383c17f87a300aa1ed46fc85851bbe05b408e8043012e47ec08c80c11c7e0d140d58138823b00f40bc8e0f04561f3417f87b51bf208ec11780510b0a377c0b687850f8607fc6b681a90f5e38fc08e82830176085c19e83eb0776393473081c503e504766fc823b020e097418982c102391ed602a825d0456176c02394a304424ec41a8833d050635b471f81af1a5605948c18dc28b0b05e42c247af851a361a391c1872b7516160c393492b750bfe72d85db020203d407d8e211b1235b406093b1290238fc6fc82831b0d05e61178e5b04a648440bc810101ea388416d8d88845f115c117417985fe0ddc6e1811b02ca05e401e87dd25f10bfe129921105820dc472683771b86176c2c287b50f661fc43cd82ff1c420b6c6c481c72e32035c6b684d109aa4ec472c8df9106a091c73142ff84a6484416085db0486092c6fc8e6329f208842fe82830d020bfa115c7af045616161bb83711b863934a6d81cb1cc108be72d846725423974391955e845b1a0434485851cc508ae70780510fae00f436986290c42176c8d6805706e605f43b181b72512398ca8f8241045a179c72c822f045607fc6fc804729f2528c12c822106a202ec3b98ab70a3e11c472d86ad1cba4ec40b88d6d01f61e02117ce4d05820b3c1638d891c42041c0f0930a845b3934117822d058e0fd40ff8e21185e37e4a9093331b7d4a267308e4d0da618a470786310dba18cc38f919d2abe33ec72d847308fe38841768e5909de159472e82c70a96134c5de51ad8f5e370c0b2811b029e1f7673087db8a9217642a685511cba5cc472c41e783ce36243eac10705bb0b74aa941e7839239820eec05104821e020bcc051009e383c1bb8dc2828708a40a1811107261b4c36f81dc82870e4ca8b4005800a05cc0bb94ed1bbd00161c98229000a4f8208ec05102f100168d687d5008a08fc0288057023a47ec04781e7000a377c0a181799bf2540c0ff87dc8287176c9d88d6d00764a24a4c400583ce1f540bc81110286174400241e784521b7c369839307121f540bc80ed03ce377c2e88e5b07261b7c2ed86cb0fb60cf400280fb01ea35b46c493b101820d828d6c4570d4e398c95085cb23591f561c987f70fa9079e07880f71b1235b40f382dd012e03b4071552588ae547c3538e62aa3f115c8d6845f28c301b472c47f78dbe1b2ca0183632a411f566d3816f047e37e40ff834304561f543fb83948fb708fca908df903fe08ac3ea87f70fb6377ca30951f1b4e548e0b78394aa3f1f84a908df90fb6377ca30823f03fe08ac3ea87f71b8605a41ca54618686050c0c08da68fb7396c07f81731bf207fca81823f00a208ac3ea877708ae1a9c9504143867a54846fc83431b4e07fc08881fd0fc2050c0dc8dc3023205a4a3087db029553b62e78e5c800b396c11f805107321fdc3fd87d5045600140ff923f1bf24a8422d804704ae46a472c5481812e5202a5fc393045205249f040c1812e0302353c25f0d4e1802a4cd4031b7e38fc14181ad0165518611f822aa6fb18a4319937d111d50de07880fd1b094f2626a93c8a4c338ec02c86290c66100c9308e3aa7bb021c0fe53d9808a176c2ec809f023e00da9afc1a91abd4d569aa83d90796313a9aacac9079a2952976cd311961476e8ed8de0a5cb4b9423584691cdd4b969768e7aa4d7176493551db9bae179c6f650798c8e1b9c83c9334a35b11942358e5ca34335b46b9853f1ab12ade310863307be18a4046831127e22adc15b5189a97e366271dc18f032647ea712cc372c5232da6a7c6ed1a9d160e2c18e249c0711fc7014e2da8161982701c25f0c0536fe2ed93dc9aa335a471f84ab1c85353e323968e924f4a9c4934d4b9aba37641448dd49a8b08841a882ba9a6f0b246eb4d2d84aa08da67cc251242133d60888cdb82f607540fe4ba389164f6255fc6d30d961a943924ab7808e18cc31082bb043a043c04648a785720fb2445c4bb086901b62ec806c90e305ec0fe41b7996a1dc40db46618da61b7c2ed838b05b24f822f1c6610cca33f2280ce651cb212ac6b741b7836e14041d18cb48a0332c46a7898b131e26444c68ca3036e1b74a518bf50bc602ec65b87730e3e1c847028e7b042621c444b8b0b1116140495b94ad25da229a280cd4f0a0211bc73a488b8da61b74a1b856b1bda0dcc8d045019a9e39ec2338549194618fc4c5898f08da112455b8c730b9214046f681750a3921c66a78e7b195619846518c8f0dfe222c2f4961510e1222e4458c8e914f1b4c36f86d90d96021407694991bda05d428e854925ba39b4445c54b1d05178e5fa94a31a9e328c5bc82151c0a161638f85fc8b07367c29f8e2088f353b474041b78b0a160c2fe85ef19621c7423c876d114e17242e281b7157e03f42f786df0d96328c655898f131632dc5fa863f0dce198499a9189115621ac43485e30bc21a2c1218461111638dc71d81750a3a502c2a68dbe9117263c0b9888a957f378c6ed8de50202119c1248177131e262c1cd41b78b9217bc19e94c5036d223e12a9210836f0cf43198621194626346558cb70c7e1b9c3309335115622b443588690f764dec2f0868b16f2)) (q (ReplayFast.packedGroup 6 0xcf41a88d99296637940b88de702f2130494c4179807a377414184690c6618846ae82bb01f606bc69581dd02f2375a11dc005047613448e194bd08ea04e2279c23d05160b24a29430181220c0211dc23b0fb60014a6c85d9000a555c06586290c625224279886f1cd91f6e11d80cb000a18a4318843d0fb6290ca6c84f31cea21be5448a870be22a2c3b88a8c8fbb044c0fe46a98d5249623edc43d0476032c314863109f613cc3ed8005296610f42ec886f2aae1f72437cde5087a1b4c36e8db90ad6153c54147dd95121b4c36591db151a0ddc39247db8c6210f431480cb09f613cc11d80050b9252cc73f843d0da61b7473b85650a962a0a3ebce770a9e372a3e8c5270a891e9e09c8c648f1f0224a5e45e18bb211d4445423b819600143148631045e08ec2f0809906ae13d48e181390da6178417f86dd000a18a431880cb01320d5c27a91c30ade4f04024878f000a470ca5983968f4339fc73485511b951e3e3148631019613d436989a31b6239fc7388dcb0392223458d87b303b238ec3cd87631caa30eca0d83f5036d178600285e1258a52f22f0c0cb000a18a4318926b09ea470c2f08139827239cc26a8e6a8bc30014a5991c30dba1b4c2b2839518ca0e5ea5083970a9615346e243979cce15446e4439582f655ea11dc22f009a032c00286d30c5218c436e8deb1b3200f411d84f51bc6470c07a84d91bc2417c6f394b31bca15940b8854b19be33849e08d5d035e37743a68ce70c8e1b9c99a88ab10d617842f885f324c50bfe02b8125002908ee9358de6845f00140f3c11f297a050e04481408273136426e8e6480db11c403640059cbe04e400285c51cb500160028e60823b1b4c36e805700b615aa035c05527b1009e2ec976c800b03fc0028da7023e54dc72e8175004e07d43e187f900d60cf41cb93f91c5d01ae00281451b4d009e0028da7008a06fc0e18dc31b12002e02b9182800b0474717816f0016009c710806b1ada0bfc0f38ddf01fa39840028e4d038a25fc0fa4005801600140f38ddf035638fc0138e2101fa0474717806b1ada05bc0a1886f023204947308dc3037e1f6c1ad4143804e38840f38ddf01fa0474717816f0372078c0fa8dc31cc21efc08d87db0f5a5572035c00b00d6001209cc5c91bbd009e0058005004e35b4035c1a90475009e08e806b004e19840a185d11cb501ae00580051bbe06acb8b8e3e804f009c08e8e2f025e1fdc6fc8343001605bc01e86612a4a0e72013c051009a08ba005c11d1c5e04bc12482451c421fdc6fc4005800a396c08e8e2f02de002c6e1811b00d635b417f8139004e04043308e2085ff047471785db067a0d0c1a08df91c7e0ab4112406b8016370c08d80051cb60474717816f01f6009c09c833d0686533c6fc40278236013c72d811d1c5e05bc01e85d90f421e9c3d6923f08ae116cab58e5880170474717816f004e1fec0058df906860e6200ac5db0bb2010cba9400b800a396c0a1803d00d60474717816f00163624026878124e6009c3d38057025e18a431986210bb6176402387f71c42005419e81390232003c01b80991ada02cc14197652376398c3568e0f05de1a241648a32802b047409787f71c420134717816f007a176c1b494c5044a383c7318283293d002e02b800b1bf2011c8c1400b804e1e9c17f8e21000a396c0a1806b00ae0474717816f007a0d0c09c800b002a460c3c080430f9a35b4144821685ff04740f094ef2775050e08e8e2f01da040407a80fb01fe38846c48d6d1bbe050c04b81db1c1e0b6c0714027800a396c3e88027020203d417f8e21045f3624707822b84a205e616d9210804f00f40028e5b00d60474717816f247e0144707800b023a38bc01383691bf20d0c461406b88ae119c22d94611cb9009e19e9426800b08ac08e8e2f02de04bc00280fd01ee03c47108d6d1b121fdc021971700aa460c6d08e611b861f6c0df9396800b0474717806b0bb6001419e8343068237e471f8047004e08941b482ad0506383c6b681790166023c8fd8125297e370a0bcc78f0f261fc46c3406b847209341248e631c421aa4a994005823a38bc0b787d703e208bc72681b90bb61f743c787ed072a01ac16c8e0f000a0b049dd8d8903863982035c11d025e1b7c36583651bf238bc0b78e2102f201acadf8d6c80d700f414480b31a56245c008806b0f0105e6319862102f20ae21cac11d025e176c3fb8e21072a08941b48283295a383c17d82c105924c2c6c44395823a04bc717816f007a1b7c2ed86cb06c60e54a1387fb0232002c007811b247e21bc6e1951f1ada398c05982832ec91f7608e87dd1c5d1f5e08e8e2f0f861f143f787d71bf2361c19e8ab69b0f0474717812f0fee3884124816f007a176c2ec94c5044a0da41118e630506383c045940905f63964164844f09d2362255bc11d1c5e04bc3eb8df90fee388412487c30fbb1fe4a9147d78f861fe40b793d6845f0714730422d89a21102115c5d11bbd05e625e8e5e823b04742e28e5e823b047471081791c1e00f4028822b0f9a0bfc11e81e71bbe05b472d822f0fae39343ee82c91b120b0411687851066079498184d10a0d1f7672d822d045e4c023ebc23d00a20b1c11693008f6b042c3d7c1872c41161608291aa823b047411dcddf03cf172472f411d823a36242c28d6d012208ac3e681791c1e) (q (ReplayFast.packedGroup 6 0x3bc07d80010bb2009cacd8dc71b1a39bc73a8e730a9a01ac6d6853f1465002e0028d5d001635bc0328d7101ea03046ab40658b9a0192060c00b1ade00146ae85cf0002108c6bb8d5b0da61b742ec8d730ad21534acd8d7900d646845194065a75e009a005cd5b0da61b7421e80651aee15bc2a88d590236000420980051aba03040dc814d09a6002c6b840c1800a35742e785510002104c031806701da108c8d08d73165215d40e488451aae206c11692f280cb01946b880f500d6355a032c0051aba002e2e38d74800b019c07b80f1000a01949d68d57037a08ac6bc8d6103ee35bc2f3800b1ab600040fb8d6f082601ac6ac8d77037e154427b888c801703dc0328005275a06f46bc80f11aae08ac6b081f71ade179c0058001008e27dc2ef8d5e80cb001407f81dd0752030402a822b1c86385403285db276237fc55d83131b59019607f81dd0bb600149d88dff075208ac70a81ff00aa010c04b91fb0232018c03280ed0f960bfca108dc6829b018c033814c83bb03c40ee85c51b2107de27481e683bb12f402a82ff0086025c8fd811903ee372c73f81bf03b907de36982ff000a1b7c04b822b249607941c841e78bb22c9a0dec47d0d5105360de814c829759440a541dd8292018c033800109a213a43d08e69029a104c0dec7b3103a1102002c0fd01fe50dc4bf8e23012e12dc7134001800a52cc00285d92aae00020bccd71035236b2000c00503ba17649d0800080d3176c70393b11bdd0006000822f048207dc0f3817900d205e40fb8001045e091c0f382390496157c2b5806506ee06f22b5d4ff28064d7c6cd455f8c6618842ed8df11a8a528a0dec5db046e0b041b881790456157c6cd8d5f1bee36ec6c081bd2e324614a6d455f8bb60884a0194f926da2a5a034c55f00d2019411c85db1b3a381c6b08def1b7a06a4a518221067a0a0c69587c103e606ec0de8d830faa38322afc06900ca08e42ed83771b3a35846f794a304420cf414181a90abd08be0fb800100d2019411c81e703ba05e42ed8db7045e528c110833d06a20a0c72581ab0ad635e42afcd2b2ae508be0328179000a37bc3c78e0506e20b0412183771cae38a46e981bd0456536c6ca87b30f365c649e08d7883ef4fe40f340b59cf6091c700400183ce4fe400085e11cce05e400281dd24d639bc07f8e7b0bb225046d7803d28121f0c21c84c1016a35ca000c0050bb221bc00281dd24d605e42f981dd000a49ac97281e70bc200040fb822f27f236a2117d26b27f236b42698db483ef0774002926b25ca079c2f085f902f205d42ec803d00de1e1441c87c3016a4e84002926b1ae235bcab18d76816b05e40d481f6800317e40bc81750726001493580490bb252f421c8077011213049d6822f0f0201bc93988390a0a39946b887d7035202d42af80011b1a153c8c18dc6845f00f401f803b045e35622fcc8c306ee532a2f9c0ed07524eb404b95968ad700149e081dc83cf00140ee85d90f1a079c2b593a11af115ae00281dd0f1a079c36986cb0e4a05e4439926b25ca176421c9489094e13046b78d731ae2014c07f85a50b3e15aca058d59007a17cca7e85f88ad735bc0298d730da61b742b58d5b0a9e276c28e478d8da618cc36f86210bb608e43c6824b049a091c1208e1b1be6382411094030fee502c830478d9c7a09241228e291c0a38b43fb41e782f221cc00281dd24d64b943c681e702f203dc01d8005291221dc73641e782f200140d481e71b6d21de02992868f1b05e436986cb0e4a21cc00281dd24d64b943c6887703ce36ba43bc17901ee00ec00285f3035a522493585d9297a10e404484a70b4a167c3eb85f900a6532ca058da88bf301bc28e9267107221dc28485050d0e222c2fc8d3b1a9a346c993488b9a9217c43748d390b525d623ebd3f71b5917ce2f981788f1b05e407b803b0da61b2c3928873000a077493592e5035217ce46892868bc3522400241dd800a53640ee447988f2180a05cc78d017111e655f8600845f357ca848d6683bb00142ec862103ba18c491241dd82f200142f081dd01fe39c20eec1dd1d0211e400286dd045e52240bc89410bc2077497286d31cee36c4734803d00a60bfc2b587d7154a17cc5514479800a08bca4481dd0bc205e436e86d305fe15ac44584788be717cc28e44799ce218a43108db10356391cb8b86ad08f23222519cd091a0e34342f887711a1525fe07e80f71ac9245e0ba81671b91230e02980511c21222e3eb8e6890e705d40b98e368f1f08e49088dee875303fca93423b8da61b7c2ed823705ca0e2a0bcc00502f208ec082878f285908ee11d81790b9236420eeca43000905e611d80050bb235fcaab94d900d637b46f184691b3207746ae80fb075205e40b781711bb6497c6f2417982f237541158dd703fe37b4123803f009208ac6eb810700aa176c2ec809f230600dc6dc811928550ea66f181dd1aba03ec6cc8ded08d205e46ea8247007e015402486d30c5218cc31085db0d9637649c386ad1a960ae45c48925171652548c18db902ca0bf41608873035e379c6ee94b30e9a1c941f7833d075249a411b8dd690e705942ec887310df129c21c47db84561b4c36f839083bb4a642608de682f305e4a6c86d30d9652cc39281dd00d61fda0eec6290c424e1c3568cac82f337b4a6c8de30bb60964a5195090442) (ReplayFast.packedGroup 6 0x26a40ce842d07fa3d640e6911685bb0c84378864d05b90ba620581b7062e0114024840b0fea0ba450685a11f7e10b44fe43178e120a14195962e85d3102c4698045128a1fd4bad83d9115a1eec170c19d03620ff40e181c51df506ceab39565009602340ff895d0072102c17482e10e1214c40d992e3033a234c0db88bf141a572c8be83c7050a251405589fe85c3012c04682e1045d0c4e2f8912d0aa24032174c04b011a07fc057840b133a16e40d98994815f010c02480ae85c70ff40ce42e18b72257a0d9c1ff0096023429892e3130a012c04681ff12ba559cab2819d118e572c1e386e922f61c24aac89530c9a1cec45687bb07fa01140d981b1036a07ac0e181c51dbe3bec2558fb90b7e13a4a2f41b3aab2254c1fe95cb12de04dc1e386e90c9a1cec45687bb075a127433e804305c202c40d981eb037e071476f82db1d5614fc2958ee10a221572170c9332666246216ec3cd26310b6e3209218857f0a1419596b2850f09bc32c83de845f102c4c6422d920e4a8c46c41ff809602342058965131a16cc46d404b8816012c4c841f180b2015c37086d50721017e02c80550c7218b417a404b8096017c4ac85b512c5028e03088f30b6a23a2030c5b90b76268a02fc05b00b2015c384856f0dc214c41c8840900be16cc2dd89a680bf23a42d788f48097016c02c805500ae19f48cb849d27660bd4204804b00be4ff4484405f80b6015c2d993fd13e1012e02585b90b662732025c8f30b5623d2004c051009a504c7f78f15014600240258eaf00be018432991bb00ba3fa481081f11fea0a244928921045e177c80b84b9201507c6083831680c3504c16e81f1202e01447f7805f014601848dd8fe900963abc255891b13320a242ef8ff50d3a40820f8c0511fde017c051806123763fa40258eaf282611bc351869b27d23fd4810900b0512177c4904061809a3c54a098061202e0316084822c80c3017c0258eaf00a23fbca0991bb00ba3fa4810822f13f2266c2ef828705d1017e0258eaf014601447f794130cb6195402e902100be11bc1439017045e266a02fc0a30caa196c0268f1528264fa4805805f202e04240ff405fa82601447f780a30caa0174810865b00963abc11784ab1335012e00480a3009a3c540288fef2826541427490170096196c15886551fd20174810822f05c227e202ec25508e61802025c04d2a963c52004c04d1e2a00247578103009500260048283009a3c540288fef05b63fd414482be80970024141804d277a3c52004c1f10146013478a80091d5e040c04b82b305c60312004c1f1009a3c540288fef05b63fd416080a3001a002402e805f00c20beca2987ed0fd61fe43e79273016e012c7bd81a91fc204140eb91ab1ff246bc9d5833d1fd20abca41404ba8260a1c0288fef046608d40268f15009601141899017021213a4046844f08a61604017928c86270a1c25384ab05d34fa4805428788de11b480b84ab201507c60288fef0466013478a82e505b63fd4160800900c24004b64828703e23f841748eaf28a606bc7bd811f013e075c0ce42e980a23fbc0268f1505b63fd4143929905c7014420580a300a6196c4948d55124507c60288fef009a3c5416d8ff5050e0b8c0f8428780a23fbc1418287057f46ec7f441f1809a3c540288fef05b63fd4160800900ba017c0308dd11b9e0bec3f887c728a607c415f8eae85c7028c0268f15035a3abc80e84c325310b862ef82dd882a402a051c04d1e2a01447f794131ba2373c051808505ba0b8c17480db25a618ea16ec04d1e2a028c041808500a23fbca098dd11b9e0b7417089ef046d0b76051808300a23fbc1048236845f08bc3448ff48147504c0288fef014637440268f1505ba373c170820909da4604274901700a608dc12882552a723fd435690210d1228046aa8a0885bb039c017802d2c9e113a051c04d1e2a01447f794131ba2373c17182db05d2028c1708ff50c760394a9e902105ba0c4c96a86ac8627504c24189af22c2013402880532d1a2804504866b10550b7634490170b8a4072117c68100a23fbc0268f1505b60944829422d88de07fe274852283ef0b2417d41dd975a05461fb8b96829b4e6c142835881831cbc39a83ea80cf45ec0af956f01c2473a032c5f11051018e031913309aa44aa031c4dd09b2449a005c00500c636e40058001084618c431085d11b8e03d46be814d2531018e03285d100ca002c07681f703ba018c0eb91aa80c7019400581f703ba018c03380ed0c5218c436e85d92356170c0dc889709ea11541cb81510f661edc40e884d0af203020fbc001084618c431084c5253239c407a8d9083bb1984032800b008603b40ee809703ae4f8c07186d30c5218c431085d90b8658fc27795c308a10776a8e8d8501ea388a0a6c5c9098903060008e671cde202473c4065800a002c06080651bc5030600280ed01ea04046bf8dd905ba1f6a032c4bd1bcd002e005800500ca03042e685bf1bcd030607d80050b9e378a032c6d30dba15a4005800500ca03040ee81f7029a36e42e38dca83ef37942e38e7683bb000421186310c421714266414d81f203bc002806300ce00042e88d7f1bb237840de822b0826153c8ed8445198234a440d842d108a15d2060c065001603e407780fb000a18a43188de31b1a388c115934909de03b497940658016)))) (q (q (ReplayFast.packedGroup 6 0x6c01080e71266007c03e88ab114621a434780451b16122416182371e71011627e8643008a011c16582c5059212247098e4f1b5637f41b883431c65192e17c95708c3b1bacb734039807213b44ba807b28c624cc010892b0c820fc49298401129117ce1f5960c89ef1c1c200929e807300e44c6406380c63d5c7ad84d31ea9136e1429242896f04dc2d28fcc83ff1cac30e40e38c9607fa024c6750a22515a01cc4e900722612021c599034900e625c8039254625f201cc4f70aba1a7434d93230d4600e426d89e911f257c425b40398d4600e402480430aba1904331869d05f217ccb7388ab10d21a3c27d84cf050e008403c801b03724de42dd80e30b6657bc4d246a38d3a157433182f90072167c351469b8aba198c34e82f900721a8c34d859f127d1a6e49d855d0be60a1c27b80212be224f466b869b11b11a8e32080430092131c27d868f11121de48bb89328d3b1574340803909ee0afc48c469b8b664de22f9c6e90dce26fa26dc93b264626fa15fc02100f2010c023807d0cb609cc18d82b8807312e426d83f911b60afc01c895b12be065caf8896489b7136c2f9855d0c82486450145f38dd2271226dc9532546136c45a877925d224ecbad88ce89b748544b744b9804224aa15fc0211256157432082bf09720fd42f944b98972253c97488a32326136c15fc55d0c820afc1e389490bc30fd42f044b98aba19044a683f50bc2494c1e384b889ef13dc2ae8641004224bc4a783f50bc2494c1e382bf127517ce92989328bc309a4bbe456b87a21aba2afc6e90b5e5d622aec4ed12e9136e4a484db126513de010931c89db1dc44be44db87ea4dda143d1df2dcd00864be92a3004108be331868c804324cc143896d004201ee274898480432464117807b00f201f403f83d7255a228c8b1802109b513a63b6897c850f24cc4be822f0086007c023826f254e25d44b6828712a6196ca3e82b9078e0bdc274876d130913a631f86630086012495688ab10d21a3c27d84c90926125c4ab920d12c90a1e953897500720114024842d09d2261414388c7026e1d347df44e9807234142f8896e89b749344b744c38cc61904a3444b9857e24da25bc95b139d111605881371d490f7e29f91388753121c4284313809e4be2174c2152e150a262ea9278845b190439f40afa0460d1481b406787aa5352032c1731f45012e382929c807301ec03c807d00fe2572010c40b0096023403289c7015e019401c804b011a019c01089bd0b5626e20ffc5d510f61f7c9634021804208b2033c039015e1024025808d2aca559c03381fe815f0194025808d015e5004025808d004200e4144844f23a50a260578065009602344cf85b5137102be032804b011a102c4e340658072012c04695652ace0194057828885c31bb497542898042113c8e981ff92b606920d9c44f0add02be025808d007201944ad84092aca559c03381a480cb00e4025808d008601242058065036607fc1449697015e0b84b8289f485c3010c02496970b6a5c144d24289933a16ac2da89972d56264a0ffc04b011a00e403281b30042102c0ff899d0b5616d44cb8993045b1144b9241ff8096023401c80650366008420581ff089a02bc300822d05120b842da89ab0be226b2170ca070be22812144c289136a28144fa843f0b3e4532144c6ed008601242da89a5135626b424b859f0cd2133432b865b13662474b8593d105123bca116c9ff0b6a26a20ffc03900960234010822c8367102c4ca81b313ae273c4f2802108a2274433486010be207fc116c4932e3d07fe0d989d70086012405789a11396125c2cf8197099a254432b865b13c2247c67484db229906ce02180492d2e02bcb8289ca81cb1274b8f40af815e16ac2d489b4815f06cc4f2406580721024025808d0042102c228806501ca02bc33e80e12e064ecc178848305ee07fc2d589e913d64aa43348d1313d907fe27884fb139e274421686490dda20a42f892a913ad02be072840b0096023401c8065015e272c0d9c5af13410396205804b011a00e4032872900421144b9280af1342273c4e88485085a192407292a7123e06ccb16886522d62774951893c8367099c0cb895081cb27444e789a1094e0124291860113ae13f4ba840af8816012c046803900ca008422880490b6a149c4d589a9085a1bb405789ad0c0217c4896854b25d502be2da8771136101960108451008601244f28a0513fa10b403289f52e4a26d421f8ee5015e249c05888d2815f26d425380490a46281c27e912680cb1bb4324842d090e16a44da80e109e2144427d8065140d00e6025808d08165594ab381ff01ca2444116867d093a23ac01c8161015e238447c842d11f223bc010804908a223ec277851112021804189403991d622f401c82e1121a02bc47088c1033a572c1e382e903662362170d17b093a168c36288e111f2235c460819d0526572c1f188d8845b2394475822d121a06742da88ef0a6216842ce86310e125ae4ae5422d8b6a23bcaac88e1033a572c1e388c105c208b2174d2a3120d0b8645e8039036702ac47c40e583fe012c046840b2aca559c4ae81b301ca0ba4aac82e1132616ec4ce42e985d216ec2db89e485d326d42dc89a085c3067417485bb075226cc32686e9119a0114ae583c70e7622b43dd82e1026e24e495189b087530ba42dd80490b42) (ReplayFast.packedGroup 6 0x14fc00780170f29265e27d89972251004e22d84d300252a1e26e8a869713193c1328727091619cc5c4887910aa22ac92a86b326ad2e2635f86b128c912860d284a1006d2cde378938a964f14bc2d6858e957f16cc9b988a3245a47f22b5c2670ad50d3e142834e956f193cbbf4a89823e4e52543c0ef002529ce12b82a10639290e0b8817502ee3e02519cafd161616ac57f44c189824fb2506c1252b3d2826a1a9466940f1c9cb5f4a05850a4d12501d4170d12268a469c7e71a29220e1d991730eb90ede1db8807110522c6083808c90b35d340d2468580ae01641c344af8162191413384872bd2215442c88270fc622c425796010d0a234a500c05904aa02324ffc4152d6e10ea437c17310dd27f60d781ad1f1927e6289850f011927de312861f00aa016c27c46ed8dda1bc460b49f5aa9a16cc2dd8a8493c316ac2d78a82938f271c75b9045035e3e124e3c9e10356271a4f8cedb1f6606a482749efa1fa3ecc29f910c851b0a342ef8b7083ff0f3c0ff49eda072409c1a18f8493d75594ab381a493d3446489285df211507fe133865103fd27967de834321bd019e09b806693c35dd47d449dd865e08824edc26907ea0ed24ebca11050a021c12c835906c5274619583a306c9273e2f8937a9397047c0cf49c79f0a06b474f49c5835e3aca1d8c6f106420ec2130c25b04c20d924dfd71f081218e449b82352a6126f684f88a285130c8414449b98cd2198c5e949b586a2087a3fec419086d0a7612e82590569026e087829d01361ff23fcc4872e4d1e56ac084ab0f29017e13c83fd00be1fe23ecc5b30b1d052e37d814b06922c0a0a5c6fd0df6321a008c23d0fb21e64068800f0022052a4d9c3f5272526c661795cb17a926be47294890fd526b6b1896109357093cb2349a9ae9a25fa28ac515298d267e17c95ce92f71cacb83496b92f6267c4b54999813206724c1c64713324ab24bdc9830eda25ea4d3d40b06c926963768f66934722748ff91f893431c04a2f499f807e010483c44b187a612c24cec03f00821bbc2f246c38dfa1b0a4cdc73f239a5c324ccd291007e010437385e4932f44fc2558eea8037006c8c14995803649824c9c01b28b91c5e00d8716931b006c668498580364d6a4bfc01b27cd25f600d959092eb006c96d496f803659c24b6c01b2c7d259600d967c92bf006cad4495d803646524adc01b2331229600d88a48a3f006c28f433180360cc24abc01b228d254e00d947492a3006ca52494f803652aa4a6c01b231d252600d93b8928b006c96c493f80364afa20fc01b083d24f600d92b69277006c9454939803649ba49bc01b243524ce00d9204925f006c8d8492b803646a201bc01b006d023600d808c92531cd439981a0924f19c448349259d8e431c25590c089ab42c485784d51e7d248e15d827504e60672490c3bb07d5129605384a48adb006c2b6491f89665daa48ec67b046d246e1ec932491a31ba495c48cd850a2342333c667119907de07981f680cf1bbc033477f865a1dfa48cc03f2e8924363249660869b1ba41a649098c1e5d8a483c6fd290d0ebe39583ae92031ba499e48fb850a56b240cc81900011f5e05287d6891313f424448f98e6a4cfa0a8c3f902a111e623e84788a8f1bac2a348f58dda5d2a275c67d09d523be32495d891d714ccb7148e58b4a5742470c6631789236e142935091b30a146934361850a0d821b3c28506cd0d8e14283628df30a1437c4009809e002235ec1d728ed006635e801891af05b453948d38e5a581a468c32b292d233e1429186919b1914a2648c78e5657f2461c6652df923061429444917f0fe4b7648bd8dd6534a457c6fd22fd1a0e395868291171cccac348898e665622003c16b000d069e31881a690f70104987487780b2467a439c6432c791e86a9a92770f4121be12493f290571064aab4829850a0da240ec2a327a9004e0e481650236154400994f690370f6c1eb8a46888311041ed83d916b120268be963a82530e441c481292b3d20161f195ca8ff3006c0cd862d093a56ca3fbcebb20ca12ac82e47f5a026135480b47f1a4da125caac931b24ae11bc23891b7098e174c32d88208fd7142c97784f128a2503a3edd1652892472a3ebc01b04fa451a3e5c3092a951f1e1f683ef077a0d9614283648f6f00046b584ab1ca11e6e00d93e7244111069d18a3680271e6c40e80d3002611023d9c5df0a7e300a3d0c1c303e51e3601d80ef0eed1b5ea4880c30556026a357c08517ad1aa61c3937107151a8e070867d08064c3234ec6fb1a751a6e3758c068c1b16d42dd8b368be71c3c38a8790829b06140a6455d80365a6cb1744ed95fa2c1457b848509fa13a45859417160513a63b38b06897314bc2d494648913121433284de8837027c8b742c585960b2485142c39e863cf41638f50851f191413282f9051d0afe01780330349081600d86d70dc2485cb71803680ff231460e407d8132577c9f6407b900a22c43be88af0b26183439f40798cb20ad415d82050445011e20d959a808b006c02b928e80731ba497f95b48043187c31782bc803725f495184e9130a006c4a980391232008449589330aba4c8c4b64039804201e403e84ed063613a415f85f2803f3d1c85f82cf2131006e01c89570972157403d864312661c9c375873909fa190c339807900fe13b401c84a70a46)) (q (ReplayFast.packedGroup 6 0x1d7c04b82b1031616248b38dab08ee59640d042b18d020a7c0c28da70ece3a142e087d30ec2103c3af87650b96245437c82b0881f196c14c91d9245e103c0d0849711150ac632d87312a321e4415894051cb639ec6c4926c8fa71d9c2e085cb1b4e06146b285cf1d0a0a7c383840b22ce33a46d58e508563196c15887d3265e24ca3e9c2230fa60ac401a80312e8e1b8a6d3c7671d1a4fb40c248bda80a13d20c2c29f0ece22f40c2858908fe173c2e08d87983238fc53348bd853e1d9c2e785c10fdb38b453344eda5f60d3e5248a2f146e22f453442b3a3ee2faa03fc8c900fd0a7e340829f05661c7474542b38b821d9c60c8e80853f17042e587650ece3a34a9b834f053e0acc9f687ed09da35960bf85891c2611dc3168e5a8fdb1d843af8921050a361a276d537069e1d9c74285cf09da4744383840b19d245a41f081e9133113b63b38e851c010d3e2e085cb069e131c23b84c71c1e125421b434f8ece1a0474587670d020d3c2058e58869f1d9c74685cf0b9617043408e8f2a9e1fb4238834f2e6e4bcc60c8da709da355c6708d651d2306fc7b64e0188161aa23f6ce8f2a9e2f043b38e8d0eca173c2e585c10b12062c1a787ed1c02167490181a11b4e0eec2288c192e6e235c9798de09c031b8436a836512420fac3b182731c011fb60c5834f02c63a3c5e087671d0a3a342e785cb0b820a0c398829b055219ec3b08679261638443f68a66869f3a3caa787671d0a3a343b287310d0237e437c8e911d2e12742cd92f3069e30643af8de109d93a5eaaa81a107c2088a748c5cf0b9617046d34e8f97821d9c48a87650b9e172c2e081b92d26187c31782b91d1e369c60c88d69d0b022c74248d79de6455c8ae913b11ae3f32747c19712ba086c1f54e8d810a02042c44e8b88fe1814742c0870b113966a12938f0b11362623b87fc9b0f1cc43b1863b092e39523f6c681256a3b8c72c8ee3178a35b40b487ec8553080c48e429785520a5a6adcd871b1241dc12390aa869f0d3c6ad4da79b4e419273dd1b52c3d39ce7c381af1d7139ae57a83d31611399e7548edd03523ed2731c1ab035a3a8a730cce92c25048e75681a91ef102e605c8122858b0b1416147ed9b0a416c81987850fda0bec16382cb1e35397e58185f1160139761e583d91869396e05e80bf102539660e284ec857b188431982bc9caf27441f54e558f220eecb6e4e51a2d22662727c299055618ea726c6210c660aea71fd0711de606b48894e3b9026030a71bd69302c138ce26d94f29c5f40bc344904897bf18945ef43298c3e0ca2716ce2f1c5a3e2a717d04d035a06ac7524e2dabf23aea711c40703d138868288f8f035e3afa709d6932a9d352e3408a9682cb352c0b24e1188e2114a14dc29b2695383e32d84ca9c1b06a47494e0786560d92700c61f0571346e68d8b748bc7198c2f14dfd8d12444a4f2c4012721138e4f2908c85630ac42714df98c4a594a616cc2f0be230b26fbc40b081a1aa2057c0af1efa3e0419f8f829bb737dc6ed8fad0686421a6fbcddb06820cfc7c949ed93da40a40e692a51e3135266a48d4c9be71bacbb54ddba1023e841a290d69b0b014c028804d1e6d35b601e804100763a826adc2230fa636121b6c36d0dc618cc6b641699ab6376a0b2c1651ede05a47c04c199832327a6f0cce11eda07140df90069b0f36246c34ddf8d0217f49c34d5b81fa356a6edcd5b020203e475c4dd7807a00fc01d8e969bab0f043714dd195a60be45654dc19e3e37026e2c09f09e9370e7968fe3038e41626b6c2f1242109166b68245049a42426ddd009203e177c7f34d599ab23c926d7d5d322bd1aa638386a89b5710340f44ce988161c1c04b95390431025e081809719d24f8a6d3d0330d1241c26cec68109d935be0278d6e9b3713c424d84509b1703fc23492869afb010407f8d7c9a7703f469d4d779aee3e1a689cd131a75352e0b68d4a9acb3c3c3448f169aaf35946ab81c31fe9344e0808d129b13092c12182491b0642126c3cd831b0136162ed86e29b070da45e24d81848a093483e4d7d88c24a1a6bbcf7f0d123e3a6b9d02d0d12410a219c03f0bbe11942194d718f1a1e5c9e34d6f80a201347814d6da106091c8754d61809e35826b5c05904a20232057c0af06820d0c8124d67809a3c4a6b2cd571e0910c62ef84309ac301347804065948601926a1c453084105960b7816d02ca3f4a2fbc5f70bea350a458c0551161357e12b825d06bd356e6ad80f701fe3b126adceb101f640c2078c937232d03be07880ef01f603d474340ef9d7203bc79240f181ee03fc0788e8e9ab33f6c0e490669aaf06ec0df8f449a9705cc0b38f729a8b103c0f44d3ba7864d9c7a04d3984ae09741b24d2b9e3a3f440e4903489db13b457c4d278c4618d42654d1b85f22ea266ac16d19a9344e0798f249a0f116c8a4446d80b611b40464ce9aa36039a670c1c30376408266fc1c303763dea66bc1bb1d5d33560b881651fb933460b381751eed0de61bc8160982f05ec0c48568980f24bc9104bd78c4218c42644bd397a6429c121908297a70914124907a978b2f145e9824b047a42725e9cbc5212609048554bc5847e0934124909897170934b314975866625d2543d0a921ca1a248764011859200423cac45d150d077e7458e851d1a3a5466a8e90802f077c9cc400f8af6) (q (ReplayFast.packedGroup 6 0x13c27edc32b07210c1607083048e870f4c32087429d4f3a9cb7843058cfa0c149b54fd9848e498a7e9c3eb07da0cbc10d836493fb4ad43a689f193fa27c275ed6a71d4f45cc4ed49fd93fa3af40d58ea69fa309f419c820a935334f44d44d71809a35c27e7c33328d93efe31a84f49f7b47e48ef96c29f731ccc312862d092e57827dac54d0a963f627d1c6851d7513ce04884f29f4326d466a8f889f3b08b49b98b2e97af00042118bd69d3b00f401d8e9c9f371b7c6df83669f33097c3924f198d961b4c392447588ea1822489cf19122643527c9c6250c5a1ab27c7c4ef279613c27c6c70318053e1e235846722ad3dd60b581711ee93d3e85b8f4f059242827c2c6ab271d3dfe19493f082fb1c3c38a817d2aed3df666f8efe99af3af466b8e949ea73d4c80281bb20ad3dee21d8439011654ea7bbc84b2f051b5e08a86d69ee7043c7b994908daf1b5c7278f73a6620e3a73dc3291cf502e607b80b89edb41bc0d58fca9ecf195cb42484b8d8e212a7adcac9103628b25c6c7110e161b8a528cb8d14822b041e68a5090f3043c9f6445f88be44f204ac095012621e2601c28527f51b9e37486e70dd6300a7abd5cb145d283e50783f9145d2d6633196e087934ea41e48b589e8f1ba4a344f45888229a45bb83d517e50f461e88d7d16c60f6c61a43d1949228a41e88a689e831c54ab64f3984e200da79bd65b0e06599494a4f2da7ea5c825b8c73324692d7e10d8a1085132dc41448b5e9e371a5478d4dfb8caa4872219c001086621ec6fd409daa96031ca48809d09e9188e31184cf2c3d048e0918fde9bef057c6fb4f299b4e3ca2792c24b048608f483a4f1f89961a5431d4f1d8316491278dc69f0c7513e633a84f89e33092c12490ec9e2f08cc1c3430d80aa016c278430b86160c340464f0f861e0c4404649a993520e2a782c64706993c0e39486fb11264932780c6532d59112e225850c9133482c39e88a3245a458c44c4efba49a3242180c2cb06013bce01695aa9dd70d941f742d7a5a20b5a770cee109953b9618b83ea9dc312548234edf8c8247cc1164edd8c8248ea16ac2d505be18ea75bd5f51d6e40740dd8f68969319045a4822c8e3b1c742fe46238c4618d42644ec586920fa2489c247049a2f141b4907691fb244cb9f88fc9d7f04949ca4ebb92fe0e2a3d0c0ff0f41247e331891e82531b840944eb9aa1e57ea032c16d00c9334639596828087029c02145158cea14524cfc645133d1fc62cf87f08f1b01343c6460d8b5e18320fbc23d03ed279638389e4936b05b4668450d8cea14324d0c57f134123ae12c89b48553093c154401b80aa006a35dc49b11d5006635d80188157260c05546f787ee1bda4afc3fd12bd1bd637a95f5038a06fc8014eb7837e070c78946f58dea41ba0eec08d066209820a8c1dd02a20fcc61b4eb380a601347af4eb187ce552a757c73f0dd25b5a170c52905c10a06138828085f70b2c17d4e518776394217dc0f301ae4a0c17d4d378e5e0f9469b4eab8c6218a427a4d379a6e06926c1cd831ab53aa639a935c8007000ca664d81978a520c6c04ea388b60e6a542d1551de212ac89c49e19d46278454285b515413a8e5568ab50b522a4269acd351d4616bc2d58ce49d4733bc2da8d229d43176431886292e653a7e88e966b2179189e77686891de50bb630f862705d93a6683990350d12419a07ece9901fe03f48644e99a06a04048334d739ae640ea6e2ca6b14be16ac52e4307822e3712182c307060a023274bcf9d1f9e1a247e34e91a16e445434491089d1f05cc0b38ff69d1726647164281a3ba0a02733d0651f8a06a47764e61807a4aba347d1ef0d1d396631f864516e10d7e1af8226999b04249854cc7999a331a26ec4dd227d0a36869828d1d8d39461f683eb055a0d92009c0f500253836706907099c33384b074e3f8c82190c53e4e2f8b2e136a6abc1e5260534ae6ab8d2a9c434ad4afa81bf0245137626e8f629b8b5304046428da16a41ec14690c09afb0f3c1e98b769a7753146d08a3688b300049438d7d08b2399269bc0bb0f21344e69b8d7e91af196c15d47ed8cb609c415c46798c3e5be2162cd3b1a250b0e27e8a8e85630b1416182b12175025e2e585c10fda025c46b8679013e06846e1c19d025a1dea33cc679290a06820d3d485034e13d26d5d5552566361e0cf89371b89235eaf680968fdb54e404b47d3a16a1f4c819447788ee388474c81ad1f3111de8178eb1035e3dfa04bd537012e553c3f640978ece3a3404b88170ece3a1448a8e8d0fda05fc046847708fe025c3b285cf0b9617040dc8c1920e2235c0cb83ed1b0d235e26388d699c333847488f168fdb1d9c7468dab0fda027c20580e69b571d9c3408e8a9b3b563490147ed8e0e025c3b38e8d102e1d942e785cb0b823674a0787ed0ec536766d580970ece3a3440b87650b9e17046ce87ed0ece30646e147ed881e1fb26d5c5cf1b5538860d481ab1d85384e263802f086d38367e681a91de535966b290329c03399c7104de1a16e40bc0df8ff09b8737846e14da79c1a3bf26b2cec703523e6a674c6210c6213121afc35f06c52776717905086bf27741af47d3835a3b1a207c3bb07d90b3e51482f9145d0ac61679096853f0cac1b14185a9064c841c44097830a369c73087670b82172c6d381851aca173c32d829f0fa6) (ReplayFast.packedGroup 6 0xd644e884ca89531c0cb32965b07d6051c2708d6b2eed08c63bd895d0dc208c4bbb40d98e061ccc1868cb70952174c2cf80d90bde1c444a8927d099613fe2cb8c0289970facb2084cb087a13c494c81e5138d132e9db8ca881b312a4b3283eb0ba61c0c3b8849d0e660c3406c831b099602240a384e10e2a254427f80dd253211dcb8a92df12fe0ca422384ee89ff0c344a8873309e2111c0ca897f2e291386b3287032cb64fb4bbb847706d20ad496f44cbacca24f4046815529c6063206cc08501020364ace8147290a19b4228862f005e00d4111952f25be0c54063847689530c3449d85c12b3a5634b9843b58812038469e83b503d103ae65b8c8d1756325c1fa892680f70064a9c80eb09c203ac03d84fe863f105c4ff407b81d60f4c00c85110cea1a0426881b900f60384b5484092c7248cc92d85a71b360fb404e8f4d08ae3b64883957901ea1c6203dc07b173e1ffc63a407b863e1dc42548ba904d20fd43ff807b18ed12a6288830d0cea167c444896f04e2209218fc77117520f4c2f087ff0c9a314a075c0eb00320c7c3b942cd845a22ac43a88a30cc61bec32086e928d20b6c2938727026e4c7c757854b2d9a0b1c1668b49095242e218fcc37186230a461785e30cc60c7c11688a322c6132a2f1c703078e0f646138bdd0dd20e8c16d83f111990c7e18f85e32ed50c7e0f88c2f0df6228c8b191e907e222a439987031296309cb37831f256217a414283a327ca25441ac91c506ca23ecb2345e9984e149c61786fb1146458c91b88ab10ea198c3208bdd026e3abc2a58c2d0bd1178e3748c2689973edc61540eb81d61dca1dac2bf024a26fa182c5971f1903ae00c80eb07a6323c64489630c82198c2f08b9f2bae10240f883b518aa320c64392b12706175c37d88ab03fe21d41828b6c81d703ac00c430581c20c14137850f2a6213c4114964c876f08a49f240eb87a603acaeb81f10ce60edc64c8c610a5e3fbcaf143b787a60edc0f884092bae03841e98c9312d2324462b8663270622ac4548875099650fc9f28159045208d42f6843d01e1132e5f483212cde31da1dac1f1066e0afc4df41f18812493c29c853703e226fa075c7030ce603ac5d38bad125a2e9432086632016175cb7083f117421ccc5ce86e90a4e1ca4503831f17220a141d1943f27ca25448e288cd281623ec33540eb8ce60f4c13480eb09960fd46588c991956190429785d70e7e18044558bf510ea0fc41da44cb80f6132a075c67301d60fc42f18cb11902190437492e08ce71bf437f8caa81d703ac1fa8cb1190232ac32085272d86175c30088ab17ea21d41dad3e50452480465140eb8e6609a438183d301d64ac493d83b50d9a1b741ac85e3196219049298bf507464f9497d89d1049e19ae7e982368bc71ffc8058c7a876b1ccc3bd819512a24ae4372971480f70f4c297807b0769132e649900b193103ae18f832b26562fd4bb38cb0803300643b4801901d6132c65b8c970aab32346928c7128d65dc2265c4cb09ff1dc461944cb8996155427f8c8e8997132c2aac55507a622643b88c6e8aab03ac3b88c948aa71afc35b86c11fba164a27fc3d318e65c343be88ad255a328a265cc9901d703ac3b88cb281d703ac2658c3709fe1dc42048553188e1bf461c864d187a19bc2da900c8aa719dc1e38d3f07a1132e0758c29186e132c6118c25184e22148fc44cb8ca6125c2cf87f10a32132ca828c250b6a2ffa075c0eb0ee2322a075c0eb09c31dc465a40eb81d613fc3b884e089ff19dc399865324da125c2cf851911121b743ac84cb04ee4cc4038896e89c31bf41e98c6f0cde16d462e864d1e8e31f2075c0eb0ee22e7c64787ff1a19137e1fa8ea681d703ac5cd8bad23f222d43bc96c3173903ae3b884df196a19cc13483d30dfa03aa26fcc7304d20f4c37e867101d70fd4b538757116a228c400889e8033006407583af8ece32ca075c01901d61d9c64540eb803203ac3b38c3281d700643b38cad0ece31bc63e8743115621d46539755193d00660758c8f01d632340758019075e311461d8f9518850ebe80980199852321c64483d30df6190433485d712d6319463a86e92d8651a429088ab12c20064394852524da31548fb8c8481a310fc33586ff0bae14bc2d4848b2e1a2154429882d10ea210427084df118622742a985550d0e13fc2fa941d075e33443cc826d01a103ae0758cb701d632c42f18c368f13149c30047298e4e1ba43c487428bc7178c63946b5a20643fc2a68ffa8bc732ac64096c3115621d4baa8ca281d703ac2f18cae8d674644b8645e381d631c48fc88b910ea32a4baa8ca081d71dcc7de86b50bc60f4c32085e10dfa1ca42da91f928d222d43bc80eb08121ba435986e718f210fc42147298dfa1ca4810840918c61ba42938743115622a463588752c320c845f193e504524804634502187a619042f08b9aa02f0f4c44c501387a6319444c8c82a01b51a4620c6e918813ef66188c25184e47e437482868d6b31ec7de8c6c876f163435a83b6a0170f4c32091e90bc2401e45a877901d5210e37f93e5108650fa802c54d0a9640427fcd697234614327f8c52f0b523fc492a4ff587ea3af27f8c77d2d893fbe3be88ad27053fa61f192309fc757041c84fe18dd616321dbc3b70c2a5b827eec72d287918063758a0688fb2184300892b08fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x263c3759619064a0c8c3ba87bf190213ae09b8eaf036206d42b996d489731b9c2c643af87b22fd2108c4b9075e084225cc2110816084400c840709d612e4999876719161da43b385e316e631b45d385a91711178e3208c6f16ea0f6c4cd44b980320844275876719161da425c85e32e1a1df4456924117dd178e3b48c6c897319043b385550d3612e22aac76718dd154e1ed8b6e89d7065c270c7671929137e1ec83db16b512be1ff84ae89970f645f344afacce2742118d38326e6314a108c211099608441188c73191e5c343be88ad051f4cd4651423184220064118828f09be2da463283db095d137e24588990cde0f6c4288b6c851f4ccc1f88403051e16bc8e3922a851f31944938b9a8423006414780190422065c64c42118032137c10884e1032e320a270d1f9116a1de40cb8b6f25fa31da26fc2312eae0062257d39f0a5e1bf42d589bc8463006425782310997162c2aa8cb6895f006411884af07b22f8c5fa8be724161632257c019046212bc6398bf51fe2323a257c89917c63f84632423184620a3c24fc3d9032e2fa2118c231051f065c64b4231832e084464c8197051e08c445a87792482304a147c771032e0a3c920822d18210a3e4519163046347e46414211832e319a068cc2107aa2e3a056c22d11561f8c17c80d1051e2d2405682112b91039660783d51705006600c80e5046107c607d95c881cb01eca9c8019076200643b7801900f607c407241ff8cae169447296092a96468c5fb4047890e07fc1e7804683e31db465686632dc2322a072c0d90eda07c464a80e50eda322a1dac2f9173d03962d084bf076a55443b680e50d02168425f8315093e4bb45bc95c718c1127e25f86fd093e2ea2072d58d01c9127e7fa83cf16e90ed62d086570a162394b0496af1d621ea20f8c3b503e212163b68c9483e316843bd86cd090a1db424f81f11969127ea7185a107d25abcaa895451c5a173cbc041f183e212743628ba8876b127c63b85a1093a563425f84af2e3e1db41da44af879e2daa24fc76d18ee16843bd849f0d9a575c24283b4893f1db42d0849d0ef61b34a718485076a19f491986c5013a17441f48e2c876b0ed46404485878e5e0c1e443b583e22e7203dc07b003208c63b68c3281a3191417c8265052101ee00c8765003201ec11880eb037231cc64c8c8f13160344655423181b20ed403dc76d196a1dbc3b68cad0eda08c4645807b0b4212fc5ba84852d5e49b437086d513022574aca823506a25dda242cc6f23f222e441391f518b90ee62049636846303641d88231076b1db4645876d0cc65b8464a4289879e12ba118c76d04621684144926d0a4a2fc463e8c8b194e0c8437885b50bae3c0a144c6630e5a2fc463e8c8b05120c8437886fd23f2149c30c889284631db4637407b80f60362075c76f196103663b6876f195901ee47080d9046201ec5d688e101d501ee1d8876d07ea0ed403d8907093e0f1c1e5946f050a2f9a03dc76d00f60f1c1e5946f050a2fa21dac76d2b460ed41e383cb28de0a145f243b59a6a462a118c0d90eda08c45ed88e1076a0ee45e795e910aa1df441388bb090a13f44868bd0890b5b7c5de43b997762f245e3848510a108c6470872d04d20ee4630864304610ee613488e107ea132c32184df0772138226fc64307ea568c63191e9090a137a1dcc3b90d62231a270c64307ea33bc24284df2de2348a26fc3f5117222d4b7988010d824702265c3f518a6315c6288c550a521b0a24fc3f504d2249c4d68ce4876b2eccb708bb081b303641d8c76d196908c66308c731902328c27e85d51101036647080d92d5e1db41e38ba903e30fd475e86fd191503662d0876d01b207c45d440d98b420f2c06c828517e107c611884bf03e108c61fa826904620a263968c7d18ba2fc464585270c86121419086f10dfa16d473e878a84632f8c63283b118c507c64ed88030fc607c426f8b6d2dd631520f8cc512dd62da2075cba117361acc5cf40d9878e0f3cbc18b7480f734d48c640478d62154a00cc07b186a0064a9c801901b2011c0f885d10769011e00c80d9081219f4aeb80e109a20c3491996390cda13c475596570c6a126c24f8d9b008e169c1da84eb082a0bdc4df973112fe02140458457046a0564af095431ada03ac3b9868124b60fb46be961d04423d348448fff2226441c88580fb009a05ac7ec40eb8be608c206cc01901d60364288877281d70a2403d80ea88f719d406492991f7d0a2606c801908f60a22254d59b09e111ee3b981d7106d0a2600c807b01b20a242e9859f08f620dc024927f196e10f495e8d2f23ce22e445a87e71002132c2f79299019612a2265d3b71a9912a695e8bd913b64e941e383d105ee3dfa23dc0d90ee50d666a48d5285131dcc742849d0cea20dc024847b2e6255040f295b081b301ec07580d90ba2006406c87030a1e142c28985110b9617143bd88790d9a1b84144919d2eee526c50042898e06599439283eb027e38b206cc07b01b203aa118c1d903aa51b206cc01900f60364381877124fe07ec186872d0b9232dc3bd958d12ba076495e8d2f23ce06540ea81d70a4a1b8475d88b7116a50fca42866d07220e9440083eb0c5e080c18d934111420aec14440d9803201ec381877124fe1ccc1868cb701b2022c0418087074a08c42e0859f095217bc12d871112a2) (ReplayFast.packedGroup 6 0x169a0d1c48f013a188c3b6861903451b1681e816f02e63e22361c46108d244da360c6c100a601347ae46c18f0a572441988152ac61afe26c8f5c8d731474b39846322691a8e22e8463224d068e04e848f0c461c042e2857f03460c3435186b781320d240f346b388c611ac89a46b188ce141493284ae8d47123c311809d034617142bf85c90d46078c0f293fd2bde522426746a3861a027438086a3032651fc4a646a3813a1c040f3815f2e99068e04e834903451a1e01e80411f811a1674b81ab1d3119ae23190f68347027424786230afe1c040d18099034a00940f34665849659ca2d4c5a92095079eb8d894902b606920d1c5c517ae172404e848f0c461c0426f876d05d615fc0af889703464ff436686e12e2a027cba686650cb6079a333cbe317ea16bc5f44665881203bc18a8477013a057c74e816d0e0215240dc9055093e115c239837128e235bc0088f250a3a16a2328c04f009a3c22311c5a50ee518661a483ea8bff057c9da91e082db05b47c18171209517a6233846121f105d6028804d1e6905b60ba816d1f5d0bf617e8e631ce516364e28f8085fb3eb42c682fc8bc704fc0a3939b2969100e05d84028baf02ec4c641e7857e113c23791c30c46079c5eb45a99f5e06a476b40119e423f548158011205d16360d48ed48ae73db48884547a08206a476744f98e9e38b43678099078a0692275c4670f0d137e0a38145273650e225cc3eb034a026471644af88ce15e224fc56720aa15a42399440891f0274a9c840d02be5a34382848f2d421d9c2e781f90ad2124637081fe891f54e40af8705010a020cb4e8df70e424742201c2730cb20ca45ef863a87ab44342a790008793060483442fda0ca1d3482440c79386270417e409d818e1d9404e43af8162246a1d4d3a907922f72192c9f319250bae72e8bdd07a62fca072c4df01c90b4644d86b9246d0346068881b07b22d8213cc54b0aa23ff20acc2bf0d0a06940ac8eba84c7015402d84f881c70ebc65b40c78032027406382792bb6065c3b6876f01c60c9413183a91929098e45a9209042232549b28c7c81c731cc5fa8c9916f232c48ea95cb0cca122c1ea872b04c64bb40718ca284f302743b6876f0032031caed819704f20b441dd81d50e9a084417590d1062a5cb49238f1685d70bac19243b985f22e721c8c3910b5e16ac671439199da16d469042d184f2006404e80c7032e1db43b795db03720c9410882d107210ea6b6f8c8a8723198c0a5875511723964a738869045d0b46063809d0032065c13c82110ede0efc1dd876d2bb606e417b83910296538c4fe954b05a10bae6378c95194e322c2458a0284230bac108439184f2031c04e876f0032065c192876d2bb6346a192cc8919265ca463642eb8b5e16ac63242d185e20bac32f82290eaa539c45c88750bd6329a13cc3b1013908ce7d2903f03523b32108d6f518cd031e04e8019018e3fa41f183ff28fe233a063c019018e02720ffc391071653c449740f79d963e7c81b40f1a9c638b2070c3bb1dc5031e0cb876f0eda576c0ff83ff0326031c119831501e209e416889b901c2084407b8c5c85a31cac5fa8c6116f232c497683d5064909e65f48c9316de315c1ea89f301623b0c3a68ec6842332241d48c5a81ef0be439580b11ac63b2413c85ab07aa2f9a078cbad174e2e7c5d087f9173103865bc8b6d07522d9a04ec0952a72084204ac2110032025407b83ff032e4ccc96180f10a2202740708cb7257a32345bb8c971952317c5d585ab0a5e175c328848704ca475c94040e1861a259439a80e081e332dc3b98c8d07fe065c64b85ab195e198c9998b771312259414287350e06516c9f283a304524714b6f83a901e232a445c8c5f25be2eac6aa87e704ca10f416880cb17ed027604e8ff8864b02c46b182798162121c33340f7812a084400c873512ca123c1dc82790a220c3407080190422259407b81b902960ffc999819717522dd432783db0ce2099464a8403273e315464388ab0bae25ea04ec6752a964aec04e4279891e0ffc999823307fe4ccc5ba83db064a4e7c451916304f22e9cb6f8b9e84f30f6c9cf88a322c619c47db8c8a81c309e40c780e10d4608d433689848773006404a848f196908ce13c818f23ca1a8c33e8233046a21dc2ff89f9126e48ca078c0e1137e0ee420e80f0891f0ffc99993e5237612ba201c5ab24720c8e1ed8b74812b02541088019091e12440cb8c97191a25943b9832301ee4af42018c5e8923025465b4403890e100a247c09500321dc465b8caf191a065c5ac8c968807214464b42cd8a4e4c7a04ac019012a0b341928bf10dd616346454325832e3252191c4032b4a45b2166c095196903de33a92bb1ff2484caa540958422006439a8771012a265413c818f0806479433e887706664c141f78297093626fa04ac7710032025407b82cd19123f845f742cd832e324a07bc7711961025600c81b9032e0c8c04a8c830c822f9c2a388ad0f7631d41ec8529026e4c7c75780ad836206d40ba846301ee49d204ac019042212e424f819717d22e840dc81971922259c4b584d118ee151c45687bb1156175c33186410e4e149c09b82cd263e13ac75781b1036a118c3e08573012a03dc93980ad016d0c8e64c8c8f075e08b445687bb114648b445486410a5e164c248848f075e25ac3938cab17ea)) (q (ReplayFast.packedGroup 6 0x2740af85c1001a00843508697013a056c38483490cc255bc44b86db2c3d12e6755844e84a70934123907e83cf596ca36418b8f965412010c09d0042062cab791d322f65634238844e83170274384815f001a062c0f384b90b9e061c2b486e12442094c3b883aa897302740c581e70e12173c2ff420984125a220f3c1d9031702741a4815f0972079c69e974d057e19ac3cd8721031657da0f3c4b9013a0d24384815f00420034b8d81e503ce03c406083e907d6175c32a876b0176008c01580a529e653c44c2894f2d39079e1a482bf0e12057cb118099004a14d40f3856f0e4211c4a79844f25764fb225cc09d06921c240af84b9057e26a225cc09d0692003425c876f07d512e601080f1081202741a4870902be0084006876f09be0afcb8d81e509720264119812b0a6a15f42e592710ade34b4a0c844e8a0b3f2c0d78ef08603092418044f98e02137a010c00d013a00843b780118022169a07bc0f71d3613e2010c09d02be0082247c5471f4d0086006848f0d4a00845eb86910ca60274aac85c102b6225c36d84a289f3163481b4021813a057c04e85c12ab20082247c09d02be1714006809d1e0255642e0856700b6470c021848e89cf17042b344c582ee05bc7d744af9d823e5c0d4902a89471c241a4961e891f194c7c984c888df26d4282435b815e3e0c3d99024840f18c47dc400d840e003404e835b032e123ca7184a322f60fac257958d0afa1db423791d2895f0034ab7809c894747ac3128e2d0b9e0754b7496690ee5081e006809d06b647ac31886390c4a556424788792b265434aa88fb90ba6257404180810afe0eac3b984a32bba1d3c1b482070d8e49c2251c48f013a00341ad95592b2621e42e9857f0ee647ac318950d2b1a14c425187330e8e2632237c5310ab6523c0d943df89b2498a1adc00d013a00462e0956e801b0034a748010860f346c65642338ace016c4a4415b8d8e1b342b4401184660034008809d0a92056c3b6830706920baa183c5cf0ba2441c7d8910b02e20c1c42284ae860f06e43d6888d03aa3ffa16ccfcb07be4562151d14f1f8a14fc89842a19f9a456c29f913a853326e490a86fb0c21093e7c3846922b508ce04e815b0eda18620adc00d03aa02742e781d903f607e43848491112d00862b3805b00850036a718233001a172c008809d1c5a00840ad4233818200342e5809d046624840f187470e964ebc2b3824f09ce1c2472a424f813a00342e582330776078c2b3846f057e113a119c00d0b960274010866a82b70afc43c96230a16145c0ad936882b30a9c3f48f992e250036008848f013a174c9cd857f0afa16040ac8e2d256a399c127924504661dcc762828307ca0a8415f971b1bae0a640f181e502ca03bc38485d7011e384c21a85771c1a11a412682a305b235bc0068b8b0fee1e64a9a8f288547399c26c8f288533491435b809c849f004404e85d302b252bc9cd8e2d0b0215f437f872f0e8e1d2c14c81e50776045c1f489eb00ea093c1ba894f0c5e587a127c1e302ca38b41dd81e5022e27ac11c807507d20a0c15f874b02d23594733809d0e12175c0528e1305720c1c21a824f1c1a35b46b786b28533027400885d32736056471686ff02be1c241a4974d0bad08962ad855682b3027400885d32736123c0ac85d30afa16040868d6b0afe4f54b8b93ed05320aac15187732f061b1c36686cf183e082c11284f91266078c72d94892e9108962be803302b652c424a41598dfe027400885d30afa15fc04c815929e647443848349102e4fb412c82bf0bae13120acc099044a1bfc04e80110ba64e6c2a481b902b2078c0f28165058a1c241a496230232175c1ad86c48baf1d1c69b83e88007013c3df87c30f5a000c3c244dd8d8613720acc099013a1c241a48158844b17a437f809d0022174c2be857f091e02642eb822529e647441a4919b27da096415f84c5af0650149d34225813a174c9cd906f03c6079411297830d8e1b3c9388369015e1a14333449591ca131424a81b2844b174c9cd906f2aa20894a3780af2e92522447286668baf17a404c86ff0e5e02743a383bb2c460afc1f480250a6a175a2f4c09d1a7a1bfc00885d30b0215f42bf80990e0a17a4a798349125e0afc3cd45e98bd207a47bb954a8e0b027400885d30b0215f42bf93ff0e0a53cc6034705a7fe478404e46ff813a00442e9857f091e1dca362d6fb1ffd1b0e26984d91ebd1ade0af8709135119ae69e815f0e1219aa359c46920c50d7e4ee8d73068235da112c35f044a020c016919a8a0b33547d0816b1edd119628286b322a61194897405380a601347978f5513f63d822bac8490f0a15d4028804d1e75141623386c280cb019452186c4801b1414ae4883300a2013c00687cf1fca3dc49d58fea8d0b497445e466bae9a079a332c4670cd5194638485fe8bd3057c04e41a38d0a3a42008c5c1013a068c008950d00871c2435b402186920272008c09d069217040d1809d2e3a02740af848f0dfe1dcc00880bb0b8202743a287490e9a1cbc38488970a6a010cb6e971b1cf64f4c01040118752123c37f85c1013a159c3b987450e9a1cbc2e285c90a9206e4384889709be1b8436e82fd1ada05b42d497152e3617a404f974d01de19442048225062a11dc3329777002253c49848f2527e51996a4586651c011bfe0d186238eda) (ReplayFast.packedGroup 6 0x1b2c2f1421580121b7c0078f19004e0d8c69d413f857a000421186310c4213246a88df514ea28e410a8a2a801f1c7c0079665027d040e6fa89191c15003e08194f90eda002400786df06ce0af47a2400f8376009c0008e451c8635a40078da2820753e408144b99c8a392c40c8da282071c7c0ac80090dbe0d9c17f87670ee21db436e80010846009c36986310c42040c12e810d23b24fb4b2c85692b96588c0d08119246613344f08a5114c64e14527410385fe002c0dd86d30c521b7431986d90c4217643659569056e021404181032aa20db425380690e8e12e436044cd804e0004722857b1b4502d6314863305de0b140ac81bb0002010405a8c1d072228c21b6c37106d900263b88009099a3c64a4d93f6899b556c004416b922e05aa0ddc00108c2118c737415992825392004c00108461dc436986310dbe188436580092806056426484cd1e320d9435384570a2e1dc43b681bb0c45133600084230ee21b4c365800902b21c7c95084cd0a2f009c0008e771ce236c40078d74899b002438f8001084618c431087710da61b2c0ac84c90eda188cb3281bb8c5218cc1f5892110ee077a004c5d30002108c3b387710eda009c31486310c66188400484c90c4606ec78c872d0bde526c43094b9057225440ef825b0a5a13bc97982f18da61b742b286290c661b7c266838b05e2049a266c6d30dba15940db862907e21044b77822907025dbc1cb8aa483770e941d181ba801300243b686df0da6133417f838a899b1b7c72840098e3e59943b683eb12ca002205ac00100820b14010950712823072004c76d07d6176c3a28767036e133417f846f0dba1b4c36f82ff0ad2026438f8027000218a436c85db0bb21b2c93d83a5116600dc0ef836d0232188c00493e3094e134435c80b50e7e15ec6cf44cd8eda248225ec461001d0e460008423231108ee1fc8a12827b14fc09e4027804e54dc3b8872b004d047611d93e0804f009c08e86850b9e009c08e86850ba2000421186310c42133436e859d0ece06dc73b8d751b6239fc73880fb0a7e05c42558cbb0b5e16ac358411d8b8204720efc5db0bb2066c4ab411d8b92009c00084230c6218842e284c9023906ee49f83ee823b009c35986d30dbe1b2c3b68623037604742ae966913420fac00d8eab106a59920ddc7670ee21db404a81bb141a049478c949b02c106ee3b680270d66176c2ec81bb00b6566c22a8eab013e255cb3283ea83771d9c3b680950ee2009c359800108461b4c31486310c6618842ed85d90d96542c277839702f2319409c810f00aa027c97a92f312ae21841f683eb0e4a0d4415c410f8002108c0ef81a91af5009e2ec80270afe5cc400084230c621b741c8859d097a0bfc04c86ff01761dc43b3871d0b9606dc04a8ce91d4238ec94c810d021e4e740dd44bd8b9e009a1c8c5c1004d06ee1c88b211bd6364c0dd8dce821f04e43068d92804f009c38c8aba804f026400084230c6212f4013810b0ba238ea013c4bd0dfe02ec31886dd0b3a0bfc00586d30ad20004020846f0ba61d9c0878879004e025428b94cb072e4acc73b965d0472256c49e818c897b172425e86dd0da60bfc2b486cb0eda1d9c0db80950e921c943a784a70b3e068400494f90da61b2c39282ff08de1b742b485d90e8611542688eab0ed608ac35c873f1c52091c6f840098dba1b4c2b48001009e00246cb8dc90a7e2caa3b5cdef0e8e1ae23a1c00108464a8436986cb0e4a1b7417f85690eda1d9c04a86290c621b64277874327c608e46f7878f2b960ff4b8b836c8e9f1d2436986cb0e4a1db4311949d2aa20664a7c86330c42395caee47498ece1dc43b6871f10c24fb42cf82ff10c21b743698569012a1764acd84bd0c623e3c97981a127c218a44478661259d15d6a838001008200142ba87870f3239e473795351b1d05ae6f2816b1b711ae6005800108464a8402095c91cde4efc35c474780a2013c6de4745855a23aa3a1c00108461b4c31486310dba542c2b285f909de00144a0809527c61b0239fc24b048653e470246c18002010439f86c11cdd1cfe000804100de2134933853f1b6a4fbc6d4472d8dbe176cbb28eea885f00046e38e651cde10bc6d6472ba7ee4fe4a4d8f188e5304944cc4719804a01cc0a047179b6637a40d58e488e0b3bdc0d78e86848b375c1228784885f50a43d5842e8d271a4cba046a388ce1a8a37fc00108465544adf8ce88d87374458246b784460ad2359d4ff1aba37740d78d988d4b3f8c1c544338002023490881632a0e21ec2198e6c8d0b52dc6f3445b846e0e1a221c45b08864ca42834667805a008c01582751309195e34b82968bd317a485a462586861eca30cc46908ce341a308c8f71306242a2ffc709071917a66fe9106824f0584018812728b1175e04c858d82be1c241a4956f2e3608ca2bbc5a50cae58222abc55721b5156e14c8cca87d30eec1f44557a08206ac7d340f184e64cc204ecfad1daa06a482440219a263762006c09d004203c40af8547001a1a8434b830e8a8f1c8478e430f8e12056cab785690db61b7425140f1813a03c42e781d90ca103c600680210d421a5c04e854702be1c241a48661061e03c406083eb23661d1c2eb85312b1a485c4c6430f813a0d24384815f0a8e0034010810d27aa4fb404c830f2d820694b8d8535046615bc2c087168a8f))) (q (q (ReplayFast.packedGroup 6 0x33da020c00919590086000800b1ce2118400280090082380c2fe847f1c4e1a043b4955f0c0606dc71c823904aa39fc0b98e1700a221bc2dd92628037002465e400f801e1da40db800b0c621b7400d85110b3a39fc5a182108037002c2e9400f8016002454a400b8016016c36e86d3242e002402b85c1072e277a005c5c50b82172400585a501761b7c2ed800f0e9a006c9fb94e327f2021c110836080371acc264400f8b4a02ecaa8400b8b92003ca05800f00162f5c01080090c5218842ed85d90d6605642d3895103be006c0928037011e01a4045806b152e1ab41e88f9b1b7e04fa035cded1cea3a0c3d08d9480d3006c5eb81bb0012000421186d30c5218cc36f8283280e0d8c1b983770ec60bd43b9868100d200540a88da50f6e29ba007c00b17ae000421186d30dba17640b58569001e01ac7558455072e01bc5388a831546140409c8425085a363c6c6837b1b2501be0078021001602d405b806f27f21982037c5d90dba1b4c2b4806b1d5611541cb86290c421ab49fc93470dbe01bc1b080e4816f1b7c2ed976527f20d84a7140b59c9a0af4a848660801f002c5eb80210d66169c4a881df001e022c05a8dbf1f363d1409f40b58d6605ac00480010c5218843568a97097237b473a8d791d0638a46e9828b095606fc05c408b8dbe176cbb283d106ce04fa007c0090da618a4726800f0faa4eec3b1936d0ee501be5eb80090002108c6a885e31c96331c66240698002108c7218d691aa220c200ace6b1425002e55d82ff02b200840dd80090002010436986330dbe18842ed800b002a046404582f719f64ec4bb093d506ce129c14180691b42418408187470aba01bc41c80b50d02142470a89191bfd02d60048c15016e0852034c6df0bb64ec41b3810d001233ec36e86d30ad2002c0dd8001008218a431886330db21b2c12e94f125ba13bc1cb80b510ae0c240c5806908660c4c6e4853f1b2d02d600486d30c521dcca7d91d881171b743698021002a04642b48099001605640dd80010082108c31486310dbe1b6431085db0d96031c35680b506c6360c087822306d2022c3a392dd0f0a13bca8594f508b21f0c0fa800d03564f8c6e0410f80021b7c1b186cb1b06188431486ad0016002402086d30c661b644508da1010a305496e8e4b1bda36dca6581ab08b102d601080150232031c0ac86df013202d41b38479043a0cf431086290d5a005400486d30ee61d8c08785a7017e0474aa981e5245e068208ec6dd0da615a400084230bb23aac22a84810742559a087c6210c521ab400a8119001606ec00080410da61764365859f12a2077c94c93ed034e02141b8844f0e8e01a4a7a83970f020c4c3d1813d1b9102d60048633294602d2063c6dd0da615a40ac86df0bb2566c1cb80c706c653146d08be6818f00242fe8681001606ec00094d72abe0cf404293ed094e10bc28488330f4a1ec40a78dc9027a365a05bcded035636da05ad4f311410086010940b004202d4aad866117ae18cc31085a729c6077c1ae88a6804302d45eb85db0bb2169c4a881df021e049401b808f003603bc0ac81bb0012000402086d30c521b7c1f683eb0506008467d940306ca0dcc1bb8a0d0ec6541c6f785490ee61a0405b8de31afe0f7c6f540b7aa0e06ec00080410f0249cc2118575234202dc05984ab02f1008619e82831d5603bc0ac81bb0012000402084230da618a431986210bb20ae41a8821d023a1ab43b987630702541c2ae818d08aa152401085750b0653241ce857a80430084063418d8376000402081590aba188431486ad0846542ca7a839d1c61047600486d30c521b7431985fd26fa180c41a876905de02242b28411024d043e00486d30c5204741f6800f0faa4eec3b183090ee5003e36e86d30ad22f5c00084230bb23aac22a950b072e043c007411d8c6618841f683eb057208741a8811d0319031e0ac81bb0012377c1c880c71bb106360c686dd0da615a400480010846176408b8eab011a1154a858397090217bc2fe876905e2043e2ec8eab08aa05e43d3810e816b2aecb8b82ff016a1b4c36f8e51071502d60de81590376002400084230da618a436e86210bb617643a282ff002a15a408c836d094e167c05a86810d5a1da4aaf94d72b36021419e950b085e205c28483e1107206843e481b9012a07ca05ac6dd0da60bfc2b485db0e8a002431485fd0ee61d8c9a783bb037207946a280192b821e3c3a380b486db0bfc0dd80090002010436986290dba1b642ec86cb25324fb4aa88eab010a020c227860306da17e41cb93f11bde0c4ca7a8dc90a7e1e1a004c0090ba2000421184cd0b9200222f1c0011bea177c725455d8aba09341208e088abb38f411f8e18842b28f451f8a4529761e0c5204027a49a298a004c0090b9615742bf80270ece3a8431886dd0b3a0852266cce9099915ee71a8e1b0d1238f22aec5c10011145e55385b51515133601384c9a9c2000223cc5db279d06f60028de302023762004c009099a3c6423c808727ee133478c80090b8a1d9c3b680270dbe11e4130825b037a18cc31084c905721cb47a28e46899b4fe400480270b8a1dc438f8e771d0220646d844c98c621b742ce82ff10f24ebc285821593c239fa007ca71154610b45494009801e3c640048215004e1db42f786df06c20834534970b14c1085610a87710da6) (ReplayFast.packedGroup 6 0x194343823928da4c0c0b08081271e030c1628913091e069e4bb839a81af1d9c04a8b04811f022cb32808f01ae022c3b381a7196e038c3b38c610ece0a96640898f054a2fd20d3c5a70b2e1d9c04a82f1034616e464685b90996127416181a71c020274344847705be271c1fb8c2885bf10443ea82df09e90b0e000849d0332516c19986e50e2a0bbc1f882db05850bc6000849d0ece02542328733078e0fac4908199077a51ec17780fd80020fac1de83ef124251b49e681610112021c0408f8f08a2550433e829701fa16e464642ef845a22ac451887522c65cd4a3693cd02c208a40408f8f087a5b34161ccc113a6342460580ab1a51023e06b808b0ece02545859665011d0af6000832d28f6236a047c08f16110a363448476811f169c0818f9d1146458c2cb88ab10ea198c24e8733051a023c1f882b31c3a0af4b2d946d024a0584044808108a23e3a15ec0010be6266472f8e0085675584ae59551062a374423b408fa3ce4854047428d80021c0c081849d0e660fac4908199077a22cca3d822911fa51b40b080811f1e10f4b66825595da2c4c59680ab1695035e045966501ad08feb7386e915f5035e0458767012a11942d385970b32095414681a301ae318465b8c73056613f42db8fad220a43dc29f8d0e81af035c11f41a393e25d840d140d785660af406b81a713e2271c2dd83f71849035eae580d6857b0fc415e42b387b22f845f282b317c50af611688a322c65cd4b958c64851b00043b380950e660f1c1f58921077a06640cd947b051a318465b8c73045a22ac413887329be32044c782a58156328a146c3c7051a08fc07e8239271e0584a3640fd9d2e2a1c48980fd130e3982146c0d7047351b49e6823502c200dc0448d4281af08b4451916304720fe45cf80d72e4509563b38095161604e40818f9d1146458c12a91f911ce2c645868ae901562c7a12acaeb162223c459480ab167108fe2dd92c884731b9c05b891e82732c945998af1168204e409b85b51f8d085633186e70a421bf457e408b8116085411f8238849f0ed45b6423f8002169c717953f028d08e610a877284570f4c62042158002169c399808b0e221c2c18296408423294c1fa8a34840b55fc15241f38e1215a40ae8729033a27c44e3809f038a07340f941f5adce1ba454d41f38e0a3c820d3d2990e523ae206bc5bb0b722ef2045c5fd0b4e022cab785a70116035c0cb8767012a29ac0d3963901d658e404a84ec834f069c04541df8b6a29620d3c0010b4e1ccc2cb81950b322e344bf842108e6114a0c6c2292edd035e04585a7032e00041f585a70e660cac2cb8b8c8117000406b85a70e661c4438f870b0ece022c24e81a70a9214c4b34962f286a077c0f9819d031a027c07784f50cfa0dfc0fa8a6b037a0cac1a741f580ca271c07b8151002a02e20f9c49d03360ce410241df80020ef477241bd94260fdc52441bb802a06aa0dbc1bb116a06dc3bc8a7d045a29e20ddc6710eba29720dbc8b50ef24e0c53441ab943628645128a230dfa1ba4b5241a78002169c045870b0e22165ca2d80010e661e4470e819d013e12a2045c70b0e22169c045945f08e604a4152418d800255d20c5ced11f5243bc87984bd21e104fe18b82ea82530004b6c40b99ada3b4c2d484af02ea08fcb2e408b827e035c3b385ef011629ac09492fb031600540ac80b8831705ac0bcca1302e716e452e416b9db644347d990fd097a4422094c0010e22394c2d3408b800204fc06b87670e161c7c38885a70e6627c42cb87910116318463981291c4a0674769809d013e12ac26c8e8882530eb446d852b09fa038c04e408b80021ccc38587110f221c7c07b89f100ca1d9c2f7820f02ce067404f92fb13e235b417585a9013a04a44e3808b0b7216ec1fb8c3a8117022c27e8af8825300041f895751d7204a20b3c00128b505662dd85b91505053e3ad91e70dfa286c2dd8a82827f00042d387110e1604f41f5873309fd04f600085971d5104a60948139964a13f458b41298cc6119c320822d1156228c4349163045e479c08082490dfa23c428e40b99c4a046452880b9023b1d5437e8a5c817322d43bc80b92dce18743748a3a8233198c3378a8a821f2c24081c3d915c902e605c8a7c81d728bc072c3f51491035e43093ec818f0fc41a740b9953a02e456040bb94da29c44d18a768173190c45c88b510d21de434592e9058502de2dc85bb18c902d61fb8c26811f1bf459d408b98c22c445878b0d0b6a27ba005c6d5001501be27d824e80db1d94075400984920022035c6d5025101a62d18f6680830ad41464021865a264a00dc2eb14c5003e2d289ae801714e44af400987263602002c64f0ad5000e1fb88828003002c00084230006002467480048007173c0014005801600040028d75001239c425580032a86002c73b80011b6214fc00d40098ba2000a002d5930007003c2e5800b0002108c674800f0bb2379c738800500423a0473f80412e6211c4036844f0a92372c2688eab02ce06fc00181f3253254dc342400382ce0004230800500121f14001881f0bee141a020c00b1cfe18c474080011ce2118431486211cd213bc20984d300821a043b486ad0a0e110c0db8833105e179c40887971c2e109c67c822b0b720b0406b8d908083002c73884d31d0200042118ce9001201046638c7d085a)) (q (ReplayFast.packedGroup 6 0x32d464586fd18de317463e8cb3110a5b420d3c1a703570c8c65941a7996a31bc6458c5d18fa32cc2dd866f0dfa19347a340b182e602c458341a395960f6c58440b1803605cc00085a7009220dc33a849d0e6632d40d18c8b0b724a6462e8b7518fa327c058842d1dd1068e32a922919e63874acd93f0832b33742dc8b1c832355546c3418b87a630ca0b9c7710035028694c80a1234e5b3a0b6c663096608b20b5d1cd164d052e2d98edc82072c142d991c701fb493465240f78ece025206bcf7d2be502ee05c8aad0b5a2ad205cc5b30b722a82025d1a70002041c16b401b8002006c02585a70ee6165c26d94e2814b029479381c3037e3c42057d56f0129029680d906a813b08b411596e6811731ec9748c5a8097006c045966529c5006e00d8a67003632b42d3804b032e55bc00c408f98fa04dc5f84053862a023a025c08b003600042d387730816014c2a4804b062e59140ae815700fe0bac1f58729033a05b4047809f284a4914077820501ee0e0405c407f80021be4b6c40538ee6102c2d3807f00a60fb41e883152aa2023e04e828d1c01014e00085a70ee601fc38380530ec6187c31785971de6136c1f595dd055222cc19b82231332095c49140538002169c3b9807f08161c1c23287330ec2165c2cc8e1d09b60bac1f5808f1ada16a4769809d1c021a2423b87d5271e0a54a1280ef09ea4914129844d01ee0d6c0299284811f00044cc86f90f2101fe38395af0df204f2032cc2f165a1ffc56e401b811e29940458767011e29ac2d387332cca019429889a12cd2225c21e814b0dca029405783c701fa0f1c03f844105b6558400d40af94ae29a452d8a612a52353a052c43d07e201fc16d8a6280ff2af43798ab880cb022cb32808f1c7e1d9c53585a70e66165c052814b0d9e1c5405793cd06d202ec0cb8a4900ca296c52785d514ba29a451b86fd0f1101960cb83eb0372019423280d727da5d8407689dd1ab601fa05dc5a70e66022c3b3808f14d6165c052814b2cca1b3c38a80af279a0da437281250b32058404093ed0176284c08181bd149e05cc4f44103878e4cec7a240bb8176062c07ec1bd04763d5a05dd6650cc638fc232873307d6066c05d823b145e08e408180fd14ba19cc2dc94688207285450c8a25143e28842f88d4e817759941f5819b08ca1ccc0d580bb047203f448f82db0b722a9205dc1b7145d02be03285a70e66165c0a586e5024a599423283f103c624841c08161010e02049f68d6d015e02ec1fe801b05b629a205dc9212aa60c6c0778bc5119228dc943835e815f06ac0b585b915560b6c55240a5acca1ccc05281950322065c05781e92532035c52d81e700020f4494c83eb0cc651ec1d283a7066a25fc2508223149e0ad417b88b1088e006c2f888630175035e1f5818b02d60394517963903be2972063ca4b149902beb3280c6814b02bc0f380010e065994a3d87150be60e941998335101206f41f589990376088c052809f03163d4c1e885bb0b7257743368a82815f11bc381966508ca0fc449080d72cb60e341b48f91015e06ac75c82e5020502be0008921142602bca1987d5056a3d12057cce11e0e093405788c9146e362c6ed40af9e0e35846ac80af14720e6428191c8820700041f881ab1d7250cc3ea816b1bc20ad42dc824e81af00047a040c78812031a047c08b0ece169c04789a12cd2035c6589665020505a61e98c308207003409285a70a621524232873302961c5403280ab0206069c29583ad05d607cc0ce87290702083a081c7330a62052c367843d07d624841d693cd0a5608a416140ab801a240c5a88b2f162a040c57780ab1699052e0008f2c81af022cb3280d70ece32dc63080e30549035e045966501ae169c04789a12cd2022c00085a7037210f429885490e66052c0d185bb046a07cc19995cb267651ecaa88f45062a019475a8ed30b5202740b484ab0d6108d600085a70a621cccaba86e50469083e04f820e846b0fc411a825507b20b6c5f6423587e208d412acca10de632a211ac2db04a9052e000843d0a621ccc1e383eb1242066c199947b279a08a40a586bb12ae08d41598ca917560fe414c42b3845a22ac43a96cd04ab326c5f68c7918b225c4055414b829608b412a85bb18e109566aa8ca8829722ac41688752d9a316463585bb0911035e2d3808f2cd2268404587672cca198c2d3854908ca162c006810f0296134406b81a302da16f442e88490af244142d4910f2ec21a24859414b824a003408786630b4e1524232858b01ae068c0b6814b05660674394809f0b5202742bc884510b616f427e84d9161e3be4573414b824a0dcc1c0814b2606027c171414b80ca119430881750296083e07b80ef0171052e9f6976101da2f1428e910521661a2488740d78002003421e85310e660f1c1f58921066651ec9e6822902962c240068f9d115621d42f688fd04a9023e045966501161d9c0478cb10b4e035c04a84650e66083c2cb82df034e16e42958c0d1a66342c66183f705b9069e34381a685bf000424e873307d624841de83ad033251ec295870311663f3c114816101023e3c21e82c39aaa3292107c5a70116023c3b3809508ca1ccc10786870b2e166416181a793e24fb4bb080ed000227c404c870310121c5403285571226069a161c001041e119439983eb12420ef40cd819928f6) (q (ReplayFast.packedGroup 6 0x324c11688ab114621d48b196650bde3244072d2150bd60fc41db40c781ca031c1ec8be902962fba072c00103721c0446c80e5018e0f1caaa8945013227c4a0593f9093d0396000870111b214d4299832d050a1cd40dc80c7078e555450889450322026430f969513e2555ca9640c7818e324c11688a322c63bea063c741029603f2058c6410cc61bdc6154015996e009c008859f002a326414788a3245a02c458580c718e6122c44b85250b25031e3b992bb01ba163205dc85f2d0102c614788a3245a1dcc0dc8ba318e60684057c0010926194c47c967a802b009c008859f19321dc46588641002a228c0578b0b190200341a4815f074630dca2a83f12ca902be3b88cb10c82005445687bb114648b4454883d115621a42a484a7174631cc4b58c810a521ba4ada898f1956184c05780e317ea04dc59b81b10a86118c0f681ef0a3a1ac42fa868a815f00043208015114622ac64081b9115a1eec38080af1c4a0f6caaa88d916f2251432d80bd2cca20acb4a40afa45a56d43098cab131e25ac5d1886910d619042538ca30be25c2c4d2868d0d1610ac08082432b9207b409a81b0804f00442cf8095015e1dcc0138cb30d0232540588b3f2be22cc2058c0b1191657c4b948cd8804f02545858c8f196e0a3c451922d193216b401340b1995a19d40008c7d157e062c90981aa815f00442cf8771016232dc64b80af195d02c63b88095016202ec6498aff02e619046418c772e461ba499b40bb8206052c11f88a322c65b7c57e40b1812a2c2c6588641191e32640b58014815f2d64646405380021cd4b694027a6ca2c9c6874015a8763202008c0150022006e3b38a66802300442d38415027e004400a85a7003629ac20a842300a6009c0248ac514b602bc45a877925d229ea057c0e514b9009e56285fb015e04e445588a3104e458c05880bb004e145c0a191f9151902ee2fd849d2c7213bc32f821123cd02c645191631156209c2fd80bb004e053c06380b107ee286a05dc49d09de197c33e8a0f23cd009e08c80270ea9014e00880150b4e006c53584230ee2014c5348a5b017622ac451882722c6049c08c811d0a2e295c4398a58829f04643ad91e70a2e1bf40a14127ac72298c075921480a71dc42d38a6b084606f40298119029e009e45c88b5104e1de401380bb14fa2a3c4398ac0817702bca1d402794de2a644398a808037000400884150b4e006c2d38197017600545628015004e049a0a1ca7110e62a0a09cc73903ea312a093c0bb002a2b1a05dc771002a29a4008801514d610542d389a1032e169c2cb85a7000202bc39984150666516ca3d86e5082e10ec39c80850112228c7c780b922c604647e783f1029d02be320864d14f1028651085b3155d022e05d80a1144d005600880150b4e1054b22808b032e0062045c0110116000400880150b4e1da43b38597082a59140578707081656bc911833309b622cc1df83ef0c3e0aa409c82b90982020c0408e33024e1aa209cc40b271e491405c89e4815f1be400087310ebe375200ac5a7015e0052055c52b2499014e20a849d1c3a5ad47c7401580a60054583407f8002006a029c0110b4e10544d080f70116004420a85a7134203dc00a80530346050c08740538b4e005400880530b2e00042d3814300fe10544d080f70e6616640cc80ab077a0eeca3d8703071605e40b040ab8332268407b8b0b0ee2069cab083f10156332410a8138834f13bc278861f0cfa4a649dd892282871ccc1f08597033210ec0a182bc80a7169c2cb8001002a004420a85a7134203dc3998771084606dc0ef83ef034e554419995cb171a014a0efc0010e663e320dbc0010b4e1ccc7c6807e834f2cbc5a88aef167a2dec1664015802206e40458011002a1304042843a802b000400a8011034e09cc2d385990e66195431d86970372066449182b907c23dea0d3c0010b4e105402487710036069a0bcc089087505ce2dc8c8280ff05140a3803300fd005600880150b4e10542118caf18fe32dc3b986631342323437e85b90eaa22e44358ca9134a328209fc70928bd02e6092931528be058200ac015002206e4045ce1d087101fe0448434802b00543b9401b95525b6200ac0110b4e0eb400a852b1962022c451916301f900562d384151342108c320801500fe0a1400d8be118a60b3462a407f8b2e059a00dc4150372108c37296e7082e10ec45588a3010a209c8b18f8f10e65cd4632401598c2320497488ab10d632ac4d28ca2802300443b4801a8023006c00a85a701721dc4535801114d2296c52b86e90c9a298c90c807f037902e62d38015003629ac5348771004e296c05c8a5714ba4ba4451916301cb47e452c40b9ac72295c2fd92e91146458c51796a7032e0392013c02714b502c62dc91f9142d009e0bc8a5725d2228c8b18026814302e450d85ab1439005600a80110129005600d8173016206dc2d380a1002a068a050c1df196e000409f800118fe0f1c18b95cb29c63d145f98bab245204dc63880a10b765b1a0efc00107b20c5c5f841b7836e05cc58341bba59a351a0dbc173196605cc05885a7036e000411888ad0f76228c8b181bb03620c5c04741bb994e5b2c90a41b78162169c65b8c6100020c5c15240b182e602c458340158caa0f1c00a810f03360664999920700421a5c1ba89232d760a7a058c0b102e6) (ReplayFast.packedGroup 6 0x31847f48019112e057c33587090656046429a85330ace0fc414681ef034e10e421e8607006e119413a830500860aec077938f27ee0a7c17e89fd1ada380423783710b5e35bcae48241198e156a106c2f505be0bc400c800d00221cbc17b83e70eda1c2419581a7041a0bfa182d2992a020aea17fc8ef193d0bde16f82f10032003400885a10e5e1d34384832b03de069c110d71b04410bd663e876d00210bc600882df0eda1dbc178834919150bc66568b5919690b7e008876500220b7c2d081a085df1db453342df8022169416f82e38eda317216fc0110b420b7c3b68c950e9a121c58383ad0b6616443be88bb249a4de44d842df8762004216ec09f23e109e635a827907a90b5e227945e832b18340ca42d5991e16dc639410982124bca008c5c500210b362d982c38b5e2c92000c0010ccd0af600086928567000432b42a58002128a112c00104490a6e00083c88533000423d417d800205f214bc0011f190a5600086d6851f00045c6428d80022d7a140c0011c9d09fe0008f7284fb000478d425580022dc2129c0011bf5090e0008c02847f0004a3d423980020b5211ac0011e3d08ce0008ea884630004abb422b8002578210ac001052d08460008e32841f000414d42058002587a0fac00106f107ce0008a0883df00044eb409b8002026a0f6c0010be5079e000884683bf000418b414d80020532064c001019106de000898c83570004b1741a7800228420d1c0012425064600091b2831b0004452418b800250c20bcc0012c4905b6000875882d70004ac54161800245420a7c00111b1052e0009068828700043c8413f800255b209cc0010ac504d600091bc824f00048be4121800250ca081c00128190406000838e81fb00048c040eb8002048206fc00123d9037600091b48177000431d40ad80021b8a032c6412dfd005657b920f15f10046008801500ca167c52f406580ca005400d4065802a29a400a801100ca296c05d8a670ee2031c37480ad0b6629945318a1305b6575c07540bb802a019405d8a5a818f29947ca8a58817757c452e80ad0b660d2450940ada65a1bec531409dabe22972032c01514d5009e5169177148d005601380150022167c2704027802a00442cf802700ca02b404e8b08815b00042538b09001a1d9c203832d26661da4383834909b6102c09692df062a14ec01a841d08321a942fe835903c2435486790cb218643141628c1a80cb009c00a80110b3e0194274809d80321034335406580021c1c20087692a8e1d9cad783c700ca228c9168b07001a136c2928593091631ba032c73d045a312a013c0110b3e06e40d080150022009c383859f0372100419995472aaa102c911920326061a94a058125006e026426791c318e22eac2d880cf1f863cac0d48e94804f00540138065015a1da42058c7d013a228c9169193174602ecabf83f12caa30ca056c0650ed202b205dcb9b09623092056c40b18fa0274451922d23262c9c5cf84b11851027604e816926e501963b480ad0b62019463e40ad8e0e1004aa38c6e80cb1ba49b2877d115a4cd4b738c9c804f1d9c00ac01500ca32ca00ac0110b3e00540328c96802b019400a80270022167c06380bb01be02b445a920901b902b66388b090b5e02b491540df81761c04584800d2bae057c19583a32cca0e34b8d8d2c81bb31fcb588c70818f031c013806506922c22063c065002a02ee2d980bb116a48249b28c7e817716cc7eb40ad87e219aa032c0110b3e02b40328c94815f05741194065804e00540568065015e31bc80b8c32815f02d41a48b0680cb02b4008859f192a02b401380150022167c03288b910ea02d43b9850d087a112c95d80c7160e003406e8331194e5b3411480bb0cd501963b9844b257602bc07e80b50a1a112422586752576194c249870900ca25b406d80df02ae057418580371e0214b4aca406580ca4a5c90a40af8002112c33a865309261cd431d827d04fe00dc0c780ae81fb0034aeb80dd06621c24335889702be253442f82812cfd031e000844b0cea194c24987350c762c1c13e827f031e00da05ac5b3238e1b22058cd192d2902b600a80270022167c3b880b1016a02b40638c2b15fe31dc3ff81191741031e3b880b1015a16bc3b880c718622c1463d8c6d0ffe575c5d340c7818e03f43358409185e31e43ff8ba481fb0034335815f0746599419583f10bfe17bc0c640c78c8208fc57a8afb11465954294922d0b261d4c58186170c02039471540ad818e02b41a48b04815b02b41a4823f021e039458140ad845a0d2445687bb115220f42a48afb0dd214a458180e515ca04dc59b80ad0a8503964519163115621d4b3680e4816b00442cf8027002a1dc405880b501fa040c0808b45189234443ff8bcd02331024335410182da0fc43358afe81fb3b740b4874101f902d6008859f004e00543b880b1016a031e1a48afe816b000439a80110b3e009c00a877101621c0476e80b5078e0f6c1ec8b7317de2c1419688d916be064c4a240b58e8249341a48b4e8163031c05885b3016a312468883f711a21ba430786150ded02d63318641185631dc37486f6816304046498103016205b437480b482070f4c6154101a2f2052c61840c7818e16cc2dd810107b2154c5f48c7719264ccc37483f105b63242080cc670202324c02986e719222e841fc82da8203))))) (q (q (q (ReplayFast.packedGroup 6 0x2c1c1fb8c32872f101445a8801076630ca16fc2df16450dbe1f283c705461db425383b105c60dbc1f88397080a2ac42d78a8c872f0fc41cd8a2f08120dfa1b7c2a30eda129c17185cf072e27841b78709112e057c0fc81fb09210e5e2d2876d0d0217f46a5915c855b02f415680372b2a19fa171c39705c50e6e45a88011492224451b437f86fe284a1cbc2a30eda299c006800e86bb4f6cbc142a381d612fa150c2a105461a24ad34331992616cc582431980b6090a0a8c151252e2c2a121c70904850c362bf8304818f031c534430b88ce11ac8a141f58afe05fc0fa40eb8b8a17242e08304815b03ac9834023804602b211ac02304690c1601183048023008c00842f180460bc20f7c02303dd03be01180ee8087008c021424180460902131c0231e1d077601181dc841b008c4fc41b780461f5a0d4c023237100860118020834b008c0db418d8046481a0a0c0230ad90336011897e8187008c4be40a5804625d2005c0230015028e011895a811b008c0c6407b8046147a03bc023066101d6011895680e7008caa440718046254a030c0230efd016e011894480b3008c20f4057804624e201bc023006d0156011808c80530f0c4444025aa721552011c0230eca00940a08962804b009402a805b01860e6a012c0a51322028c8fc88b9105a015402d8057018616d41ae88cb001a0a1401184f102821db403d802507c62054a37854f09122552012c1411229008e02a805b018613c40a08029119601cc038807500ee0164011809511e623a4487891123f222d43bc96e70dd223b2011c8cb028200a4012802311e603dc4ef4025919600a402a805b018613c406688e8804701640a080970052030c02d80250046015403088ff087e0e640d2914109fa238c2cf819e834b030c02d8055076a15341e44061819a232a02cc061119600a4482800d0282016404a414180b6015c2b38029034a050447480c300b601542e083988283030c18640cd80b20032061c0a50186174469e40c3814a033403088cb00e601c403a8077001a0a140a089eb08260eec061852328de0f5404a40c38b8a008c465807100b601545fb80c30829050603088cb00e201dc0cb80190616556429885bf0ef6148a066c07300e25882052c02911bd028e0308978805300a4051830d00b606e40388023041a030c38c85d1035100a6051805b00aa06e40128023005225cc0cf40298046232c038805b0372028c10680c313ee0c3402a93b300ae05042b38061005201dc06689d913ce16cc4e6817913aa24c438c843513760fe42e880a51c420e5c29e85a105b6278a066c05b01460c340a08057019a171c80291450aa24062066c14100b6015402b80a51f6a152c2a681c31e19028e0398071004a008c13180c30146033420e40a380b6015c0a0856701460edc011802503720672131c1b9004600940cf81b900e601c42cf81fd00ae015475b4141837201c402d80230282083418c814104c6556420380a38372028a203c14104c6167c03b8023092e01c40148407086e204a203c57100aa015c9a6431984c601cc03b8a0b0ece1622131c1b9256505060a080cd80e601c4066414180e600940a088cb0046015c02a80710186170471040a3814626dc2db89e680c301843b484070e6e232c039807100b6015c0fe85cf0ace0252030c8cb00c2008c012819f0ed2101c39b841880c3016c02b831900c21da420387371196025446f4061882e015402b8eb70b32098c030441d828206a2030c07100b6008c02b859f01861c640d484e700c106a64658025004606e40ce805500ae335c06b89f103520eeca3c4419812a0696465800d004a008c1a481df0349105e3b48990882b1c64716441380e601c4012802300aa015c03a8077033e388c4f544078ede26221f3c46724c50f7e331868e87ab172c185405980b2015c383840d1fb50f4e46988b8876f1c1c20083b687931afc89e43b7866649ea1dac05b00aa015c80784d91e190e6e2788958873313745ff42e1963a2c3458c82e1163d0e5e79181c3037e3c2a1c8c5bb0b623502056c285066202b21b0c2eb06c229a21c7c6710eb90d86175836105d628da0f8c4ab03e108d624c802b05e202f411a437f94d6297c2ca8a4886f704e490f437988ce507a1b7c9f52a9a2ad42d88a9086db050cb114361879a29221afc341146d000632a800086bb1fd478a435b877657321acccd3199e2c5c65c8bb90df6387a1a7c64d0dce1cea191c36f0ad1018e0318fc30a7e205218bc3f514d50c4e2bf92e68617015c9604309a62621fa182c0430ba50bfe34b80ba85fb003400c832b2d0100463a685c100210bde2fd8ac685eb0ffc85642f397a252545ea42f184ea3ce216fc5b10b6634020b9c1731465005600a8afe85ab5cc4278420d97ee510c977409d94d6297c04e8a5a818f29ac0638a5e82e708340b98c9884831704021420d8b6616b464740b7816e0b520cac2f3032a0bcc30685ab0b662c6a06ec65501b907be49b8ee7006d04662d9811922c9069e1fc8b9882331df445d840481df1c044a2814e8087010c00885a10909010e008876500221dbc178804301de299400885a50086295c33180110b420b7c02184870c86214452e866b02320fc45178a4904d221f453140ef94d6010e008876505be003400885a50b421cbc10682f70cb20f9c2e2876d0ede) (ReplayFast.packedGroup 6 0x9fe844911322163ffc87d91012f0210c2027c04f1acd080684491072226442c7ff8ed901f6141c123820084db328c64c8c8124923182135c5c3048100c601580310e1202ba12fc15f28aa003212ec25d04be16cc2dc8b8084bf2e1c2d68b8484bb2b4456785ab1599009e5358a6514c2298c52e80270de504ee1d5924504b20ada00ac015161103f6142813f053d03a6074867501f903e607c80f3027503e679f80f91d11093e1278c8881c30384716402187c20082064c115019105463a88150821f003408742578e6a100a126c45d061507860f092f0836316fc0d84219866e00c409286a4842f05dcb394213a93611f204dc09b04fd01de03b8023051a016a100d41d1065076e36886db0ad106d608281db10e1020e04193dc81ff0d4c0da40f584ae3f9c14182511fda09747fb82a71ffe0cfc12f901f010e02649fb8f791abe05bc07a901504ba3fdc12b8fe7054e3ffc19f825f06ae36ec5f540f588d2246407a80ff1e263f7c0eb8218836b580c381829a81931a6406484b5052901f6085807c8363171c021418d9a720c720b5c2cf14c904ce52d8a5901a247dc53041318b7616dc55640dfae021f72068c2ef14d102c6558876d1565024e29c803680db05ac0c6405383360082013ca59087e298a00ec58b003a0b7c535401d94d600743b7806d003a014cad0800d004e3202029c01d0e6a01b41398161001a32043b7802781c6009a01cd5550445009e65b8b0b1e0a31ca00ec06d19022fd400e83b1196218fc2948a6b196e003409b83d926224c7c58588ad08460d343dd81b118e607ac1209788803b32d43b68b7900722fd46408027026e034418a92ed07de0074b194027945e2b0c5648f5b00a6009a033c0eb1f61014e3f2864a80732fd4640806d0072014c2fe94e314d6539c25b40538eda00e65fa8067190214a40368053189a313c31f80930cb629549aa813726224c7c01c88ad0846122c3dd8c3f0a1602c2049cc4f16ca0ba42f88c2e80a72fd464086ed00da014c65b8647012614a40988a91026e4c441ec931f115222b401c8423107a1eec2418543036a06c406f8571015207ac02186788263122c0984093996e191c0298bf5190204cc0498b7c8267191c1eb9177007222ac245886b19fe273c67e4093ac221df445680928263572c1e3803881274c44013405380a601b2033cc8100da04c4535800d15e62d4c19083cb00ce024c56888a3255a01a45aa4131875a162c0dc81a0812748b48c996272b6901b66408c61085a14a4049806d026229541d98b368263318421684870a520a4c03686ef04e604cc42a88530efa21ac41e88ad26c2084c2a283452ed204c45644133abd23182098c3e50cb25792049c20100da04c42ef81331076024c65f8a7f042714a459b4093826620ec41182010262177c03682130bba00fc190829305061bbc2438c810a524e3459b88f5042e150425680fb068a11ac46a878124e602cc04994d082673204036962b232648b465f8a7f2686186cada4131869e186c098922d026656d465f413391de3202098c34f04d609b4307806d0642080437788650f721fcc1db85e5133a4d842148425153e272400683cb166a0d2c1a38133026209343ba8fab0eed0d3e03683b50a52314c1dc88a3069e347c3b68d1c87730ed4294806d23264d0c54f43b5876a01b443283b726c20ee454f434f879a0d3a1dcd5e3100e4d0a1dbc7f3064232fc53f83cb2ebd0ed60369193268629fc0369193268648b4af48a9e852729ac0368c6119020a4c5bc42019902318403691cb10da20fc2168529166e29aa036cbf9181201b48e5962b10c901b65fc8c0900da2154af4406d98121bb4324842d090e250c4a3886b104e4d84256938d048e03ec234806d04021f343c08217076758ac41d406d981210b43248827271a121c25680fb00da1bb44a189470baa25ec34184d724c6085c91e883a842f14a421688f502e21502036c649181210b42438943128e45943ed92492e722154429877d048e11ac413883d115a12b49c688f501f605c43c087cd04021a0c0369335184108061008909042d0e5eaff95ba86df0ee45b5435d8eda31f2171c50522210afe8039734855b066c03a41b381c202fe79481cd256901a62d282a30eda129c1d882e300d20ab4b5780bf06ba00340ca94e30ae502fe15680bf0b96146ca3786cd0d8e5abc1518569112e057403e955527d651f205fc2ad28de1b3436396af00d20a8c3b684a707620b8c182836f0afa02fc1a4815f057e06ca05fc4a707621db403482ad2d5e51bc18282a306de1b34363857d0cb2169477080bf240601f4a58812509290dbe17186810cb23a34742835d001a0b7caaa95cb04460c6cabe435d872e296a156c76d055a299c1f282a305bf00340d042ad892e16942ce85392b1a196434082f1094e0b8c44582ad2c15056e75b8a1280d31694151876d0cb2056c24b835d0b3a5b041f285d12b720e5437086d50a7201a40ce80bf03b207e40ff415b8b4a1db425383b105c60dbca3785d10b9e0b7c52d815b072f27841cb415b8d9a225c0ad43978cc60bdc3aa88b524122ac49558a8c85bf0a8ca7485a50eda129c1d882e305bd056e36686c702b615940ab948903fa02fc26342df801a2fc463e8c9505be5b921b7c3e505460dbc3b684a707620b8c0068bf1192a0e6c16f83968737)) (q (ReplayFast.packedGroup 6 0x88c02c812505720a3c1f78f4508ca17a410040a1801a044cae285c9098e367421b40718dc20c8a00ac00d01060eac03880c503fa044cae28073002a0034aaa80a1077a24a4ae285c90eda08fc1f780591c1e182200ac00d018a01c404183ab2b7607f408981052b8a01cc006955501420eec1df83ad0ee2020c3b385c928e61db411183ef0572524c33680f305620ddc00a801d9946007464c4015898e00541fc80fba00644840e48f5081e7131c00680f3021a03ec5cd85bb0b623262079c4c7150a423c5da40c580e2003404183ab01420eec1de83ad078e24a4add81fd02261dc438181052b8a01cc0f587670e2a1724a39876d047e02340948d9d07de002c2cd88b31c1e0824304863d0cda115406280f301f605141cc8c73057e2ef20a2ccb717960d649658997228103ee56c8ae315aa2b5c8fb8ada81e71db400680f31cbe0a4a079c76d001a03cc0a28e9e81e70fe405b8a8518c103162958a85018a2edc58a83f9196102863b683ea80e353a4006892901060eac0fe81132b8a01ccadd807106e60dac05081a11de63874b3485c903da1c84a39876d047e067422882eb1c261824111827e81430034add80830756571403981fd0e3e044c05085c90eda009c7a285e88143572c082811300e20dcca74800d0ee21c0cae281eb0b921c843b680271b3a3d1407980a1289601d2050c45109e20282079d40f2bde113c82a80a184f2093c26a8ce280e300340509175125207b42e4807127d5028638a800d1c3a5714a74871f12521dc4381808303d6050c050819d07521c842e4876d1c2610d4058c5e900e9028615a95611de6088a03acb5d2f02345c6028b7f075e314a01cc1a11c82027c6e14007aac2009c08587350132564c0f387b503b253ac0fe95c5031217242e88d9d22ce00e40cf803108a22fdc0ca90e921a209247b481a922b20e648a580f3000d00e632d84372cb1009e15a8bdf01f6009c01c81990336065c39a80eb0e421c4c386857f0b0e167411880210dc24a5201cd23104e6235c01380fb178215fc01c857122ce095c07585cb150a09b462a8c5318ae57c462f4039a2ce03ec013857f02e5009e0508273056a53741e280b103b203ec01383a30071009e0588273056a0284a6e83c503b203ac46b95c51b3a10d407d8735047e07b4387802717be0ca43d7810509ea07ac1f89167057618f412b819b00ea47ac92b802104065bbc062814589ba31cc96586e7243231aa062ca8518c2314c62a83590dfa1ba49ac40b1804e0c12050c02701f602c4050830481630ad4a3f933301624cea050c1d9014102c635b825b2cb50286050954311b5028615a8bdf014200e60418038814303ac1b4859d23d60f0436a83950719009e2e8814501f6459c13982bb0c7a5b3c46b8bdf06520ad401394412cb60f141f881ad02b61c049738565029e15a437280c503c61f84b7780430b3a38b451b8a6b142628bc1aa8127014216cc90c80b0835b59941b4415b97be03ec0a28027288209cc021859d02b6143c15a83292cb60f141ff841b244e3cda0adc273028a03ec013965b078a5b3c46b82b52e020ffc9c08f36804f03ec8b382732d9e235c15a829d29ba0f141f8804302b60e9c10688671c5a009a0add4dd04e60f141b993fd018a219c7168eb707fe284a0a2c2b504e65b3c12d9532824f3f2c1a090e8821b32c4295833080eb066c03a85972b1903ee8b382732d9e095c3b940f5813e3ada06bd5f319be3bd40df80d6819303ec75140b383424e24093403f807e02cc3ea828a807f00fc059c19b033251fcac68036807f065c7ff80b3007e3de406493d51d5a06bc50982c90e463ada064c0b3007e065c7ff8dcd01ea3f7cadd8111030e0b240d68ead0556081c14082390d2e032207ac03f032e07ac362815a807f02cc1e1819b1ffe3734aa18fdf028a06b475693d5021a0aac1038239007e032608680f5063500fe40e8fe7007e4f546e6810d1e26013c340825301920af480a8e3b203e54dc8e1824720324f248084145aa86065c0ad40b39fe6051414f82a7016505167f98f13028a0a7c14d82c8828b07dc0cc814483ef3fcc789819b0332008415b95431fbe0dd474781f6856f066c0cc80210daa373407e429f9ffe3fcc0cb81ad1d5a06a47ef829f0d8a3c4c0cd81991b9a0adc9f68081234a051c0a7828503ee04fc74741f786ea07dc7fb42b78d8a3fcc1e1819b0332196c15b88671fee3a3c16f81f785060cf40fb802085bf538c36241a9aa8606a47bc428b832e3ffc6e681211d5a0a2c0d6c1af035a3de4aa18fde85173ffc7f981971b9a0484756828b078628a446b96cf0652295c5308a6502660c7cbae8a5a85933fdc7ff8f7911b60d7a153cfff05163ab441081971426552c75b429f9fe63ffc059828b1d5a205c04088211fbe4fdc36240b39ffe3c4c7f983ad033602cc7ef829f14524fe436240b381e6550cac78f791d5a06bc04884f301663fb43c9880b07ba0cf41a294831fcd0a7e0cd8fff1fee0a7caa1958f1ef2236c7568341035e28da14fcfdf14523ffc36281ad1d5a511c40b41f7870646bc7f687fb0fde07da14dc3fd06e228bc1648fec83533fcc78980f3009e00f47ff810b0f6a564c7fb816f068209249ee839d08ae06a480c846708c6405425d9008852b57141f78f452f02480c21a429396022c2457d8d4f15ed) (q (ReplayFast.packedGroup 6 0x269c20093330ed203ac3b38731141a0ddc20595af00e6077c18a8353060a3afc8ce81b3003d0336200840b135657ac06640c59c5a031450940cda37e0d4427b409788160d2419680972d26034cad7401f945e05ac54b801e812f10049998769019a07a404b83052b7e0c54ad7815501aa4fdc70340ed8bfa539c87540d58ed203ac3b38377073e4f148ce82b1145e0bcc70640978ed2100499983150eca063ca9c81b9065a03ac39885cb02fe025c7088e370e0e56bc0a680d30f8e0ddc158839915bd034e383835105525dda066c7690ece54e407582dd0ba60d2404b8cac818b0c540b58d2a8123040443c407d8a8e174a039c559048501be10c885880cf3d2c77f83431e65018602191ea80a34854531404d824a075403e839480832c1c3b88b01009a2c240208af715f62c1472f8d04809f002c0b34015830e0052020c04109d22c2a020c04d1612010457f8afb0dd22c043239335262e22ac57c88750926142c581921900a2054433e83091cbe013c582405195f60134584804115fe2c0432386e9262e2be4581921907e219a42858493266a22ac43a805100c24ccc1e395a1160a397c76f83090cfa3742030c051065a2bec0268b091602191c3748b0324320fc499d80611596013458483db14250186028804d16122c04323804115fe2bec2af8af92b422c243a886e9160a57c457e87730e02018458183f105b5014657d804d00822bfc0288ae51426538c087813700cd014639a8b091602191c1e392ad0abe22ac4518af910ea458c1f781a30316197c33a8ad3160a2c0c72f92150bd60b1c76f4041809a0104027c771160d0106584875115f61ba4aac8afd009e2be42da8040809f167caac87330fd6142cac694892cb219b426381e72e62174a026c76d160d01065858b09160a0a1cb91403d8d5629ca01dc5b10b6631ca004c00d0b9201bc0fe95c5010601cc00a95bb001243a4a7480ed03d60034b2185c90b9e456423381771de2434412481051ed21e343cb80910226020cae282e31b3a010489082cb02b60352004c00d0b92173c03a81fd0226041407680152b760024a74804f0a9200ec7dd911f21ba3d4488d90bb007a05bc026824901a500ee00695bb002a5714041807303fa03b4082811300ea173c2e4800929d2013c2a4892900f2049498a80c5021a03340e68f431eca3a4c77e8f63049200ec06980511d6624d479e8561068604d44148f3081a7119c275813707390336062810d001a03347a18f651d263bf47b1824908ce00ec57288dd026e1e1a066c0c5009a03348638eed229e0924180803b042e1a043029156819b0134086800d09b203347638ea51dde092401e846705f613acae4844515c9033626c804d125200ecabc87990f3a1e7c3cb8b8b101a203c2de858b034255549f5819f075a45d41de8389019a43348698379212a2f4c0c882af0309033616583fa818b3e948718f491d9a439c85381af09b2119c0b882cb21b235c45e9824b047a061415790eb21360824a6140798e124ed41c5404f801a4e040278079014307340e58f1280f30034583404f809e3eec801911f21ba3d4488d8f75217600f408d81c90a9a119c12492f680130034037807503fa57140418073002a56ec00685c90b9e044c08280832b8a53a46ce804102b60022020c92107760fa43a584111de609bc11182b8801300247d28ecd035e4362004c00d1b3a03b408680090d021dbc0508e9d216a441c7a6910b049201341f34009821a03b43b980790d5e089c00480cd086e03cc048804d08ca01041228d710f320b0406992ed0822072419985b307860c9401f82ad0702082a037c075001a07f4089810501da57140418073002a56ec2e785c90eca53a46ce80c5021a01bc49080a105c642d476c91071e9a442c74e8249009a136423381f12b92054c87d406f8b921d94205814700de02847a6814521e9056e268844f0731051e8688f6922420b2c5d4406f801a173c2e487692b8a020c3b294e9018a1814066810d00dd03367638627195901be0378f63028a446a037c03b0eca0fbc141876900de03340a28f431ed6092434489770605051600681cd160d033689195112175031600690e91e92429c0628921081643740e682cb15c1031605090d88163488c48e84f6814b04b493640758ece01d2050cf45004e0baa03ac76d028e00342e48d9d0ee2173cadd801503fa57140418073014224a43818113020a03b40f584351ada02c403a80c52aaa0684252822306662f4c06685ef0e2202cc052854901761974013892128da04e47598399028a447c8ac8f65039a0b820a2c6a30a3a05dc0b8961a819b00340419555044617242e795c51b3a10d43819441019a113c2b2410d82ee05bc7e440f39eca3bf47ac8f310c4a3daa066c00d03420ccc2e48d9d0b9e57141ca8195089a0e2c282892104fd031600695bb002a07f4ae2808300e602840f581050226173c2e487710162367421a870310c2596ca20859d018a0e542268f37071637e44908f4504fd031638182d680eb0034ae285c91b3a10d43b885cf0c5a01d42ce8861288101d6317861f001a020c0f595550342088c15c83ef052a3d14ae5807506de42d2058c00d1b3a10d46b684f10cda0314317821308a245ecaaa822305720fbc7a280b0818b19b4268800d1b3a24a427a8191290a18e406695551b56) (ReplayFast.packedGroup 6 0x38e00180e281ef000c07b415d80060baa04ac003012905660018f4482ab000c2074153800624820a8c00325bd01be001806e829b000c1f6414780062dda09ec00318bd043e0018baa81cf000c67340d5800631c2062c003196d02360018cae80d7000c65c404f80061be200dc0ad00360eec39980ad00361c5438782330a6205f41de808d027a1c8402083a7009e01ac06280130006080c1f783c7021e00548d587230fba042c5358a2f0ee21fb4104866d117e039a062c6bd199a0c12056c00307d6006a051c00307d5023e1598326806f0cec01b401b800603ac06283610e661c3c38a8721015a023c00a801b14ba0e5413c948901a9023e001870f0e661c540a1877101d6031405683610e420c14051808f001a3a2a047c0eb0e420e9c1d2808e814703ac399804d047d023e10680a308ea5e0404740d5af02296a062c0eb029a09643b887150e42065c43383a72b9656bc0b38129028e14dc1b98371018a005439187dd2b8a1af45098a2f14d61144278815901a90316182820d01465d3c94d8879004e03120a6c7150666059c0a3819b0a7214dc1b88037036e082a0a3c16722ea14dc0db414588d211ac22f413182b204c4548413580060f42099c003196504ae19a964882371034020411986421c9c45b88b5112a1de4305411380060fba087c35b0de904160018bc307b22e4a07fc6970d420642079c33307fa0e2a077c003192d03b660b800881cf29b40998a8a81b31c241c0856881ab000c7a780071e89034e17f82ba80b301644e580fc815f5554057819e819b09d4138831880ef064c077402d806a00b403b40cb865e0a3205ec23b14d502e600d95bc816314a42978c00811f2a640998c52810f0d240204079ac0a4382034c13314ad019e0bd80788037013400d401d8b7216cc641401981261dea007c00b00be1672001c35d0006006400e4003801e0364058866300060bbc043804100321db45f88c8b0dfa16e43aa88b7107a31f437881372a2a1f42007c0b105de021c020801901d61db438484df282231bc04785bb1f95000e009876d196a03ac3b680032d823172001c76d1916021c3b68003001e3172001c0d90cc60bbc04380410032004c3b68bf118ba31bc001806918662dd40338ba9001649b2043c0190eda011200cc2ef0ede03ac04382f505460a1406c876d0e5e0064384824303be14d46198b7518fa325413383cf051202e462e83f1135a31bc1b68576817300640ef815f065603ac42c825f0b9e17440fc81fb28460e7c2b3818d08da24ac15040b180260ec2043c0130eda021c65a409783be0682043c087012e010414280d90eda30cc645839b03be31f464a859502320f1ca378c5c812f036433182a3050a03ac3b683e3140a2014a37863d1752322c5ba8c5d193e077c13285d518fa231c64a408781b2010415182850ede03ac3b6808707c642b4502880528de0fc430f863d17521bf433185b90eaa22e43f38b7518ba0c1c68a82650ff20f7c1698c6f192a13ec0659484810f1db4619804105461db45ba88af14cd00763b6801d008a021a00ec0130039021e3b68c95008214a42d987d90efa22ec364407380e60e4467882cd1a0501ce5a382c316a901c6544811f01321b548d294e30102008440b406f80261dca033c3f907a60e3a02bc4970b3e196c05e960a809b1b8419a812b0185009602b9368803f004c630401b8e1206aa009c7650ece32cc205801f0036004c3b38c7d175219040208c331202299a00fc769002630c400d804108162e9c63d826907e62344532401b8026007c00c801a803f1c1ca8d840d002603ac246815f003e173c32880712e361a9200fc15f00dd004e009839309ee27943b487670eca1c1c20080eb0e62007c01281972e76102ca0581f30462034c4d58089010e01cc302804117e20e4c4f694e709c607140e08066804b100438380130726279427b876501d6007c205802502aa26acad7804d27ee1f1a026c76501d610040098393003e1d9c27b870713ca102c01295af07c201160068a66804b4e04043937e803f13dc4f2834926c612340ae940b2aaa488cad793eb016226ac30f8ebf04a20ae43e34013808a10049998025003e173c2e8876901d61d943b387310e0e57b420592232b5e034c18a8821078e503c6ce95c50106181402689e501fe113c3b480eb0ece539c009404d9b3a113c0bd80b926fe0ac40ad82f3177e2eec5d78d4f17850116012801f0ed21d943b3840b244656bc30f80832c06579c1f780b113ca13dc0268208804b100400f876703f207ec0ea80250e0e0ccc0ff4025803e075c0ea804503f61da4a9c84010ba203ac999832d031a025c38386a5069200d422a8024812f19ec8f14013a03e3f347b59157229a004c8ae4045aa86007a012c3990049007e00f876901d61d9c076401f8ece007caf694f3080203ac2058097008a00340c996a1145e039c1bb9679056101163b3840122be18bc30f876929e24c2420595ed06661c1ca7980eb25e601142468a0d0082539c6704045843253cca78819f2aaa026435296792952011204bc01f2b5e1d941f7401f812e007c066840b08024ccc3b480eb0ece1b0c18a8a1301aa1f4c1a98d6481ab56fcaa888170ba608446c48dae819b033403989e4803f025c00f80d3881657b49814073865a269a00fc0cd012e0cb420080eb0dea)))) (q (q (ReplayFast.packedGroup 6 0x4cc34d804504e645d41e380410e6a19f40388199033605ac02f81792ed6083c10a82ed1156228caca822910ea21a48b19735183201942f584fb03de321a038c045008204cc05a8c9480970114aaa8735035607140d7816d0322012c0cf406d802632d2025c62d03561cd40228121004209cc96b804b0572530c0f440458042011202dd4e305b2296a02cc2730412075439a81ab0136073412d8007282a0c12010c27307c2051402c82092eae01b446d809904e60f848df82850e6a04fc02d8375025a0084059406d80b20f840a2827304125d5c0d5932f01d6047c03880c3151101660a281ab07c21cd40df80ff01ba01b4918827307c246fc39a955500b102a61b9940b11b5029612c91d0814703dc0654093a346114c0428e3a808f024c46282c5250d00e609a8141007202a405d94e9008e38740d0892901460574ae2800902f603ecac980a5133103ee171814702a21dec07d41518d9a1b8436a853125b9053e012844c828f442c76c91011f623d343ca8ffe8283172409a40fba6d21132050c0fb01423da40e3901c827b0e540928531018504d60518047125202a4020815d026a1ca40908eb8805b0e040168410826b02a4a7180a301d638b208dcee3256a02fc0e581e1024502fe05f8ee281df061443c40d582f6002205dc189001102a605480ad8386299a054c0cb015214c4aac806901d61dea054c047149228dc0688013079a0dfa023c00d0196011c298815f01d61dec0a791ea808f004c00680d102ce29240658a6b008a070c32085e1145e050406340058082046c002804701520ffc5cb80ad184e30dc374814507460a1409a864107e25a94bb586fd115621a411785ef062630a2056c2f916c502a62048040808f0104204804101d605440c983ff026a053485a4005800a010411380050176051c1338645000a0eb408d83f10082198c11980ef008e0354245813527bd011e11980ef0cc602a409e804701a102a61d695d70a16043c0a280eb026a099c32280ad0fbe221c148899f015217bc2638d272cca362414b4233875a0464118c1df0195051e0028146844f10240a840058236010411384090462198c1f880050c820eb409a85e116ad08c62048d30844f01040758409075a04d40a681932169088e08995ca8253013c094402dadee00b206fc68101bd042e085802c81ff03fc01640d381a600b2047c08f0059085e34095e681d303a40164213ad0e00b2108c3270059031e34080c682d705ac01640dd81ba00b2014c029005901be037802c841756140164001800200b2104d6cf0059080613e802c83ff095401641fd84a600b20fdc263005907e6340949a83ef14540164049809200b202ec68100b907ce38d802c83e34aa401641e9ae2200b20f3c7690059078e41b802c83af2094016416d82da00b203dc07b00590756ac1802c82c3058401641cda7e200b20a8c68102a1071692d802c83871dc401641c18d3e00b20dfc697005906f634a802c83771a4401641af8cee00b20d6c675005906ae32a802c8353194c01641a38d0219fa0c9c6810629063e188802c831b1aac01641858a3200b20b4c5110059050e356802c81634c0c45f4037867200da02bc0b10b1d00be01780568073075c01c406f8cb601ba008c5c9002104de08182fc822b004c64740ed802631ca02dc3e100b5014e1f08052818b1ccc0a1400f832e003a05dc013018900f608a803c81570f0c24b87350175027604e80d0811b057c187406f805e08d2016cc7b00de004c0168cb1011a57c4649402d802600b4658808d0dd203b40558ca481db02343238c9c80df3224532808d00de05a401680ed07b22afa076c18d17dd01be384802d031a29946498bef0a6204dc26f80ed00de55640dc824100c20c340c28fcb09ca21e40e18da6831b004c658802d011a077c649969f0df63292016c02d02d3004c658402d94ca0104006808d0dd21d4404a81191926063463696b10efa22b4656977916e600b40b48898831b29940208751012a0234081814118621ffc5d34187ac2e174a0c2d4e31f1502ae04687392432228c1fb9163015505f60be8eb880c315fc030417d9e0e0d0406b41778faa009a0b7c25b1fa1042e085829880eb09dc13d802280cf00540338074829f1c242b785690afa4b4a08cc00d03be0252081c349012901de0a6814f0225016e39a82431182086c02d402d80ee1c0401640cb94ba004c52480d114d6040c51780cb156e28a2065ca490026040c517831704d229ac37e80d10a9205bc6e285b514b2296c37485272d4e22d408c88010ef228dc9748a570b3e5634b6d80ca82df03440098a6b0dfa040c5178a49136622d43bc933514c1032e32d873324da142c36a95b90196008a081c0d1002629ac0818a5f2be2296a081c733002629ac37e80d1149205dc532864102fa19f424e8a5b0a4e05bc0818a5714c217549288d050c0215c42f78a372cca30620b7c0d114b61ba453581352d4a03ac0b781bc82fb29940098a6b14b247e445c887514c65d5453041778ee2299a0b8c01314d505be24e917b2b1a5c7a0a2c68100dd02b613483f50ce21d5a049c619028a09348a9402d8e6a0f84016407380e64064802901c80e701cc8ac8551228901ce802935280471ccc049802280370e8c05681970035000e0018072818f000c063416b800606ea0b3c00306c1) (ReplayFast.packedGroup 6 0x173c045401f8142010200dc023002e550c00980250072007c1ca81450e6603ac00d8703052e4bec703906d009a0e342cd814d041e0b9c2084025802e008cae280250032037c013819b003e0e540a280eb0036173cac68037089a00b4017c3bb1f9d00b6aa19593072a39041b1839900e60b8c0738bfb07b2051a012c0230332005cae2801f072a00940a240278046066400b95c5003e0e540a2801900d2009693686d50ba200bc00d882100a6009a011c14500b2007e00b814503be556400c801f2cd1005e00b802300c20c3496a89a08047005c0ef81290071005e00980250046005c00c92f302120214040830503861622011c0450032005c0848305013e00b47798e1d0072008c3868144805f49b42cf87fd098d00b602280eb0032005c0079302802f004c0228041008e005c012c013007d005e012837d06e6566400c81252a9e4e041828043011202041c281092b1a004c00b83fd007206741b1836500ea055401e802d005e4ce200bd54f00264e0400c8305004a02040928733002e081c43c899901e204040d18200802f553c0218013060a1044084838127020fc4acc8041077603847c280a90262005c5174025ab32010400c873300260494aa7830500860424ac68025001e06dc02480bf0069012604881a3037900d60208171145e02c452c40258082032c4cc811a8033006401281448033006401a81e3013e0094399804f009214c40d2404980be0064044803508a2012200cc1e3013e03acac6801880bf078c0248169004a03aca17917b291a174a022c119032e08c401c403f8232065c0654025807e0a1402295370b0e127401280610e6601649c08703052e0cac1d1943f13a2031429b838d0256172c16a88fb05ca08da02cc197014500fe022826b00b201142c3849d004a018401c8197270201040cd95370e6656343bd82d50daa006c0e18121007e036c0838fa307e2054c02580e102b20b3c6f040598b9601160128043060a1dec00d86e12882011402c93f704c2083202cc02500861dec00d944103f2070a02bc0730229011601280430ef6006ca2083052b1a070cbbd8039055a07e4289820d140205ba01fd7311f1d009601280390ece077c0658119007d00960cb80450afe09acac68024808b12742e885c9003656343bd917b214a1b54a2084a901e61af201fc3952a860a14b3487330e060a5ca1f92fb0ba2031429b83bb2e5e00942549664804f00e43818fcf01e6054c02d40258b9a0624a1782d4804356dc03c8c52803f03540344017804e05647a74011802601040a281f1007601c464c4009834e007a003c1c30003002400080110026011402080210776299c00b80070b6601c2003c03f00420114009801107fa000400483bb1aae0fc453380170082001c91588bb0f7a009406781d303a205240f5804781d63ada012c10f07b202d45ca4007807e0084022801300220ff4000800907760fc45338017020a4dd445a9209007e00240008045004200441fe83bb14ce480c6ab8735028a03ac023806f033e538c09285732c0657140418007024e009402b8bfc808f06ac901804104e61cd425280d31d7e564c75b403f80220eec0759110802f038c64c804101d600ec8884009802e0114ae281eb00220eec1fe8009145e05140d580010026010439a80eb02e2173c2e8958d000e06fc0c780ab045653ac21a936902620bdc5428e1f14d9005e01094e30332004400083fd1aae0eec0108009146e0514022804101d6005c0c6830500fa017c0be401780220ff40048a2f002605c433880eb033606640008d570776008451b814503560fc4022804104e60aec02c81d50c5a06f40dd89ab23d6024c098811d11761ef400b803f014a174a01fcd8500822f140be81492b7a011c0e7401782c604ec9c08164801303ac00b8145000200441fe8045008200846ab8199001200a4a71806501ad00a61f880e10fc23ada004c0eb002200041fe8d570776005c0a281ab008a01040108735001253a4003808102f606fc014822b007e0b8c0e48efc802f03ac000801107fa0114010806d002e571404185cf00121744ac6817b0776001c0a7807f011701cc1cc8c6480db03ac000801107fa04bc1f880e12a0a0514022804103323adc032c05f01de174a02fc04f0171016e10b8006800309cc02f801107fa011439a8145035605a4075800100b6019404280e9030d01960a2816900020c140d680450022016c0bf81fb269e016202dc011008a012c07580451d6e0102000c04500220514139873502c205a40858001269e0822000c021008a00440a282730e6a07f40b085cf02d2042cae2801309360004add818100b61c24057405b81d610dc1dd805b02e60b8a02dc08b00b5012e1dd8735024205da008c06500960b04022873500221c2410c806d033e0514000406d80ca09cc02fc14503fd004602f806514ce09cc8ba8013008a1cd40a2801103fe00040b48d9d033e174c08f973103e204840b992b480bf019402582c114ce0ccc02280212c065714041800900be02040bd838b08b61b5401a95550ef6114424e81b11f1d0196022804b00da01041609303117e31ba02fc7092c0600240ab838a809701b45d4827322ea0f1c0228041004204cc34d80b500be019434e804b098601c62dd8c6680cb1a6c020816b2ed6228c8b18ca718de16ec926405f8042)) (q (ReplayFast.packedGroup 5 0x3c025800d01d6010401480259d7e3ada006c00500460004ab0804b008202a40234001801a0004013400d804a0034002802307760e541f080151f9d009e0028022804b001401283e100450096007803901821c0c012814b0fc2060c01740258072030400680050776009c04c809f0049009e381819f016604940f6884a804b03ac00280bf008100363818005008215fc0068039001e13e405783bb0132027c03380eb017d003600283e1012d001600682850656004c04a815f000a15fc0e183a327fa5c8402e9680800b009c00280130206053404a80250afa05142c081fb0b96173c006802b04220d4410e825f00aa079408b402b8c6e0332013c013012a057c3848103001e003414280270ade1b6c1b64027800a004c081814d012a00942be81450b0207ec2e581ab001e00341958285044a18ac31a81432c4600cc015811f03ba07dca894025800a004c081814d028a025400680250bae00c4384815f0ad214cc17881db0356003c142808f0c5a0a92012c00500260254006832b06a258d44d59680800b00340028285001e004c04a81030e1200942e785c11c5a1c5c1b64025801a001497d81450026040c007800d065600141b3836304b200940d58220804b004c04a800d065600141b3836304b20e8403d8285004a06bc046402582be159c18281db135607641bd4005801a0a140078013012a040c384815f000a54dc01881db28460c140e081bd040900160a28013012a057c006832b050a06e41d1936f062604dcb1a8d2d0436080c00283868047003c0d0401ba56a072c0914017815a004c00b80cb004e027200bca6b0036005c0688641028a15fc1d1865107e2296c374921914c5006e02080d10c82005c0ef81710cc6297c2d9884e802f034400b8a2f0072008c39a8a370dd600940c581710032295c52f929305a2006c52e40258026003c06340178072005c51b817101a2004c6f988a322c6009405e8050804b065c1a48a5f2dbe2972011c0d1146e008c5178a2926462982011c2230071006e2d98086802f034401c817102b20f1c51b861d1146458c531944f2429003e075801b03ce011400b85d10036005c00781c3035249b410995b90a722084000819c801f006400b95c52b1a006c0f38435001e00e477981df027a113406595932a86390402085cf00ae007c1f880b7150a308c629917100c601aa007c0172a86564cae2958d086a35b400c8e410036079c0cd8037036e008c0e185cf000e580c089815900420f14bc084c518a6003c542910b072e199407c8925049200942a4853101b205d43c3402580821134016813080470064ac680172b8a077c22683951c82) (q (ReplayFast.packedGroup 4 0x4b42e881c3271206d467a81f5033e384ca25813909e200846b68eb302b60434076800d0076000c67580e5045900368688ef12296455412480c880170014aaa80090106001c38180230666572c97d801501aa529a004c0eb000e1c0c00080050012003404f954b260600640cf812d023e01dc7164009800a001c381802300020ff4ae5811300ee50fc005940b0011003600280411d6e0014011940b001e0022003c0050082009c00780eb000e002408f940b01ea067a004c0050082002401281b31c59002600080050082027caa5819f01c2049400d4007804e03ac0a28005001e480c00080412b8a20842e885cf000e06d404f96bd0b0a5cf407981d70e12114421a805700e600745428c54800f0004002802701d60104003839702220ff466d80a0800f550c2e785d1000220840028083004e004c0758145001e07cc00383bb0012067c053820b05c6003405480d4801b173c00295c50026003c0ca87092d390026002955512520004096803101fa056410f90b505c659dc12e4007800a009c075800f0666010400383c527d6049405040078ba2000441080052b8a009c075800f066624a40208113050a001c1ca81250272090c0cf80111c2618248908a850011001e002801e8003000400280232b96003402d8006801b001401180012ac2) (ReplayFast.packedGroup 1 0x170012550c00780eb0002002441080052b8a001c381802300260ccc49480412406002c1e3811302aa01dc14283a3287e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33350 : (runProg 6 (evenMask 217) (s33350,get4 s33350 0) p33350).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3899 := (m.poolC true [14] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h32 h46 h60 h64 h77 h78 h91 h96 h106 h111 h112 h114 h115 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u27 := (R u91 Z1341 91)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33350 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3591,(R Z7254 u111 111),(R u1 Z4 1)⟩,⟨(R u1 Z817 1),(R Z4695 u115 115),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u91 Z1592 91),(R Z5373 u106 106),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2715 u114 114) u115 115),Z6382,(R (R Z2715 u114 114) u115 115),(R (R Z2715 u114 114) u115 115)⟩⟩,⟨⟨(R u68 Z168 68),Z3808,Z7516,(R u68 Z168 68)⟩,⟨Z1070,(R (R Z4849 u78 78) u106 106),Z1070,Z1070⟩,⟨Z1865,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1865,Z1865⟩,⟨Z2859,(R Z6694 u46 46),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z353 4),Z4106,(R Z7750 u46 46),(R u4 Z353 4)⟩,⟨(R Z1207 u32 32),(R (R (R Z4985 u32 32) u96 96) u114 114),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2040,(R Z5751 u60 60),Z2040,Z2040⟩,⟨(R u121 Z3028 121),Z6902,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4460 u32 32) u60 60) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 Z1384 91),Z5157,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u112 Z2275 112),Z6046,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3351,Z7071,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3651,(R Z7290 u111 111),(R u65 Z23 65)⟩,⟨(R Z913 u114 114),(R (R Z4746 u78 78) u115 115),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1706,Z5417,Z1706,Z1706⟩,⟨(R u117 Z2738 117),Z6462,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3868,(R Z7594 u111 111),(R u65 Z213 65)⟩,⟨Z1113,(R Z4868 u78 78),Z1113,Z1113⟩,⟨(R u117 Z1914 117),(R (R (R Z5641 u32 32) u96 96) u114 114),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u128 Z2900 128),Z6740,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4167 u114 114),(R (R Z7791 u46 46) u111 111),(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),Z5008,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u112 Z2076 112),Z5792,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u128 Z3097 128),Z6936,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨(R (R u77 Z648 77) u78 78),Z4518,(R (R u77 Z648 77) u78 78),(R (R u77 Z648 77) u78 78)⟩,⟨(R u91 Z1423 91),(R (R Z5239 u32 32) u96 96),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u112 Z2377 112),Z6126,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3412,Z7122,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3719,(R Z7441 u111 111),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z980 4),(R Z4795 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1787,(R (R Z5548 u60 60) u106 106),Z1787,Z1787⟩,⟨(R u53 Z2755 53),Z6542,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z275 u78 78),(R Z3974 u78 78),(R Z7663 u46 46),(R Z275 u78 78)⟩,⟨Z1129,(R Z4899 u78 78),Z1129,Z1129⟩,⟨Z1968,(R Z5675 u115 115),Z1968,Z1968⟩,⟨(R u57 Z2927 57),Z6808,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4291 u114 114),(R Z7820 u111 111),(R (R Z488 u78 78) u106 106)⟩,⟨Z1300,Z5027,Z1300,Z1300⟩,⟨(R Z2157 u46 46),Z5837,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z3183 u46 46),Z6976,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z713,(R Z4573 u106 106),Z713,Z713⟩,⟨(R u77 Z1485 77),Z5264,(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨(R u128 (R u112 Z2492 112) 128),Z6194,(R u128 (R u112 Z2492 112) 128),(R u128 (R u112 Z2492 112) 128)⟩,⟨Z3470,(R Z7149 u111 111),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3757,Z7472,(R u4 Z146 4)⟩,⟨(R u68 Z1016 68),(R (R (R (R Z4832 u32 32) u78 78) u96 96) u114 114),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1831 4),(R (R Z5597 u32 32) u96 96),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2807 53),(R Z6618 u111 111),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z327,Z4074,(R Z7708 u46 46),Z327⟩,⟨Z1165,(R Z4934 u60 60),Z1165,Z1165⟩,⟨Z2003,(R Z5720 u115 115),Z2003,Z2003⟩,⟨(R u121 Z2944 121),Z6851,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z541,(R (R Z4435 u32 32) u96 96),Z541,Z541⟩,⟨Z1336,Z5087,Z1336,Z1336⟩,⟨Z2230,Z5978,Z2230,Z2230⟩,⟨(R u128 Z3246 128),Z7020,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u77 Z742 77),Z4614,(R u77 Z742 77),(R u77 Z742 77)⟩,⟨Z1531,(R (R Z5340 u32 32) u96 96),Z1531,Z1531⟩,⟨Z2581,Z6322,Z2581,Z2581⟩,⟨Z3530,(R Z7199 u111 111),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3601,(R Z7268 u46 46),(R u1 Z8 1)⟩,⟨(R u65 Z849 65),Z4719,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u91 Z1596 91),(R Z5381 u106 106),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u53 Z2721 53),Z6406,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z172 68),Z3827,(R Z7527 u46 46),(R u68 Z172 68)⟩,⟨Z1088,(R (R Z4854 u78 78) u115 115),Z1088,Z1088⟩,⟨(R u53 Z1883 53),(R (R Z5621 u32 32) u96 96),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2878,Z6721,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z367 68),(R Z4112 u60 60),(R Z7756 u111 111),(R u68 Z367 68)⟩,⟨Z1212,(R (R Z4989 u32 32) u96 96),Z1212,Z1212⟩,⟨(R Z2056 u48 48),(R (R Z5756 u106 106) u115 115),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6907,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4464 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1389 91),(R Z5179 u114 114),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2292 u106 106),Z6070,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3357,Z7077,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3677,(R Z7408 u111 111),(R u65 Z27 65)⟩,⟨Z917,(R (R (R Z4755 u32 32) u78 78) u96 96),Z917,Z917⟩,⟨Z1724,(R (R Z5512 u32 32) u96 96),Z1724,Z1724⟩,⟨(R u117 Z2742 117),Z6486,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z228,Z3876,(R Z7640 u111 111),Z228⟩,⟨Z1117,(R (R Z4873 u60 60) u78 78),Z1117,Z1117⟩,⟨Z1925,(R (R (R Z5645 u32 32) u96 96) u115 115),Z1925,Z1925⟩,⟨Z2904,Z6746,Z2904,Z2904⟩⟩,⟨⟨(R u65 Z428 65),Z4187,(R Z7799 u46 46),(R u65 Z428 65)⟩,⟨(R u57 Z1254 57),(R Z5012 u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2089 57),(R (R Z5802 u114 114) u115 115),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6942 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z663,(R Z4530 u114 114),Z663,Z663⟩,⟨Z1435,(R (R (R Z5244 u32 32) u60 60) u96 96),Z1435,Z1435⟩,⟨Z2412,Z6142,Z2412,Z2412⟩,⟨Z3418,Z7128,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3727,Z7447,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z987 4),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1796,Z5562,Z1796,Z1796⟩,⟨(R u53 Z2759 53),(R Z6556 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z280 u78 78),(R (R (R Z3999 u32 32) u78 78) u96 96),(R Z7675 u111 111),(R Z280 u78 78)⟩,⟨Z1135,(R Z4903 u78 78),Z1135,Z1135⟩,⟨Z1973,(R Z5696 u114 114),Z1973,Z1973⟩,⟨(R u121 Z2931 121),(R Z6826 u111 111),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z493,(R (R Z4370 u32 32) u96 96),Z7825,Z493⟩,⟨Z1311,Z5035,Z1311,Z1311⟩,⟨Z2189,(R (R Z5860 u60 60) u114 114),Z2189,Z2189⟩,⟨(R u128 Z3198 128),(R Z6988 u46 46),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z723,(R Z4587 u106 106),Z723,Z723⟩,⟨Z1505,(R Z5269 u106 106),Z1505,Z1505⟩,⟨(R u128 (R u112 Z2496 112) 128),Z6214,(R u128 (R u112 Z2496 112) 128),(R u128 (R u112 Z2496 112) 128)⟩,⟨Z3475,(R Z7163 u46 46),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3778,Z7477,(R u4 Z155 4)⟩,⟨(R u53 Z1038 53),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1837 4),(R (R (R Z5602 u32 32) u96 96) u114 114),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2817 53),(R Z6638 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z332,Z4080,(R (R Z7727 u46 46) u111 111),Z332⟩,⟨Z1174,Z4941,Z1174,Z1174⟩,⟨Z2010,Z5724,Z2010,Z2010⟩,⟨(R u57 Z2952 57),(R Z6860 u111 111),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4440 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1340,(R (R Z5116 u32 32) u96 96),Z1340,Z1340⟩,⟨(R Z2238 u111 111),Z5990,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u128 (R u112 Z3298 112) 128),(R (R Z7031 u46 46) u111 111),(R u128 (R u112 Z3298 112) 128),(R u128 (R u112 Z3298 112) 128)⟩⟩,⟨⟨(R Z756 u111 111),(R Z4626 u114 114),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5344 u32 32) u96 96),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2634,(R Z6336 u46 46),Z2634,Z2634⟩,⟨Z3545,(R Z7212 u111 111),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3620,(R Z7274 u46 46),(R u1 Z13 1)⟩,⟨Z875,(R Z4737 u78 78),Z875,Z875⟩,⟨(R Z1603 u96 96),Z5393,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u53 Z2726 53),Z6422,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3833,(R Z7562 u46 46),(R u1 Z176 1)⟩,⟨Z1100,(R Z4858 u78 78),Z1100,Z1100⟩,⟨(R u53 Z1891 53),(R (R (R Z5627 u32 32) u96 96) u115 115),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u128 Z2890 128),Z6726,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u68 Z377 68),Z4118,(R (R Z7763 u46 46) u111 111),(R u68 Z377 68)⟩,⟨Z1224,Z4993,Z1224,Z1224⟩,⟨(R u112 Z2064 112),(R Z5764 u106 106),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u128 Z3089 128),Z6912,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R u77 Z638 77),(R (R Z4468 u32 32) u96 96),(R u77 Z638 77),(R u77 Z638 77)⟩,⟨(R u91 Z1393 91),(R (R Z5195 u32 32) u96 96),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2319 u13 13) u46 46),(R Z6086 u46 46),(R (R Z2319 u13 13) u46 46),(R (R Z2319 u13 13) u46 46)⟩,⟨Z3376,Z7087,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3690,Z7428,(R u65 Z31 65)⟩,⟨(R u91 Z945 91),(R (R Z4774 u78 78) u106 106),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1736,(R (R Z5517 u32 32) u96 96),Z1736,Z1736⟩,⟨(R u117 Z2747 117),Z6506,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z248,Z3880,Z7646,Z248⟩,⟨Z1121,(R (R Z4880 u60 60) u78 78),Z1121,Z1121⟩,⟨(R Z1949 u46 46),(R (R Z5649 u32 32) u96 96),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2916 57),Z6781,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z446,Z4220,(R Z7804 u46 46),Z446⟩,⟨(R u121 Z1271 121),(R (R Z5018 u60 60) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2121 121),(R Z5810 u115 115),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6955 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R Z675 u13 13) u46 46),(R Z4542 u60 60),(R (R Z675 u13 13) u46 46),(R (R Z675 u13 13) u46 46)⟩,⟨Z1469,Z5249,Z1469,Z1469⟩,⟨Z2416,(R Z6154 u46 46),Z2416,Z2416⟩,⟨Z3425,(R Z7133 u46 46),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3735,Z7451,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1002 68),(R Z4822 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1815 u115 115),(R (R Z5587 u32 32) u96 96),(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨(R u53 Z2763 53),Z6578,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z302,(R (R Z4039 u60 60) u78 78),(R (R Z7682 u46 46) u111 111),Z302⟩,⟨Z1152,Z4920,Z1152,Z1152⟩,⟨Z1977,Z5704,Z1977,Z1977⟩,⟨(R u121 Z2935 121),Z6839,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z518 u27 27),Z4386,(R Z7834 u111 111),(R Z518 u27 27)⟩,⟨Z1325,Z5052,Z1325,Z1325⟩,⟨Z2207,(R Z5868 u115 115),Z2207,Z2207⟩,⟨Z3211,(R Z7005 u46 46),Z3211,Z3211⟩⟩,⟨⟨(R Z729 u13 13),(R Z4602 u115 115),(R Z729 u13 13),(R Z729 u13 13)⟩,⟨Z1509,(R (R Z5300 u60 60) u114 114),Z1509,Z1509⟩,⟨(R u128 (R u112 Z2500 112) 128),(R Z6224 u111 111),(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩,⟨Z3493,Z7190,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3786,(R Z7484 u46 46),(R u68 Z160 68)⟩,⟨(R u117 Z1056 117),(R Z4840 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1853 68),(R (R Z5606 u32 32) u96 96),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2821 53),(R Z6658 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4087,Z7735,(R u4 Z339 4)⟩,⟨Z1179,Z4950,Z1179,Z1179⟩,⟨(R Z2025 u111 111),Z5730,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u57 Z2956 57),(R (R Z6878 u46 46) u111 111),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4451 u32 32) u96 96) u115 115),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1372 91),(R (R (R Z5121 u32 32) u96 96) u114 114),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2242,Z6006,Z2242,Z2242⟩,⟨(R u128 (R u112 Z3307 112) 128),Z7040,(R u128 (R u112 Z3307 112) 128),(R u128 (R u112 Z3307 112) 128)⟩⟩,⟨⟨(R Z779 u32 32),(R Z4640 u60 60),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1553,(R (R (R Z5349 u32 32) u60 60) u96 96),Z1553,Z1553⟩,⟨Z2667,Z6354,Z2667,Z2667⟩,⟨Z3550,Z7228,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3641,(R Z7283 u46 46),(R u1 Z18 1)⟩,⟨Z890,(R (R Z4741 u78 78) u106 106),Z890,Z890⟩,⟨(R u65 Z1694 65),(R (R Z5409 u60 60) u115 115),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2732 53),Z6442,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),Z3841,Z7576,(R u77 (R u65 Z206 65) 77)⟩,⟨Z1105,(R (R Z4864 u78 78) u106 106),Z1105,Z1105⟩,⟨(R u117 Z1907 117),(R (R Z5631 u32 32) u96 96),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2895,Z6736,Z2895,Z2895⟩⟩,⟨⟨Z387,(R (R Z4138 u32 32) u96 96),(R Z7773 u111 111),Z387⟩,⟨(R Z1232 u96 96),(R Z5002 u106 106),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u112 Z2070 112),(R Z5785 u106 106),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3093,Z6932,Z3093,Z3093⟩⟩,⟨⟨(R u77 Z644 77),(R Z4491 u114 114),(R u77 Z644 77),(R u77 Z644 77)⟩,⟨(R (R Z1418 u27 27) u60 60),(R (R Z5235 u32 32) u96 96),(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨(R u77 Z2330 77),Z6110,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3385,Z7108,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z35,Z3696,Z7435,Z35⟩,⟨Z970,(R Z4787 u78 78),Z970,Z970⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z5529 u60 60),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u117 Z2751 117),(R Z6518 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z254,Z3884,Z7650,Z254⟩,⟨Z1125,(R (R Z4892 u78 78) u114 114),Z1125,Z1125⟩,⟨Z1962,Z5661,Z1962,Z1962⟩,⟨(R u57 Z2921 57),Z6787,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z461,Z4270,(R (R Z7812 u46 46) u111 111),Z461⟩,⟨(R u121 Z1279 121),(R Z5023 u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2128 121),(R (R Z5825 u60 60) u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3179 u46 46) u64 64),Z6965,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z705,(R Z4554 u106 106),Z705,Z705⟩,⟨(R Z1473 u13 13),Z5256,(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨Z2420,Z6174,Z2420,Z2420⟩,⟨Z3451,Z7139,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3741,Z7459,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1010 68),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1822 4),(R (R (R Z5593 u32 32) u96 96) u115 115),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2788 117),Z6602,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z316,Z4058,(R Z7693 u46 46),Z316⟩,⟨Z1160,(R Z4927 u106 106),Z1160,Z1160⟩,⟨Z1986,(R (R Z5714 u60 60) u106 106),Z1986,Z1986⟩,⟨(R u121 Z2939 121),(R Z6844 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z531 91),(R (R Z4428 u32 32) u96 96),(R (R Z7843 u46 46) u111 111),(R u91 Z531 91)⟩,⟨Z1329,(R (R Z5075 u32 32) u96 96),Z1329,Z1329⟩,⟨Z2219,Z5958,Z2219,Z2219⟩,⟨(R Z3234 u64 64),(R Z7012 u46 46),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u77 Z734 77),Z4608,(R u77 Z734 77),(R u77 Z734 77)⟩,⟨Z1519,(R Z5310 u60 60),Z1519,Z1519⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6302,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3501,Z7195,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3800,Z7502,(R u68 Z164 68)⟩,⟨(R u117 Z1064 117),(R Z4845 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1860 68),(R (R (R (R Z5612 u32 32) u96 96) u106 106) u115 115),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2846 117),(R Z6678 u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4098 u114 114),Z7743,(R u4 Z346 4)⟩,⟨Z1186,(R (R Z4980 u32 32) u96 96),Z1186,Z1186⟩,⟨(R Z2029 u111 111),(R Z5742 u114 114),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R (R Z2998 u106 106) u114 114),Z6891,(R (R Z2998 u106 106) u114 114),(R (R Z2998 u106 106) u114 114)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4456 u32 32) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1376 91),(R (R Z5126 u32 32) u96 96),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R (R Z2267 u48 48) u60 60),Z6022,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨Z3331,(R Z7049 u46 46),Z3331,Z3331⟩⟩,⟨⟨(R u112 Z791 112),(R Z4679 u114 114),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨Z1573,Z5362,Z1573,Z1573⟩,⟨(R Z2690 u60 60),Z6370,(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3583,(R Z7245 u111 111),Z3583,Z3583⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3594,(R Z7261 u46 46),(R u1 Z5 1)⟩,⟨(R u65 Z840 65),(R (R Z4698 u60 60) u115 115),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1593,(R (R Z5376 u106 106) u114 114),Z1593,Z1593⟩,⟨(R (R Z2716 u114 114) u115 115),(R Z6390 u111 111),(R (R Z2716 u114 114) u115 115),(R (R Z2716 u114 114) u115 115)⟩⟩,⟨⟨(R u68 Z169 68),Z3809,(R Z7518 u46 46),(R u68 Z169 68)⟩,⟨Z1076,(R Z4850 u78 78),Z1076,Z1076⟩,⟨Z1871,(R (R Z5617 u32 32) u96 96),Z1871,Z1871⟩,⟨Z2865,(R Z6702 u111 111),Z2865,Z2865⟩⟩,⟨⟨(R u68 Z361 68),Z4107,(R Z7751 u111 111),(R u68 Z361 68)⟩,⟨(R Z1208 u32 32),(R (R (R Z4986 u32 32) u96 96) u115 115),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2046,Z5752,Z2046,Z2046⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6904,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4461 u32 32) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1385 91),Z5163,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2276,Z6050,Z2276,Z2276⟩,⟨Z3352,Z7072,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3671,Z7400,(R u65 Z24 65)⟩,⟨(R Z914 u114 114),(R Z4747 u78 78),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1712,(R (R Z5509 u32 32) u96 96),Z1712,Z1712⟩,⟨(R u117 Z2739 117),Z6470,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3873,(R Z7601 u46 46),(R u65 Z214 65)⟩,⟨Z1114,(R (R Z4870 u78 78) u114 114),Z1114,Z1114⟩,⟨(R u117 Z1917 117),(R (R (R Z5642 u32 32) u96 96) u114 114),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2901,Z6742,Z2901,Z2901⟩⟩,⟨⟨(R u65 Z422 65),(R Z4171 u115 115),(R Z7792 u46 46),(R u65 Z422 65)⟩,⟨(R u57 Z1244 57),(R Z5009 u60 60),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2079,(R Z5793 u60 60),Z2079,Z2079⟩,⟨Z3098,Z6938,Z3098,Z3098⟩⟩,⟨⟨(R (R u77 Z649 77) u78 78),Z4520,(R (R u77 Z649 77) u78 78),(R (R u77 Z649 77) u78 78)⟩,⟨(R u91 Z1424 91),(R (R (R Z5241 u32 32) u96 96) u114 114),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2382,Z6130,Z2382,Z2382⟩,⟨Z3413,Z7123,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3721,Z7442,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z982 4),(R (R Z4796 u60 60) u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1788,Z5551,Z1788,Z1788⟩,⟨(R u53 Z2756 53),Z6546,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z276 u78 78),(R Z3987 u78 78),Z7665,(R Z276 u78 78)⟩,⟨Z1130,(R Z4900 u78 78),Z1130,Z1130⟩,⟨Z1970,Z5676,Z1970,Z1970⟩,⟨(R u57 Z2928 57),Z6819,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z490 u106 106),Z4309,Z7821,(R Z490 u106 106)⟩,⟨Z1302,Z5028,Z1302,Z1302⟩,⟨(R Z2159 u46 46),(R (R (R Z5854 u60 60) u114 114) u115 115),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R Z3184 u46 46) u64 64),(R Z6978 u46 46),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨Z714,(R Z4575 u106 106),Z714,Z714⟩,⟨(R u77 Z1487 77),Z5266,(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R u112 Z2493 112),Z6202,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3471,(R Z7155 u111 111),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3763,Z7474,(R u4 Z152 4)⟩,⟨Z1023,(R (R (R (R Z4833 u32 32) u78 78) u96 96) u115 115),Z1023,Z1023⟩,⟨(R u4 Z1833 4),(R (R (R Z5598 u32 32) u96 96) u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2808 53),Z6622,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z328,Z4076,(R Z7719 u46 46),Z328⟩,⟨Z1167,Z4935,Z1167,Z1167⟩,⟨Z2004,Z5721,Z2004,Z2004⟩,⟨(R u121 Z2945 121),(R Z6852 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z546,(R (R Z4436 u32 32) u96 96),Z546,Z546⟩,⟨Z1337,(R (R Z5102 u32 32) u96 96),Z1337,Z1337⟩,⟨Z2235,Z5981,Z2235,Z2235⟩,⟨(R Z3263 u111 111),(R Z7023 u46 46),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u77 Z743 77),Z4616,(R u77 Z743 77),(R u77 Z743 77)⟩,⟨Z1533,(R (R Z5341 u32 32) u96 96),Z1533,Z1533⟩,⟨Z2582,Z6326,Z2582,Z2582⟩,⟨Z3531,Z7200,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3603,(R Z7269 u111 111),(R u1 Z9 1)⟩,⟨Z859,Z4720,Z859,Z859⟩,⟨(R u91 Z1597 91),(R Z5385 u115 115),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u53 Z2722 53),Z6410,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3828,(R Z7536 u111 111),(R u68 Z173 68)⟩,⟨Z1090,(R Z4855 u78 78),Z1090,Z1090⟩,⟨(R u53 Z1885 53),(R (R (R Z5622 u32 32) u60 60) u96 96),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2880 u64 64),Z6723,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z371 68),Z4113,(R Z7759 u46 46),(R u68 Z371 68)⟩,⟨Z1215,(R (R Z4990 u32 32) u96 96),Z1215,Z1215⟩,⟨(R u112 Z2058 112),(R Z5757 u106 106),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u128 Z3083 128),Z6909,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4465 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1390 91),(R Z5183 u115 115),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2295,Z6077,Z2295,Z2295⟩,⟨Z3359,(R Z7078 u46 46),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3683,Z7413,(R u65 Z28 65)⟩,⟨(R Z938 u27 27),(R Z4756 u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1726,(R (R Z5513 u32 32) u96 96),Z1726,Z1726⟩,⟨(R u117 Z2743 117),Z6494,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z237,Z3877,Z7641,Z237⟩,⟨Z1118,(R Z4874 u78 78),Z1118,Z1118⟩,⟨Z1937,(R (R (R Z5646 u32 32) u96 96) u115 115),Z1937,Z1937⟩,⟨(R u128 Z2905 128),Z6755,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R (R Z4202 u32 32) u96 96),(R Z7800 u111 111),(R u77 (R u65 Z430 65) 77)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5013 u106 106),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u57 Z2091 57),(R (R Z5804 u60 60) u114 114),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6943 u111 111),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z664,(R Z4534 u115 115),Z664,Z664⟩,⟨(R Z1446 u96 96),(R (R Z5245 u32 32) u96 96),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2413,Z6145,Z2413,Z2413⟩,⟨Z3420,Z7129,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z88,Z3729,Z7448,Z88⟩,⟨(R u4 Z989 4),(R Z4815 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1802,Z5582,Z1802,Z1802⟩,⟨(R u53 Z2760 53),Z6562,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z281,(R (R (R Z4000 u32 32) u78 78) u96 96),Z7676,Z281⟩,⟨Z1137,(R (R Z4908 u32 32) u96 96),Z1137,Z1137⟩,⟨Z1974,(R Z5698 u115 115),Z1974,Z1974⟩,⟨(R u121 Z2932 121),Z6829,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4372 u32 32) u96 96),(R (R Z7827 u46 46) u111 111),(R Z514 u27 27)⟩,⟨Z1313,(R (R Z5042 u114 114) u115 115),Z1313,Z1313⟩,⟨Z2194,(R Z5862 u114 114),Z2194,Z2194⟩,⟨(R u128 Z3199 128),(R Z6989 u111 111),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨Z724,Z4590,Z724,Z724⟩,⟨Z1506,Z5283,Z1506,Z1506⟩,⟨(R u128 (R u112 Z2497 112) 128),(R Z6218 u46 46),(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩,⟨Z3488,(R (R Z7167 u46 46) u111 111),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3780,(R Z7480 u111 111),(R u4 Z156 4)⟩,⟨(R u53 Z1041 53),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1838 4),(R (R (R Z5603 u32 32) u96 96) u115 115),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2818 53),(R Z6642 u111 111),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z333,(R Z4082 u106 106),(R Z7728 u46 46),Z333⟩,⟨Z1176,Z4943,Z1176,Z1176⟩,⟨Z2016,(R Z5727 u115 115),Z2016,Z2016⟩,⟨(R u57 Z2953 57),(R Z6865 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4445 u32 32) u96 96) u114 114),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1368 91),(R (R (R Z5117 u32 32) u96 96) u106 106),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2239,Z5994,Z2239,Z2239⟩,⟨(R u128 Z3301 128),(R Z7032 u46 46),(R u128 Z3301 128),(R u128 Z3301 128)⟩⟩,⟨⟨Z758,(R Z4630 u115 115),Z758,Z758⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R (R Z5346 u32 32) u96 96) u114 114),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2635,(R Z6338 u111 111),Z2635,Z2635⟩,⟨Z3546,Z7216,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3632,(R Z7275 u111 111),(R u1 Z14 1)⟩,⟨Z879,(R (R (R Z4738 u32 32) u78 78) u96 96),Z879,Z879⟩,⟨(R u1 Z1663 1),(R Z5394 u60 60),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2728 53),Z6425,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z181 1),Z3835,Z7567,(R u1 Z181 1)⟩,⟨Z1101,(R (R Z4859 u78 78) u106 106),Z1101,Z1101⟩,⟨(R u117 Z1900 117),(R (R Z5628 u32 32) u96 96),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2892,(R Z6727 u46 46),Z2892,Z2892⟩⟩,⟨⟨(R u68 Z378 68),Z4119,(R Z7764 u46 46),(R u68 Z378 68)⟩,⟨(R Z1229 u96 96),(R Z4997 u115 115),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u112 Z2065 112),(R Z5767 u106 106),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u128 Z3090 128),(R Z6913 u46 46),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R u77 Z639 77),Z4470,(R u77 Z639 77),(R u77 Z639 77)⟩,⟨Z1394,Z5197,Z1394,Z1394⟩,⟨(R (R Z2320 u13 13) u46 46),(R Z6090 u111 111),(R (R Z2320 u13 13) u46 46),(R (R Z2320 u13 13) u46 46)⟩,⟨Z3378,Z7089,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3691,(R Z7430 u46 46),(R u65 Z32 65)⟩,⟨(R u91 Z948 91),(R Z4780 u78 78),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1738,(R (R (R Z5518 u32 32) u60 60) u96 96),Z1738,Z1738⟩,⟨(R u117 Z2748 117),Z6509,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z249,Z3881,Z7647,Z249⟩,⟨Z1122,(R Z4881 u78 78),Z1122,Z1122⟩,⟨(R Z1950 u46 46),(R (R (R Z5650 u32 32) u60 60) u96 96),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u57 Z2917 57),Z6782,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z452,(R (R Z4262 u32 32) u96 96),(R Z7805 u111 111),Z452⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5019 u106 106),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u121 Z2123 121),Z5812,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6956 u111 111),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R Z676 u13 13) u46 46),Z4546,(R (R Z676 u13 13) u46 46),(R (R Z676 u13 13) u46 46)⟩,⟨(R Z1470 u13 13),Z5250,(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨Z2417,(R Z6156 u46 46),Z2417,Z2417⟩,⟨Z3427,(R Z7134 u111 111),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3737,Z7453,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1004 68),(R (R Z4823 u60 60) u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1816 u115 115),(R (R (R Z5588 u32 32) u96 96) u106 106),(R Z1816 u115 115),(R Z1816 u115 115)⟩,⟨(R u117 Z2782 117),Z6582,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z303,(R Z4046 u78 78),(R Z7683 u46 46),Z303⟩,⟨Z1153,(R (R Z4924 u32 32) u96 96),Z1153,Z1153⟩,⟨Z1982,Z5707,Z1982,Z1982⟩,⟨(R u121 Z2936 121),Z6840,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z523,(R (R Z4422 u32 32) u96 96),Z7835,Z523⟩,⟨Z1326,Z5053,Z1326,Z1326⟩,⟨Z2210,(R Z5869 u60 60),Z2210,Z2210⟩,⟨Z3230,(R Z7006 u111 111),Z3230,Z3230⟩⟩,⟨⟨(R Z731 u13 13),(R Z4603 u115 115),(R Z731 u13 13),(R Z731 u13 13)⟩,⟨Z1510,(R Z5303 u115 115),Z1510,Z1510⟩,⟨(R u112 (R Z2502 u111 111) 112),Z6226,(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩,⟨Z3495,Z7191,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3787,(R Z7486 u111 111),(R u68 Z161 68)⟩,⟨(R u117 Z1058 117),(R Z4841 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1854 68),(R (R Z5607 u32 32) u96 96),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2822 53),(R Z6662 u111 111),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4088,Z7736,(R u4 Z340 4)⟩,⟨Z1180,Z4951,Z1180,Z1180⟩,⟨Z2026,Z5731,Z2026,Z2026⟩,⟨(R u121 Z2973 121),(R Z6879 u46 46),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4453 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1373 91),(R (R Z5123 u32 32) u96 96),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2246,Z6010,Z2246,Z2246⟩,⟨(R u128 (R Z3312 u96 96) 128),Z7042,(R u128 (R Z3312 u96 96) 128),(R u128 (R Z3312 u96 96) 128)⟩⟩,⟨⟨(R Z780 u48 48),Z4642,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1567,(R (R Z5350 u32 32) u96 96),Z1567,Z1567⟩,⟨Z2670,Z6358,Z2670,Z2670⟩,⟨Z3563,(R Z7234 u46 46),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3642,(R Z7284 u111 111),(R u65 Z20 65)⟩,⟨Z895,(R Z4742 u78 78),Z895,Z895⟩,⟨(R u65 Z1698 65),(R Z5412 u60 60),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2735 53),Z6450,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3854,(R Z7584 u46 46),(R u65 Z207 65)⟩,⟨Z1107,(R (R (R Z4865 u60 60) u78 78) u106 106),Z1107,Z1107⟩,⟨(R u117 Z1909 117),(R (R (R (R Z5638 u32 32) u96 96) u114 114) u115 115),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2897,Z6737,Z2897,Z2897⟩⟩,⟨⟨(R u1 Z389 1),Z4143,(R Z7783 u46 46),(R u1 Z389 1)⟩,⟨(R Z1233 u96 96),Z5003,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u112 Z2071 112),(R (R Z5786 u60 60) u106 106),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3094,Z6933,Z3094,Z3094⟩⟩,⟨⟨(R u77 Z645 77),Z4499,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R (R (R Z1419 u27 27) u32 32) u60 60),(R (R Z5236 u32 32) u96 96),(R (R (R Z1419 u27 27) u32 32) u60 60),(R (R (R Z1419 u27 27) u32 32) u60 60)⟩,⟨(R u77 Z2339 77),Z6114,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3386,(R Z7114 u46 46),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3707,Z7438,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z973 4),(R (R Z4789 u78 78) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R Z1764 u106 106) u114 114),Z5533,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R u117 Z2752 117),(R Z6522 u111 111),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z257,Z3885,(R Z7656 u46 46),Z257⟩,⟨Z1126,(R (R (R Z4895 u60 60) u78 78) u115 115),Z1126,Z1126⟩,⟨Z1963,(R Z5664 u106 106),Z1963,Z1963⟩,⟨(R u57 Z2922 57),(R Z6789 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z462,(R Z4274 u106 106),(R Z7813 u46 46),Z462⟩,⟨(R u121 Z1280 121),(R Z5024 u115 115),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2131 u106 106),(R (R Z5829 u60 60) u115 115),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3180 u64 64),Z6966,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z710,(R Z4556 u106 106),Z710,Z710⟩,⟨(R u77 Z1476 77),(R Z5258 u106 106),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨Z2421,Z6178,Z2421,Z2421⟩,⟨Z3456,(R Z7141 u46 46),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3750,Z7461,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1012 68),(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1825 4),(R (R Z5594 u32 32) u96 96),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2789 117),Z6606,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z317,(R (R Z4070 u32 32) u96 96),(R Z7694 u111 111),Z317⟩,⟨Z1161,(R Z4931 u114 114),Z1161,Z1161⟩,⟨Z1988,(R Z5716 u106 106),Z1988,Z1988⟩,⟨(R u121 Z2940 121),(R Z6845 u111 111),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z532,(R (R (R Z4430 u32 32) u96 96) u106 106),(R Z7844 u46 46),Z532⟩,⟨Z1330,Z5079,Z1330,Z1330⟩,⟨Z2223,Z5962,Z2223,Z2223⟩,⟨(R Z3235 u64 64),(R Z7013 u111 111),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z736,(R Z4609 u60 60),Z736,Z736⟩,⟨Z1520,(R Z5311 u60 60),Z1520,Z1520⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6306,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3503,Z7196,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3801,(R Z7508 u46 46),(R u68 Z165 68)⟩,⟨(R u117 Z1065 117),(R (R Z4846 u60 60) u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1862 68),(R (R (R Z5613 u32 32) u96 96) u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2847 117),Z6682,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4102 u115 115),(R Z7744 u46 46),(R u4 Z347 4)⟩,⟨(R Z1203 u32 32),(R (R (R Z4981 u32 32) u96 96) u106 106),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2030,(R Z5743 u115 115),Z2030,Z2030⟩,⟨(R u57 Z3010 57),Z6892,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4457 u32 32) u60 60) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1377 91),Z5134,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R (R Z2268 u48 48) u60 60),Z6030,(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨Z3333,(R Z7050 u111 111),Z3333,Z3333⟩⟩,⟨⟨(R u112 Z793 112),(R (R Z4683 u60 60) u114 114),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨(R (R Z1574 u27 27) u32 32),Z5364,(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨(R Z2691 u60 60),Z6374,(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3585,Z7250,Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3595,(R Z7262 u111 111),(R u1 Z6 1)⟩,⟨(R u65 Z843 65),(R Z4706 u115 115),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1594,(R Z5378 u106 106),Z1594,Z1594⟩,⟨(R Z2717 u115 115),Z6394,(R Z2717 u115 115),(R Z2717 u115 115)⟩⟩,⟨⟨(R u68 Z170 68),Z3823,Z7520,(R u68 Z170 68)⟩,⟨Z1082,(R Z4851 u78 78),Z1082,Z1082⟩,⟨(R u53 Z1874 53),(R (R (R Z5619 u32 32) u96 96) u114 114),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2869,Z6713,Z2869,Z2869⟩⟩,⟨⟨(R u68 Z365 68),Z4108,Z7754,(R u68 Z365 68)⟩,⟨Z1209,(R (R Z4987 u32 32) u96 96),Z1209,Z1209⟩,⟨(R Z2052 u48 48),(R Z5753 u106 106),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z3037 121),Z6905,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4462 u32 32) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1386 91),Z5164,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u112 Z2285 112),Z6054,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3353,Z7073,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3674,Z7401,(R u65 Z25 65)⟩,⟨(R Z915 u114 114),(R Z4749 u78 78),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1718,(R (R Z5510 u32 32) u96 96),Z1718,Z1718⟩,⟨(R u117 Z2740 117),Z6474,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),Z3874,Z7633,(R u77 (R u65 Z218 65) 77)⟩,⟨Z1115,(R (R Z4871 u78 78) u115 115),Z1115,Z1115⟩,⟨Z1919,(R (R (R Z5643 u32 32) u96 96) u115 115),Z1919,Z1919⟩,⟨(R u128 Z2902 128),(R Z6744 u46 46),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z4175,(R Z7794 u111 111),(R u77 (R u65 Z424 65) 77)⟩,⟨(R u57 Z1245 57),Z5010,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2083,Z5794,Z2083,Z2083⟩,⟨Z3102,Z6940,Z3102,Z3102⟩⟩,⟨⟨(R (R u77 Z650 77) u78 78),Z4522,(R (R u77 Z650 77) u78 78),(R (R u77 Z650 77) u78 78)⟩,⟨(R u91 Z1429 91),(R (R (R Z5242 u32 32) u96 96) u115 115),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u112 Z2388 112),Z6134,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3415,(R Z7124 u46 46),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3725,Z7444,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z984 4),(R Z4797 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1789,Z5555,Z1789,Z1789⟩,⟨(R u53 Z2757 53),Z6550,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z277,(R (R (R Z3997 u32 32) u78 78) u96 96),Z7671,Z277⟩,⟨Z1132,(R (R Z4901 u60 60) u78 78),Z1132,Z1132⟩,⟨Z1971,(R Z5694 u114 114),Z1971,Z1971⟩,⟨(R u57 Z2929 57),Z6823,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4310,(R Z7823 u46 46),(R (R Z491 u78 78) u106 106)⟩,⟨Z1305,Z5032,Z1305,Z1305⟩,⟨(R Z2161 u46 46),(R (R Z5856 u114 114) u115 115),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u128 Z3196 128),(R Z6979 u111 111),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z715,(R (R Z4578 u60 60) u106 106),Z715,Z715⟩,⟨Z1495,Z5267,Z1495,Z1495⟩,⟨(R u128 (R u112 Z2494 112) 128),Z6206,(R u128 (R u112 Z2494 112) 128),(R u128 (R u112 Z2494 112) 128)⟩,⟨Z3472,(R Z7159 u46 46),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3775,(R Z7475 u46 46),(R u4 Z153 4)⟩,⟨(R u53 Z1027 53),(R (R (R Z4834 u32 32) u78 78) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1834 4),(R (R Z5599 u32 32) u96 96),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2809 53),Z6630,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z329,Z4078,(R Z7720 u111 111),Z329⟩,⟨Z1172,(R (R Z4939 u32 32) u96 96),Z1172,Z1172⟩,⟨Z2007,(R Z5722 u60 60),Z2007,Z2007⟩,⟨Z2946,Z6856,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4438 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1338,Z5114,Z1338,Z1338⟩,⟨(R Z2236 u111 111),Z5982,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u128 (R u112 Z3293 112) 128),(R Z7027 u46 46),(R u128 (R u112 Z3293 112) 128),(R u128 (R u112 Z3293 112) 128)⟩⟩,⟨⟨(R u77 Z745 77),Z4618,(R u77 Z745 77),(R u77 Z745 77)⟩,⟨Z1535,(R (R (R Z5342 u32 32) u96 96) u106 106),Z1535,Z1535⟩,⟨Z2585,Z6330,Z2585,Z2585⟩,⟨Z3534,Z7202,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3611,Z7270,(R u1 Z10 1)⟩,⟨Z864,Z4730,Z864,Z864⟩,⟨(R u91 Z1598 91),Z5386,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u53 Z2724 53),Z6414,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3829,Z7537,(R u68 Z174 68)⟩,⟨Z1093,(R (R Z4856 u60 60) u78 78),Z1093,Z1093⟩,⟨(R u53 Z1887 53),(R (R Z5623 u32 32) u96 96),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R Z2881 u64 64),Z6724,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z372 68),Z4114,(R Z7760 u111 111),(R u68 Z372 68)⟩,⟨Z1218,Z4991,Z1218,Z1218⟩,⟨Z2059,(R (R Z5758 u60 60) u106 106),Z2059,Z2059⟩,⟨(R u128 Z3084 128),Z6910,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨Z595,(R (R Z4466 u32 32) u96 96),Z595,Z595⟩,⟨(R u91 Z1391 91),Z5188,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2316 u46 46),Z6078,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3373,(R Z7079 u111 111),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3684,Z7423,(R u65 Z29 65)⟩,⟨(R Z941 u27 27),(R Z4767 u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1729,(R (R (R Z5515 u32 32) u96 96) u114 114),Z1729,Z1729⟩,⟨(R u117 Z2744 117),Z6498,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z242,Z3878,Z7644,Z242⟩,⟨Z1119,(R Z4875 u78 78),Z1119,Z1119⟩,⟨(R Z1945 u46 46),(R (R (R Z5647 u32 32) u60 60) u96 96),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2908,(R Z6760 u46 46),Z2908,Z2908⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R (R Z4204 u32 32) u96 96),Z7801,(R u77 (R u65 Z431 65) 77)⟩,⟨(R u121 Z1268 121),(R (R Z5016 u106 106) u115 115),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2093 57),(R Z5806 u114 114),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6944,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z666,Z4538,Z666,Z666⟩,⟨Z1447,(R (R Z5246 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2414,Z6146,Z2414,Z2414⟩,⟨Z3422,Z7131,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3732,(R Z7449 u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z990 4),(R Z4817 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1813,Z5583,Z1813,Z1813⟩,⟨(R u53 Z2761 53),Z6570,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z290,(R Z4006 u78 78),(R Z7678 u46 46),Z290⟩,⟨Z1140,Z4912,Z1140,Z1140⟩,⟨Z1975,(R (R Z5699 u60 60) u115 115),Z1975,Z1975⟩,⟨(R u121 Z2933 121),(R Z6835 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z515,Z4374,(R Z7828 u46 46),Z515⟩,⟨Z1316,(R Z5043 u114 114),Z1316,Z1316⟩,⟨Z2196,(R (R Z5866 u60 60) u115 115),Z2196,Z2196⟩,⟨(R u128 Z3200 128),(R Z6997 u46 46),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨Z725,Z4592,Z725,Z725⟩,⟨Z1507,Z5288,Z1507,Z1507⟩,⟨(R u112 Z2498 112),(R Z6220 u46 46),(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3489,(R Z7168 u46 46),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3782,Z7481,(R u4 Z157 4)⟩,⟨(R u53 Z1043 53),(R Z4838 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1848 68),(R (R Z5604 u32 32) u96 96),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2819 53),Z6646,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z334,(R Z4084 u106 106),(R Z7730 u111 111),Z334⟩,⟨Z1177,(R Z4947 u115 115),Z1177,Z1177⟩,⟨Z2022,Z5728,Z2022,Z2022⟩,⟨(R u57 Z2954 57),(R Z6870 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4446 u32 32) u96 96) u114 114),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1369 91),(R (R Z5118 u32 32) u96 96),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2240 u111 111),Z5998,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u128 (R u112 Z3302 112) 128),(R Z7034 u111 111),(R u128 (R u112 Z3302 112) 128),(R u128 (R u112 Z3302 112) 128)⟩⟩,⟨⟨Z759,Z4634,Z759,Z759⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R (R Z5347 u32 32) u96 96) u115 115),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2639,Z6342,Z2639,Z2639⟩,⟨Z3547,(R Z7223 u46 46),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3633,(R Z7279 u46 46),(R u1 Z15 1)⟩,⟨Z882,(R Z4739 u78 78),Z882,Z882⟩,⟨(R u65 Z1689 65),(R (R Z5405 u60 60) u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2729 53),Z6426,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z182 1),Z3837,Z7568,(R u1 Z182 1)⟩,⟨Z1103,(R (R (R Z4862 u78 78) u106 106) u114 114),Z1103,Z1103⟩,⟨(R u117 Z1903 117),(R (R (R Z5629 u32 32) u60 60) u96 96),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u128 Z2893 128),(R Z6728 u111 111),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u68 Z379 68),Z4120,(R Z7766 u111 111),(R u68 Z379 68)⟩,⟨(R Z1230 u96 96),Z4998,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2066,(R (R Z5783 u60 60) u106 106),Z2066,Z2066⟩,⟨(R u128 Z3091 128),(R Z6914 u111 111),(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R u77 Z640 77),Z4478,(R u77 Z640 77),(R u77 Z640 77)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5200,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R Z2321 u13 13),Z6094,(R Z2321 u13 13),(R Z2321 u13 13)⟩,⟨Z3380,(R Z7091 u46 46),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3692,(R Z7431 u111 111),(R u65 Z33 65)⟩,⟨(R u91 Z954 91),(R (R Z4781 u60 60) u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1760 u106 106),(R (R Z5519 u32 32) u96 96),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2749 117),Z6510,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z250,Z3882,(R Z7648 u46 46),Z250⟩,⟨Z1123,(R Z4882 u78 78),Z1123,Z1123⟩,⟨Z1954,(R (R (R Z5651 u32 32) u60 60) u96 96),Z1954,Z1954⟩,⟨(R u57 Z2918 57),Z6783,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z453,(R (R Z4263 u32 32) u96 96),Z7806,Z453⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5020 u106 106),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u121 Z2125 121),(R Z5815 u60 60),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6961,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R Z677 u13 13) u46 46),Z4550,(R (R Z677 u13 13) u46 46),(R (R Z677 u13 13) u46 46)⟩,⟨(R Z1471 u13 13),(R Z5252 u114 114),(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨Z2418,(R Z6158 u111 111),Z2418,Z2418⟩,⟨Z3428,Z7135,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3738,(R Z7457 u46 46),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4825 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1817 u115 115),(R (R Z5589 u32 32) u96 96),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u117 Z2783 117),(R Z6586 u46 46),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z304,(R Z4047 u78 78),(R Z7685 u111 111),Z304⟩,⟨Z1157,Z4925,Z1157,Z1157⟩,⟨Z1984,(R Z5708 u106 106),Z1984,Z1984⟩,⟨(R u121 Z2937 121),Z6842,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z525 91),(R (R Z4424 u32 32) u96 96),(R (R Z7837 u46 46) u111 111),(R u91 Z525 91)⟩,⟨Z1327,Z5056,Z1327,Z1327⟩,⟨Z2215,Z5871,Z2215,Z2215⟩,⟨(R Z3232 u64 64),Z7009,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u77 Z732 77),(R Z4604 u115 115),(R u77 Z732 77),(R u77 Z732 77)⟩,⟨Z1517,(R (R Z5304 u60 60) u115 115),Z1517,Z1517⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6294,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3498,Z7192,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3789,Z7499,(R u68 Z162 68)⟩,⟨(R u117 Z1059 117),(R (R Z4843 u78 78) u114 114),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1857 68),(R (R (R Z5608 u32 32) u96 96) u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2835 117),Z6666,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4092,(R Z7737 u46 46),(R u4 Z341 4)⟩,⟨Z1181,(R (R Z4966 u32 32) u96 96),Z1181,Z1181⟩,⟨(R Z2027 u111 111),(R (R Z5738 u114 114) u115 115),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u121 Z2976 121),Z6884,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4454 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1374 91),(R (R (R Z5124 u32 32) u60 60) u96 96),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R Z2264 u48 48),(R Z6014 u46 46),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3317,Z7044,Z3317,Z3317⟩⟩,⟨⟨(R (R Z783 u32 32) u48 48),Z4646,(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨Z1568,(R (R Z5351 u32 32) u96 96),Z1568,Z1568⟩,⟨Z2673,Z6362,Z2673,Z2673⟩,⟨Z3566,(R Z7235 u111 111),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3645,(R (R Z7287 u46 46) u111 111),(R u65 Z21 65)⟩,⟨Z901,(R Z4743 u78 78),Z901,Z901⟩,⟨(R u65 Z1700 65),Z5413,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2736 53),Z6454,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3861,Z7586,(R u65 Z208 65)⟩,⟨Z1108,(R (R Z4866 u78 78) u106 106),Z1108,Z1108⟩,⟨(R u117 Z1911 117),(R (R (R Z5639 u32 32) u96 96) u114 114),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2898,Z6738,Z2898,Z2898⟩⟩,⟨⟨(R u65 Z415 65),Z4146,(R Z7784 u111 111),(R u65 Z415 65)⟩,⟨(R Z1234 u96 96),Z5004,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2072,(R (R Z5787 u60 60) u106 106),Z2072,Z2072⟩,⟨(R u128 Z3095 128),Z6934,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨(R (R u77 Z646 77) u78 78),Z4510,(R (R u77 Z646 77) u78 78),(R (R u77 Z646 77) u78 78)⟩,⟨(R (R Z1420 u32 32) u60 60),(R (R (R Z5237 u32 32) u96 96) u106 106),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R Z2342 u111 111),Z6118,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3388,(R Z7115 u111 111),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3710,Z7439,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z976 4),(R (R Z4793 u78 78) u114 114),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1765,(R Z5539 u60 60),Z1765,Z1765⟩,⟨Z2753,Z6526,Z2753,Z2753⟩⟩,⟨⟨Z264,Z3899,(R Z7657 u111 111),Z264⟩,⟨Z1127,(R (R Z4896 u78 78) u115 115),Z1127,Z1127⟩,⟨Z1965,(R (R Z5669 u60 60) u106 106),Z1965,Z1965⟩,⟨(R u57 Z2925 57),(R Z6790 u111 111),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z464,Z4278,Z7818,Z464⟩,⟨Z1288,Z5025,Z1288,Z1288⟩,⟨Z2150,(R Z5831 u115 115),Z2150,Z2150⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z6967 u46 46),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z711,(R Z4558 u106 106),Z711,Z711⟩,⟨(R u77 Z1479 77),Z5259,(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨(R Z2423 u48 48),Z6182,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3465,Z7143,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3753,(R Z7464 u46 46),(R u4 Z144 4)⟩,⟨(R u68 Z1013 68),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1827 4),(R (R (R Z5595 u32 32) u60 60) u96 96),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2805 u114 114),Z6610,(R Z2805 u114 114),(R Z2805 u114 114)⟩⟩,⟨⟨Z322,(R (R Z4071 u32 32) u96 96),(R Z7701 u46 46),Z322⟩,⟨Z1163,(R Z4932 u115 115),Z1163,Z1163⟩,⟨Z1995,Z5717,Z1995,Z1995⟩,⟨(R u121 Z2942 121),Z6846,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z535 91),(R (R (R Z4432 u32 32) u96 96) u106 106),(R (R Z7849 u46 46) u111 111),(R u91 Z535 91)⟩,⟨Z1331,Z5084,Z1331,Z1331⟩,⟨Z2224,Z5970,Z2224,Z2224⟩,⟨Z3237,Z7017,Z3237,Z3237⟩⟩,⟨⟨Z737,(R Z4610 u60 60),Z737,Z737⟩,⟨(R Z1521 u32 32),(R (R Z5327 u32 32) u96 96),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2573,Z6310,Z2573,Z2573⟩,⟨Z3505,Z7197,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3803,Z7510,(R u68 Z166 68)⟩,⟨(R u117 Z1067 117),(R Z4847 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1863 68),(R (R (R (R Z5614 u32 32) u60 60) u96 96) u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2848 117),(R (R Z6689 u46 46) u111 111),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4103 u115 115),(R Z7745 u111 111),(R u4 Z351 4)⟩,⟨Z1205,(R (R Z4982 u32 32) u96 96),Z1205,Z1205⟩,⟨Z2033,(R Z5746 u115 115),Z2033,Z2033⟩,⟨(R u57 Z3011 57),(R Z6897 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4458 u32 32) u60 60) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1379 91),Z5147,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u112 Z2273 112),Z6034,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3337,Z7068,Z3337,Z3337⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4690 u114 114),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u91 Z1590 91),Z5365,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2713 u114 114) u115 115),Z6377,(R (R Z2713 u114 114) u115 115),(R (R Z2713 u114 114) u115 115)⟩,⟨Z3586,Z7252,Z3586,Z3586⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3596,Z7263,(R u1 Z7 1)⟩,⟨(R u65 Z845 65),Z4718,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1595,(R (R Z5379 u60 60) u106 106),Z1595,Z1595⟩,⟨(R Z2718 u114 114),Z6402,(R Z2718 u114 114),(R Z2718 u114 114)⟩⟩,⟨⟨(R u68 Z171 68),Z3826,Z7525,(R u68 Z171 68)⟩,⟨Z1087,(R (R Z4853 u78 78) u114 114),Z1087,Z1087⟩,⟨(R u53 Z1879 53),(R (R (R Z5620 u32 32) u96 96) u115 115),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2871,Z6716,Z2871,Z2871⟩⟩,⟨⟨(R u68 Z366 68),(R Z4110 u60 60),(R Z7755 u46 46),(R u68 Z366 68)⟩,⟨Z1211,(R (R (R Z4988 u32 32) u60 60) u96 96),Z1211,Z1211⟩,⟨(R Z2055 u48 48),(R (R Z5755 u106 106) u114 114),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6906,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4463 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1388 91),Z5171,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u112 Z2287 112),Z6062,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3355,Z7076,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3675,Z7402,(R u65 Z26 65)⟩,⟨(R Z916 u114 114),(R Z4750 u78 78),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1723,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1723,Z1723⟩,⟨(R u117 Z2741 117),(R Z6478 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),Z3875,(R Z7639 u46 46),(R u77 (R u65 Z219 65) 77)⟩,⟨Z1116,(R Z4872 u78 78),Z1116,Z1116⟩,⟨Z1924,(R (R (R (R Z5644 u32 32) u60 60) u96 96) u115 115),Z1924,Z1924⟩,⟨(R u128 Z2903 128),(R Z6745 u111 111),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u65 Z427 65),Z4186,Z7797,(R u65 Z427 65)⟩,⟨(R u57 Z1253 57),Z5011,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2086 57),Z5795,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6941,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u77 Z651 77),Z4524,(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R u91 Z1430 91),(R (R Z5243 u32 32) u96 96),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R Z2399 u78 78) u106 106),Z6138,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3417,(R Z7125 u111 111),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3726,Z7445,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z986 4),(R Z4798 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1792,(R Z5556 u60 60),Z1792,Z1792⟩,⟨(R u53 Z2758 53),(R Z6554 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z279 u78 78),(R (R (R Z3998 u32 32) u78 78) u96 96),(R Z7674 u46 46),(R Z279 u78 78)⟩,⟨Z1134,(R (R Z4902 u60 60) u78 78),Z1134,Z1134⟩,⟨Z1972,(R (R Z5695 u60 60) u114 114),Z1972,Z1972⟩,⟨(R u121 Z2930 121),(R Z6825 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4311,(R Z7824 u111 111),(R (R Z492 u78 78) u106 106)⟩,⟨Z1310,Z5034,Z1310,Z1310⟩,⟨(R Z2162 u46 46),(R Z5859 u114 114),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u128 Z3197 128),Z6980,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨Z722,(R Z4586 u106 106),Z722,Z722⟩,⟨Z1500,(R Z5268 u106 106),Z1500,Z1500⟩,⟨(R u112 Z2495 112),Z6210,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3473,(R Z7160 u111 111),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3776,(R Z7476 u111 111),(R u4 Z154 4)⟩,⟨(R u53 Z1032 53),(R (R (R (R Z4835 u32 32) u60 60) u78 78) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1836 4),(R (R Z5600 u32 32) u96 96),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2810 53),Z6634,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z330,Z4079,(R Z7723 u46 46),Z330⟩,⟨Z1173,Z4940,Z1173,Z1173⟩,⟨Z2009,Z5723,Z2009,Z2009⟩,⟨(R u57 Z2951 57),Z6858,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4439 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1339,(R (R Z5115 u32 32) u96 96),Z1339,Z1339⟩,⟨(R Z2237 u111 111),Z5986,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u128 (R u112 Z3296 112) 128),(R Z7028 u111 111),(R u128 (R u112 Z3296 112) 128),(R u128 (R u112 Z3296 112) 128)⟩⟩,⟨⟨Z748,Z4620,Z748,Z748⟩,⟨Z1544,(R (R Z5343 u32 32) u96 96),Z1544,Z1544⟩,⟨Z2623,(R Z6334 u46 46),Z2623,Z2623⟩,⟨Z3540,(R Z7211 u46 46),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3613,Z7272,(R u1 Z12 1)⟩,⟨Z873,(R Z4734 u78 78),Z873,Z873⟩,⟨Z1599,Z5388,Z1599,Z1599⟩,⟨(R u53 Z2725 53),Z6418,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z175,Z3830,(R (R Z7561 u46 46) u111 111),Z175⟩,⟨Z1098,(R Z4857 u78 78),Z1098,Z1098⟩,⟨(R u53 Z1888 53),(R (R Z5624 u32 32) u96 96),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R Z2883 u64 64),Z6725,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z373 68),Z4116,Z7761,(R u68 Z373 68)⟩,⟨Z1221,(R Z4992 u106 106),Z1221,Z1221⟩,⟨(R u112 Z2061 112),(R Z5760 u106 106),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u128 Z3085 128),Z6911,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨(R u77 Z637 77),(R (R Z4467 u32 32) u96 96),(R u77 Z637 77),(R u77 Z637 77)⟩,⟨(R u91 Z1392 91),Z5192,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2318 u13 13) u46 46),Z6082,(R (R Z2318 u13 13) u46 46),(R (R Z2318 u13 13) u46 46)⟩,⟨Z3375,Z7080,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3689,Z7424,(R u65 Z30 65)⟩,⟨(R Z942 u27 27),(R (R (R Z4771 u32 32) u78 78) u96 96),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1734,(R (R (R Z5516 u32 32) u96 96) u115 115),Z1734,Z1734⟩,⟨(R u117 Z2745 117),Z6502,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z243,Z3879,Z7645,Z243⟩,⟨Z1120,(R (R Z4878 u78 78) u115 115),Z1120,Z1120⟩,⟨(R Z1948 u46 46),(R (R Z5648 u32 32) u96 96),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2914 57),(R Z6761 u111 111),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z440,(R Z4214 u106 106),Z7803,Z440⟩,⟨(R u121 Z1270 121),(R Z5017 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2095 57),(R Z5809 u115 115),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6952,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z669,Z4539,Z669,Z669⟩,⟨Z1458,Z5247,Z1458,Z1458⟩,⟨Z2415,Z6150,Z2415,Z2415⟩,⟨Z3424,Z7132,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3733,(R Z7450 u111 111),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z999 68),(R (R Z4820 u78 78) u114 114),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1814 u115 115),Z5586,(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R u53 Z2762 53),Z6577,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z301,(R (R Z4010 u78 78) u106 106),Z7680,Z301⟩,⟨Z1146,Z4913,Z1146,Z1146⟩,⟨Z1976,(R Z5700 u115 115),Z1976,Z1976⟩,⟨(R u121 Z2934 121),(R Z6836 u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4382 u106 106),(R Z7833 u46 46),(R Z517 u27 27)⟩,⟨Z1319,(R Z5047 u115 115),Z1319,Z1319⟩,⟨Z2198,(R (R Z5867 u60 60) u115 115),Z2198,Z2198⟩,⟨Z3209,(R Z6998 u111 111),Z3209,Z3209⟩⟩,⟨⟨(R Z728 u13 13),(R Z4598 u114 114),(R Z728 u13 13),(R Z728 u13 13)⟩,⟨Z1508,(R Z5289 u60 60),Z1508,Z1508⟩,⟨(R u128 (R u112 Z2499 112) 128),(R Z6222 u111 111),(R u128 (R u112 Z2499 112) 128),(R u128 (R u112 Z2499 112) 128)⟩,⟨Z3491,(R Z7170 u111 111),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3784,(R (R Z7483 u46 46) u111 111),(R u4 Z158 4)⟩,⟨(R u117 Z1053 117),(R (R Z4839 u78 78) u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1851 68),(R (R (R Z5605 u32 32) u60 60) u96 96),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2820 53),Z6654,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4086,Z7733,(R u4 Z335 4)⟩,⟨Z1178,Z4948,Z1178,Z1178⟩,⟨(R Z2024 u111 111),(R Z5729 u60 60),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z2955 57),(R Z6874 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4450 u32 32) u96 96) u115 115),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1370 91),(R (R Z5119 u32 32) u96 96),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2241 u111 111),Z6002,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u128 (R u112 Z3304 112) 128),Z7038,(R u128 (R u112 Z3304 112) 128),(R u128 (R u112 Z3304 112) 128)⟩⟩,⟨⟨Z760,(R Z4638 u60 60),Z760,Z760⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5348 u32 32) u96 96),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2666,Z6350,Z2666,Z2666⟩,⟨Z3548,(R Z7224 u111 111),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3637,(R Z7280 u111 111),(R u1 Z16 1)⟩,⟨Z885,(R Z4740 u78 78),Z885,Z885⟩,⟨(R u65 Z1692 65),(R Z5407 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2731 53),(R Z6434 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3839,(R Z7574 u46 46),(R u65 Z202 65)⟩,⟨Z1104,(R (R (R Z4863 u78 78) u106 106) u115 115),Z1104,Z1104⟩,⟨(R u117 Z1905 117),(R (R Z5630 u32 32) u96 96),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u128 Z2894 128),Z6734,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨Z384,Z4127,(R Z7772 u46 46),Z384⟩,⟨Z1231,Z5000,Z1231,Z1231⟩,⟨(R u112 Z2067 112),(R Z5784 u106 106),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3092,Z6915,Z3092,Z3092⟩⟩,⟨⟨(R u77 Z641 77),Z4482,(R u77 Z641 77),(R u77 Z641 77)⟩,⟨(R (R (R Z1417 u27 27) u32 32) u60 60),(R (R Z5222 u32 32) u96 96),(R (R (R Z1417 u27 27) u32 32) u60 60),(R (R (R Z1417 u27 27) u32 32) u60 60)⟩,⟨(R u77 Z2328 77),Z6102,(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3382,Z7097,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3694,Z7434,(R u65 Z34 65)⟩,⟨(R Z966 u115 115),(R (R (R Z4786 u32 32) u78 78) u96 96),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨(R (R Z1762 u106 106) u114 114),(R (R Z5520 u32 32) u96 96),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u117 Z2750 117),Z6514,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z251,Z3883,(R Z7649 u111 111),Z251⟩,⟨Z1124,(R (R (R Z4891 u60 60) u78 78) u114 114),Z1124,Z1124⟩,⟨Z1961,(R (R Z5652 u32 32) u96 96),Z1961,Z1961⟩,⟨(R u57 Z2920 57),Z6784,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z459,Z4266,Z7810,Z459⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5021,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u121 Z2126 121),Z5816,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3158,Z6964,Z3158,Z3158⟩⟩,⟨⟨(R Z678 u46 46),Z4552,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R Z1472 u13 13),Z5254,(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨Z2419,Z6162,Z2419,Z2419⟩,⟨Z3430,Z7137,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3739,(R Z7458 u111 111),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1008 68),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1818,(R (R Z5590 u32 32) u96 96),Z1818,Z1818⟩,⟨(R u117 Z2787 117),Z6594,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z306,Z4050,Z7691,Z306⟩,⟨Z1158,Z4926,Z1158,Z1158⟩,⟨Z1985,(R Z5713 u106 106),Z1985,Z1985⟩,⟨(R u121 Z2938 121),Z6843,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 Z529 91),(R (R Z4426 u32 32) u96 96),(R Z7838 u46 46),(R u91 Z529 91)⟩,⟨Z1328,(R (R Z5060 u32 32) u96 96),Z1328,Z1328⟩,⟨Z2217,Z5954,Z2217,Z2217⟩,⟨(R Z3233 u64 64),Z7010,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u77 Z733 77),Z4606,(R u77 Z733 77),(R u77 Z733 77)⟩,⟨Z1518,(R Z5305 u115 115),Z1518,Z1518⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6298,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3500,Z7194,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3799,Z7501,(R u68 Z163 68)⟩,⟨(R u117 Z1062 117),(R (R Z4844 u78 78) u115 115),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1859 68),(R (R (R Z5609 u32 32) u96 96) u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2836 117),(R Z6674 u46 46),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4097 u114 114),Z7742,(R u4 Z345 4)⟩,⟨Z1182,(R (R Z4979 u32 32) u96 96),Z1182,Z1182⟩,⟨(R Z2028 u111 111),(R (R Z5740 u60 60) u114 114),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u121 Z2979 121),Z6886,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4455 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1375 91),(R (R Z5125 u32 32) u96 96),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2266 u60 60),(R Z6018 u111 111),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3319,Z7048,Z3319,Z3319⟩⟩,⟨⟨(R (R Z784 u32 32) u48 48),(R (R Z4674 u114 114) u115 115),(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨Z1569,Z5359,Z1569,Z1569⟩,⟨Z2679,Z6366,Z2679,Z2679⟩,⟨Z3581,(R Z7244 u46 46),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3647,(R Z7288 u46 46),(R u65 Z22 65)⟩,⟨Z911,(R (R Z4745 u78 78) u114 114),Z911,Z911⟩,⟨(R u65 Z1703 65),Z5414,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2737 117),Z6456,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),Z3866,(R Z7593 u46 46),(R u77 (R u65 Z212 65) 77)⟩,⟨Z1110,(R (R Z4867 u78 78) u106 106),Z1110,Z1110⟩,⟨(R u117 Z1913 117),(R (R (R (R Z5640 u32 32) u60 60) u96 96) u114 114),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u128 Z2899 128),Z6739,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z4154,(R Z7787 u46 46),(R u77 (R u65 Z418 65) 77)⟩,⟨Z1235,(R Z5006 u114 114),Z1235,Z1235⟩,⟨(R u112 Z2073 112),(R Z5788 u106 106),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u128 Z3096 128),Z6935,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R (R u77 Z647 77) u78 78),(R Z4514 u106 106),(R (R u77 Z647 77) u78 78),(R (R u77 Z647 77) u78 78)⟩,⟨(R u91 Z1422 91),(R (R Z5238 u32 32) u96 96),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u112 Z2376 112),Z6122,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3390,Z7118,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3713,(R Z7440 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z978 4),(R (R Z4794 u78 78) u115 115),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1782,Z5541,Z1782,Z1782⟩,⟨(R u53 Z2754 53),Z6538,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z270,Z3971,Z7658,Z270⟩,⟨Z1128,(R (R Z4898 u60 60) u78 78),Z1128,Z1128⟩,⟨Z1966,(R Z5671 u106 106),Z1966,Z1966⟩,⟨(R u57 Z2926 57),Z6791,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4282,(R Z7819 u46 46),(R Z487 u78 78)⟩,⟨Z1299,(R Z5026 u60 60),Z1299,Z1299⟩,⟨Z2151,(R Z5836 u60 60),Z2151,Z2151⟩,⟨(R (R Z3182 u46 46) u64 64),Z6972,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z712,(R (R Z4566 u106 106) u114 114),Z712,Z712⟩,⟨(R u77 Z1481 77),(R Z5262 u114 114),(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨(R u112 Z2491 112),Z6190,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3469,(R Z7148 u46 46),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3756,Z7466,(R u4 Z145 4)⟩,⟨(R u68 Z1015 68),(R (R (R Z4830 u32 32) u78 78) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1828 4),(R (R Z5596 u32 32) u96 96),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2806,(R Z6614 u46 46),Z2806,Z2806⟩⟩,⟨⟨Z323,(R (R Z4072 u32 32) u96 96),Z7703,Z323⟩,⟨Z1164,Z4933,Z1164,Z1164⟩,⟨Z1998,(R Z5719 u114 114),Z1998,Z1998⟩,⟨(R u121 Z2943 121),Z6848,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z538 91),(R (R Z4434 u32 32) u96 96),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1335,Z5086,Z1335,Z1335⟩,⟨Z2225,Z5974,Z2225,Z2225⟩,⟨(R u128 Z3244 128),(R Z7018 u46 46),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨Z739,(R Z4612 u60 60),Z739,Z739⟩,⟨(R Z1526 u32 32),Z5336,(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨Z2576,Z6318,Z2576,Z2576⟩,⟨Z3527,(R Z7198 u46 46),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3806,Z7512,(R u68 Z167 68)⟩,⟨(R u117 Z1069 117),(R Z4848 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1864 68),(R (R (R Z5615 u32 32) u96 96) u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2857 u115 115),(R (R Z6690 u46 46) u111 111),(R Z2857 u115 115),(R Z2857 u115 115)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4104 u115 115),Z7749,(R u4 Z352 4)⟩,⟨(R Z1206 u32 32),(R (R Z4983 u32 32) u96 96),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2036,Z5749,Z2036,Z2036⟩,⟨(R u57 Z3013 57),(R Z6898 u111 111),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4459 u32 32) u60 60) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1381 91),(R Z5153 u106 106),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u112 Z2274 112),Z6042,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3341,Z7070,Z3341,Z3341⟩⟩,⟨⟨(R u1 Z814 1),(R Z4692 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u91 Z1591 91),Z5369,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2714 u114 114) u115 115),Z6378,(R (R Z2714 u114 114) u115 115),(R (R Z2714 u114 114) u115 115)⟩,⟨Z3589,(R Z7253 u46 46),Z3589,Z3589⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33350 ok33350)
