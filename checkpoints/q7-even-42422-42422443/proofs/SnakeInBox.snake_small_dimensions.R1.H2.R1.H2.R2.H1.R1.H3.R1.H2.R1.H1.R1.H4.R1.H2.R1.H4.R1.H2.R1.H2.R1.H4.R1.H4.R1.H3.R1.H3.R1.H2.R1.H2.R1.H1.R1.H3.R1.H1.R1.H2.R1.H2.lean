import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s37010 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3457357) (lf 90119) (lf 90119)) (node (lf 7046832169) (lf 138550008840236) (lf 7046832169) (lf 7046832169)) (node (lf 15638012103) (lf 8412679181188222074958) (lf 15638012103) (lf 15638012103)) (node (lf 1044962122311188646) (lf 127558584336488) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 1812062219) (lf 3391869) (lf 1812062219) (lf 1812062219)) (node (lf 1369121227708629008) (lf 139652607492186) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 999913480378695822) (lf 9371981937213971415130) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 17248690353) (lf 7674593214670058078230) (lf 17248690353) (lf 17248690353))) (node (node (lf 7748434236364146507923) (lf 981879285692973100) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802505322647) (lf 1144008871808794668) (lf 135802505322647) (lf 135802505322647)) (node (lf 8191327264458147414166) (lf 124809334931478) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1711436586065690684) (lf 999917875672891430) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 14832377997) (lf 1135020364855738446) (lf 14832377997) (lf 14832377997)) (node (lf 4228259873) (lf 927843785873408058) (lf 4228259873) (lf 4228259873)) (node (lf 1008928926708973774) (lf 1022420481854636088) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3277077) (lf 1153043563148984382) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335443) (lf 3424599) (lf 1335443) (lf 1335443)) (node (lf 1417387) (lf 12482936890) (lf 1417387) (lf 1417387)) (node (lf 13758980235) (lf 9371972923417646891086) (lf 13758980235) (lf 13758980235)) (node (lf 893027) (lf 1153030365653811212) (lf 893027) (lf 893027))) (node (node (lf 9887797121270329483268) (lf 12214255621) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1532083) (lf 7527091331768779194412) (lf 1532083) (lf 1532083)) (node (lf 123709085556937) (lf 9372081023002843512934) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007251) (lf 140752253534230) (lf 2007251) (lf 2007251))) (node (node (lf 963853893275631750) (lf 963870384741597238) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1531963) (lf 9298077847537477845046) (lf 1531963) (lf 1531963)) (node (lf 12765696389844703002650) (lf 1022420480244023328) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 14093884496544902529118) (lf 1153035865627951152) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 15100813465) (lf 1026938371710943318) (lf 15100813465) (lf 15100813465)) (node (lf 14161600707) (lf 9298140900131284402234) (lf 14161600707) (lf 14161600707)) (node (lf 123710025179297) (lf 124809066807356) (lf 123710025179297) (lf 123710025179297)) (node (lf 3277089) (lf 140751985492038) (lf 3277089) (lf 3277089)))) (node (node (node (lf 581639) (lf 3375461) (lf 581639) (lf 581639)) (node (lf 90673421238059478307651620) (lf 13691191372) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121510062301381) (lf 1035951066443415636) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056395) (lf 7010591488410552565774) (lf 2056395) (lf 2056395))) (node (node (lf 5435957263) (lf 14362386518) (lf 5435957263) (lf 5435957263)) (node (lf 12416491669) (lf 9371864818334892130348) (lf 12416491669) (lf 12416491669)) (node (lf 14430134419) (lf 1022425976460066828) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 1153022670414479392) (lf 2023543) (lf 2023543))) (node (node (lf 12416393365) (lf 102263641767994) (lf 12416393365) (lf 12416393365)) (node (lf 9224218816401005428890) (lf 9298122883533751631926) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224371956382669815962) (lf 1022431475628900388) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249050849) (lf 140752253812792) (lf 17249050849) (lf 17249050849))) (node (node (lf 88255274378863047984037892) (lf 1144034161180262490) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026932878649892996) (lf 9371873843126332932172) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9445746397716005191840) (lf 140750239850558) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3522861) (lf 1044957174105440350) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1384583) (lf 3359091) (lf 1384583) (lf 1384583)) (node (lf 11879669927) (lf 15435874388) (lf 11879669927) (lf 11879669927)) (node (lf 52232104501263) (lf 1026938370838528086) (lf 52232104501263) (lf 52232104501263)) (node (lf 15906676909) (lf 999917874062278670) (lf 15906676909) (lf 15906676909))) (node (node (lf 14027202705) (lf 16912523388) (lf 14027202705) (lf 14027202705)) (node (lf 31339772698647) (lf 9371909854331165917228) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441748167) (lf 1022413882368851988) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577650871) (lf 140752253616160) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698373275) (lf 1035940073541779532) (lf 14698373275) (lf 14698373275)) (node (lf 16980091053) (lf 9298194941127789690934) (lf 16980091053) (lf 16980091053)) (node (lf 69825498701903) (lf 1022439172344627238) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326217) (lf 140751985410108) (lf 3326217) (lf 3326217))) (node (node (lf 12282306727) (lf 138547525812344) (lf 12282306727) (lf 12282306727)) (node (lf 127008023109831) (lf 1008918474770874444) (lf 127008023109831) (lf 127008023109831)) (node (lf 13134568226422340206628) (lf 140752723689542) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3408193)))) (node (node (node (node (lf 286739) (lf 3178833) (lf 286739) (lf 286739)) (node (lf 12416524455) (lf 113261912113206) (lf 12416524455) (lf 12416524455)) (node (lf 14564335817) (lf 8265123242996786741326) (lf 14564335817) (lf 14564335817)) (node (lf 66527500755045) (lf 1044959923018727518) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10403029131) (lf 3506557) (lf 10403029131) (lf 10403029131)) (node (lf 1450153) (lf 138553498501216) (lf 1450153) (lf 1450153)) (node (lf 53331750395977) (lf 9298185957018279116896) (lf 53331750395977) (lf 53331750395977)) (node (lf 140753327751344) (lf 8191201127926667378710) (lf 140753327751344) (lf 140753327751344))) (node (node (lf 1220755) (lf 94567060668460) (lf 1220755) (lf 1220755)) (node (lf 9076626847213796245654) (lf 8043618185729653817398) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798001593970114710) (lf 1022408385213284378) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 208915598770236) (lf 6936804530807277813808) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 14832607381) (lf 119855827861588) (lf 14832607381) (lf 14832607381)) (node (lf 3825606689) (lf 1008908577555513402) (lf 3825606689) (lf 3825606689)) (node (lf 1144036915530088654) (lf 124809335210040) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3211543) (lf 1153030369411907652) (lf 3211543) (lf 3211543)))) (node (node (node (lf 106501) (lf 3391835) (lf 106501) (lf 106501)) (node (lf 1400995) (lf 125356808634426) (lf 1400995) (lf 1400995)) (node (lf 14698504387) (lf 1135020364117508174) (lf 14698504387) (lf 14698504387)) (node (lf 1007727) (lf 140751985016844) (lf 1007727) (lf 1007727))) (node (node (lf 13758734477) (lf 12482723845) (lf 13758734477) (lf 13758734477)) (node (lf 12282388643) (lf 9371765739143089799212) (lf 12282388643) (lf 12282388643)) (node (lf 14027432081) (lf 1022398488668962828) (lf 14027432081) (lf 14027432081)) (node (lf 2023635) (lf 972880883940294682) (lf 2023635) (lf 2023635))) (node (node (lf 1253401) (lf 1026920779524898870) (lf 1253401) (lf 1253401)) (node (lf 32439015923739) (lf 8265069186607118663734) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610379350227) (lf 1022431475360464928) (lf 122610379350227) (lf 122610379350227)) (node (lf 115457101795695841518534718) (lf 999920075367235632) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 2617548835) (lf 117656804851798) (lf 2617548835) (lf 2617548835)) (node (lf 46734412128323) (lf 1008908579166224442) (lf 46734412128323) (lf 46734412128323)) (node (lf 123709890961617) (lf 1022439173821022268) (lf 123709890961617) (lf 123709890961617)) (node (lf 3227941) (lf 1153049061244076102) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1630343) (lf 3506533) (lf 1630343) (lf 1630343)) (node (lf 95119232770189) (lf 117661569302606) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793800333) (lf 126451891093588) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389501029) (lf 990896381156114446) (lf 8389501029) (lf 8389501029))) (node (node (lf 3288604689) (lf 14630469639) (lf 3288604689) (lf 3288604689)) (node (lf 16443220133) (lf 927836089292013612) (lf 16443220133) (lf 16443220133)) (node (lf 46734814781461) (lf 1022439170599796748) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147447) (lf 1153024869437767712) (lf 8121147447) (lf 8121147447))) (node (node (lf 14564139161) (lf 1026922978548154426) (lf 14564139161) (lf 14564139161)) (node (lf 8389107771) (lf 8486484158687564480566) (lf 8389107771) (lf 8389107771)) (node (lf 14832853197) (lf 1044959919126413348) (lf 14832853197) (lf 14832853197)) (node (lf 3227907) (lf 1153025970828460092) (lf 3227907) (lf 3227907))) (node (node (lf 125905692565667) (lf 1035953267681312868) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630687948871) (lf 1144026463994544204) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859683) (lf 1022431477776384068) (lf 1859683) (lf 1859683)) (lf 3408183))) (node (node (node (lf 1384581) (lf 3539315) (lf 1384581) (lf 1384581)) (node (lf 11879637135) (lf 119861129461846) (lf 11879637135) (lf 11879637135)) (node (lf 122609573945547) (lf 1135024762164019286) (lf 122609573945547) (lf 122609573945547)) (node (lf 8523735143) (lf 1153043559927758862) (lf 8523735143) (lf 8523735143))) (node (node (lf 1812111379) (lf 17046757502) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730989123407855638) (lf 981879284820557868) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122610110881943) (lf 124809066479636) (lf 122610110881943) (lf 122610110881943)) (node (lf 1693419988264484920) (lf 140751985213476) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 12684894363) (lf 1144026464464650316) (lf 12684894363) (lf 12684894363)) (node (lf 8523341879) (lf 9372080996614564446262) (lf 8523341879) (lf 8523341879)) (node (lf 69825364418639) (lf 1022418282294476848) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260685) (lf 1153049060572987452) (lf 3260685) (lf 3260685))) (node (node (lf 127005875298467) (lf 1144052852877934716) (lf 127005875298467) (lf 127005875298467)) (node (lf 8486466157489772093574) (lf 9371972922318135263308) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9003074085041039229092) (lf 1022439175163199568) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3178821)))) (node (node (node (node (lf 1597573) (lf 3342673) (lf 1597573) (lf 1597573)) (node (lf 15637749925) (lf 123157516910646) (lf 15637749925) (lf 15637749925)) (node (lf 5302231115) (lf 9298140911126400680014) (lf 5302231115) (lf 5302231115)) (node (lf 66527500738601) (lf 140754334580840) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 11476787339) (lf 3408255) (lf 11476787339) (lf 11476787339)) (node (lf 1466419) (lf 138553766936676) (lf 1466419) (lf 1466419)) (node (lf 12396644407632368042000) (lf 9371981940512506298464) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 974899) (lf 1153025968278323222) (lf 974899) (lf 974899))) (node (node (lf 10256777027746147745798) (lf 837769595174993974) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 3825655849) (lf 9371783759039157452854) (lf 3825655849) (lf 3825655849)) (node (lf 1008925627905540248) (lf 1022421579353014298) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 9445872513900345131228) (lf 1153022671488221232) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 990895282853200020) (lf 126452763508820) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 1441184869865881632) (lf 8043744288718243676218) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 193520556818464) (lf 855787289937690684) (lf 193520556818464) (lf 193520556818464)) (node (lf 3326231) (lf 140751985475652) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1155205) (lf 3539291) (lf 1155205) (lf 1155205)) (node (lf 12550758539) (lf 139650460008506) (lf 12550758539) (lf 12550758539)) (node (lf 44535388872717) (lf 117655797940308) (lf 44535388872717) (lf 44535388872717)) (node (lf 811051) (lf 8191029986742780477454) (lf 811051) (lf 811051))) (node (node (lf 1216014781417381894) (lf 13691297868) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 12416606373) (lf 8412553061706957799468) (lf 12416606373) (lf 12416606373)) (node (lf 1728595) (lf 1022407284762116108) (lf 1728595) (lf 1728595)) (node (lf 2056371) (lf 140751985131546) (lf 2056371) (lf 2056371))) (node (node (lf 2214797333) (lf 100064618807350) (lf 2214797333) (lf 2214797333)) (node (lf 94905178115550791936065562) (lf 9371873831031705026614) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 121510733373595) (lf 140752723378208) (lf 121510733373595) (lf 121510733373595)) (node (lf 140204310257855) (lf 972880885953560632) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 11208532131) (lf 1008926172224684122) (lf 11208532131) (lf 11208532131)) (node (lf 97926681079912863791333380) (lf 9371972912422530613306) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709890896033) (lf 140752723607612) (lf 123709890896033) (lf 123709890896033)) (node (lf 3211559) (lf 999920077514719312) (lf 3211559) (lf 3211559)))) (node (node (node (lf 335889) (lf 3457383) (lf 335889) (lf 335889)) (node (lf 130304007577741) (lf 126457662455886) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898132620) (lf 8265123247394833252438) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389500973) (lf 1153029266276384782) (lf 8389500973) (lf 8389500973))) (node (node (lf 10805715087) (lf 15301910628) (lf 10805715087) (lf 10805715087)) (node (lf 1098981675520901268) (lf 1008900880974118956) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 1531270608053633044) (lf 1022413881966198798) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 7986798679) (lf 1153029267484344352) (lf 7986798679) (lf 7986798679))) (node (node (lf 1270046982567772170) (lf 1144016568860000314) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 12685107373) (lf 8486511180285328752694) (lf 12685107373) (lf 12685107373)) (node (lf 16980353229) (lf 846767996055027750) (lf 16980353229) (lf 16980353229)) (node (lf 3514795) (lf 990900782289698876) (lf 3514795) (lf 3514795))) (node (node (lf 8412490009117514285188) (lf 1144039658604183652) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217821735768159698950) (lf 963882478497087564) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 811043) (lf 1044959921273897028) (lf 811043) (lf 811043)) (lf 3391803))) (node (node (node (lf 1646737) (lf 3424633) (lf 1646737) (lf 1646737)) (node (lf 12819161231) (lf 14362280022) (lf 12819161231) (lf 12819161231)) (node (lf 122609573945487) (lf 9298167939321234718810) (lf 122609573945487) (lf 122609573945487)) (node (lf 15906709713) (lf 1153024868632461332) (lf 15906709713) (lf 15906709713))) (node (node (lf 3422773267) (lf 837764097751072812) (lf 3422773267) (lf 3422773267)) (node (lf 105015777091735) (lf 8486511174787770613804) (lf 105015777091735) (lf 105015777091735)) (node (lf 122609976631495) (lf 1022405086409916438) (lf 122609976631495) (lf 122609976631495)) (node (lf 1007707) (lf 1153018272770555942) (lf 1007707) (lf 1007707))) (node (node (lf 14832328853) (lf 981897977524863054) (lf 14832328853) (lf 14832328853)) (node (lf 17114325179) (lf 8265060181606887161914) (lf 17114325179) (lf 17114325179)) (node (lf 123710025162959) (lf 1022424879364341808) (lf 123710025162959) (lf 123710025162959)) (node (lf 3211535) (lf 972891881472655422) (lf 3211535) (lf 3211535))) (node (node (lf 2751782949) (lf 113261241024556) (lf 2751782949) (lf 2751782949)) (node (lf 5436416071) (lf 1144026463994839116) (lf 5436416071) (lf 5436416071)) (node (lf 57731273252903) (lf 122060287008862) (lf 57731273252903) (lf 57731273252903)) (lf 3293509)))) (node (node (node (node (lf 1597575) (lf 3473749) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 138550679928886) (lf 1400875) (lf 1400875)) (node (lf 6107521035) (lf 9371954909019137376334) (lf 6107521035) (lf 6107521035)) (node (lf 15638241481) (lf 1153024868095590412) (lf 15638241481) (lf 15638241481))) (node (node (lf 7453250302387237781643) (lf 3539327) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3959840803) (lf 139653412798566) (lf 3959840803) (lf 3959840803)) (node (lf 14027448521) (lf 1144039658134372452) (lf 14027448521) (lf 14027448521)) (node (lf 13651140118577370775602) (lf 1153030366324899862) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 118207768879251) (lf 927841587722567734) (lf 118207768879251) (lf 118207768879251)) (node (lf 11511308765289750265880) (lf 8265060179407863906358) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 123159866572952) (lf 1022408385615937568) (lf 123159866572952) (lf 123159866572952)) (node (lf 9335178535360133824700) (lf 1153025970023153712) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1318945) (lf 139646903238740) (lf 1318945) (lf 1318945)) (node (lf 13356277955) (lf 9371909862027747311674) (lf 13356277955) (lf 13356277955)) (node (lf 141302345490653) (lf 891816086956720188) (lf 141302345490653) (lf 141302345490653)) (node (lf 3277083) (lf 990906280519008326) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1105927) (lf 3440993) (lf 1105927) (lf 1105927)) (node (lf 33538393350181) (lf 119860458373196) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912724082885) (lf 119854821228628) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941707) (lf 1153009475066789902) (lf 1941707) (lf 1941707))) (node (node (lf 1187857) (lf 13825064967) (lf 1187857) (lf 1187857)) (node (lf 12013838485) (lf 8265060173910305767468) (lf 12013838485) (lf 12013838485)) (node (lf 6107619411) (lf 846753702403866636) (lf 6107619411) (lf 6107619411)) (node (lf 9224480056518695862450) (lf 990888685782564896) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805780631) (lf 1144014369970962486) (lf 10805780631) (lf 10805780631)) (node (lf 105015911276699) (lf 1144014369366638646) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224371956933029675210) (lf 1022420480512458788) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1148555360443547838) (lf 990896383974686776) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 8338730055520019054755) (lf 1035947770123173978) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 918844288368394372) (lf 8043708269816829296716) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 141302345441441) (lf 1022431477373730878) (lf 141302345441441) (lf 141302345441441)) (node (lf 3326247) (lf 127558114541672) (lf 3326247) (lf 3326247)))) (node (node (node (lf 598057) (lf 3457387) (lf 598057) (lf 598057)) (node (lf 8707655931444491223180) (lf 14362001492) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535523139599) (lf 8412724221582542372950) (lf 44535523139599) (lf 44535523139599)) (node (lf 1941709) (lf 990906276760911886) (lf 1941709) (lf 1941709))) (node (node (lf 11879456909) (lf 15436144742) (lf 11879456909) (lf 11879456909)) (node (lf 1499191) (lf 8265105209906579554348) (lf 1499191) (lf 1499191)) (node (lf 12618104422856248672326) (lf 124809334865934) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17114783959) (lf 120960775880736) (lf 17114783959) (lf 17114783959))) (node (node (lf 12550627475) (lf 963882479503720524) (lf 12550627475) (lf 12550627475)) (node (lf 16980091067) (lf 8486529194683838267446) (lf 16980091067) (lf 16980091067)) (node (lf 53332690034767) (lf 1022425978204897318) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211529) (lf 8191291220809935880252) (lf 3211529) (lf 3211529))) (node (node (lf 10847144904496058220550) (lf 1135033558861054054) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 127008023060679) (lf 8486484170782192386124) (lf 127008023060679) (lf 127008023060679)) (node (lf 1859747) (lf 124809066889286) (lf 1859747) (lf 1859747)) (lf 3522875))) (node (node (node (lf 7379454317793767374980) (lf 3539321) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 104465417158798) (lf 125358956118106) (lf 104465417158798) (lf 104465417158798)) (node (lf 122609439662223) (lf 9298185953719744233562) (lf 122609439662223) (lf 122609439662223)) (node (lf 15906513073) (lf 1044953870738718740) (lf 15906513073) (lf 15906513073))) (node (node (lf 12013723795) (lf 94566926155820) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669463) (lf 9298185928430976794668) (lf 135802102669463) (lf 135802102669463)) (node (lf 122609976533143) (lf 1022421579084578838) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056411) (lf 1153024869840420902) (lf 2056411) (lf 2056411))) (node (node (lf 10805747853) (lf 1035941172919189582) (lf 10805747853) (lf 10805747853)) (node (lf 4228358193) (lf 7896134307331279798330) (lf 4228358193) (lf 4228358193)) (node (lf 140202699612375) (lf 1044959919931719728) (lf 140202699612375) (lf 140202699612375)) (node (lf 3326223) (lf 1044953873557291070) (lf 3326223) (lf 3326223))) (node (node (lf 3288670245) (lf 123156845821996) (lf 3288670245) (lf 3288670245)) (node (lf 7047094345) (lf 113257751412814) (lf 7047094345) (lf 7047094345)) (node (lf 135805324288167) (lf 17181728984) (lf 135805324288167) (lf 135805324288167)) (lf 3227975))))) (node (node (node (node (node (lf 155659) (lf 3490125) (lf 155659) (lf 155659)) (node (lf 7046897705) (lf 139649520484396) (lf 7046897705) (lf 7046897705)) (node (lf 14027399365) (lf 963883578008715342) (lf 14027399365) (lf 14027399365)) (node (lf 9076843046387410583718) (lf 17181671523) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 2885902347) (lf 3416479) (lf 2885902347) (lf 2885902347)) (node (lf 11879686313) (lf 125359358771296) (lf 11879686313) (lf 11879686313)) (node (lf 999912930287337614) (lf 1144034160576233562) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 140753327947984) (lf 1153012774138593302) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 1220629) (lf 1026915281966759980) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 9372080991117006307372) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571222) (lf 140752723296278) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 208915598884924) (lf 140751985229862) (lf 208915598884924) (lf 208915598884924))) (node (node (lf 14832607393) (lf 1144027563976278094) (lf 14832607393) (lf 14832607393)) (node (lf 4094107697) (lf 9298086856935755857978) (lf 4094107697) (lf 4094107697)) (node (lf 1144037465621479638) (lf 1022421581366280248) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3293461) (lf 7674737355146901635140) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597587) (lf 3473751) (lf 1597587) (lf 1597587)) (node (lf 11611234467) (lf 117660227125306) (lf 11611234467) (lf 11611234467)) (node (lf 13893198019) (lf 1035941172046774350) (lf 13893198019) (lf 13893198019)) (node (lf 893003) (lf 1153035863212032012) (lf 893003) (lf 893003))) (node (node (lf 11610988683) (lf 12214902838) (lf 11610988683) (lf 11610988683)) (node (lf 1466531) (lf 7600878308063751618604) (lf 1466531) (lf 1466531)) (node (lf 14027432137) (lf 1144052852273938552) (lf 14027432137) (lf 14027432137)) (node (lf 2007219) (lf 1153043560464629782) (lf 2007219) (lf 2007219))) (node (node (lf 7896026202252887867526) (lf 981884783251111990) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 34638710399003) (lf 9371864823832450269238) (lf 34638710399003) (lf 34638710399003)) (node (lf 12765696389844702937114) (lf 1022421579755667488) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 14093884496544902529086) (lf 120960776011824) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 15100813457) (lf 1026938371845161046) (lf 15100813457) (lf 15100813457)) (node (lf 14161633475) (lf 9371927876426256826426) (lf 14161633475) (lf 14161633475)) (node (lf 141302345490641) (lf 120958896332860) (lf 141302345490641) (lf 141302345490641)) (node (lf 3326241) (lf 999920076843630662) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1171591) (lf 3391845) (lf 1171591) (lf 1171591)) (node (lf 90673421238059478307651596) (lf 138552156323916) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912724033677) (lf 123153356161108) (lf 114912724033677) (lf 114912724033677)) (node (lf 1663147) (lf 1153022669206519822) (lf 1663147) (lf 1663147))) (node (node (lf 2214731789) (lf 14362402902) (lf 2214731789) (lf 2214731789)) (node (lf 16443187365) (lf 927836086876094508) (lf 16443187365) (lf 16443187365)) (node (lf 14698569923) (lf 1022431474018287628) (lf 14698569923) (lf 14698569923)) (node (lf 8523817079) (lf 972880884342947872) (lf 8523817079) (lf 8523817079))) (node (node (lf 14563877013) (lf 981886982408585274) (lf 14563877013) (lf 14563877013)) (node (lf 9224227823600260169882) (lf 9371909859828724056118) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709890977997) (lf 124809066610724) (lf 123709890977997) (lf 123709890977997)) (node (lf 141304291885280) (lf 972881985733640252) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 10773348921001831055364) (lf 1135030260460388448) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1630279) (lf 981896874993287244) (lf 1630279) (lf 1630279)) (node (lf 9445746397716005126304) (lf 140752723623998) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3309873) (lf 140752388325470) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1646727) (lf 3391859) (lf 1646727) (lf 1646727)) (node (lf 12819243179) (lf 983124) (lf 12819243179) (lf 12819243179)) (node (lf 100949364644900102929465414) (lf 9371972927815693402198) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980484301) (lf 140751985033230) (lf 16980484301) (lf 16980484301))) (node (node (lf 7674638256168252850316) (lf 16912449543) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 34638307680279) (lf 8265123224305089069100) (lf 34638307680279) (lf 34638307680279)) (node (lf 119311441748119) (lf 846758100450377748) (lf 119311441748119) (lf 119311441748119)) (node (lf 206716307161192) (lf 1153012775078117412) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 981886983751221386) (lf 112158239719429) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1564735) (lf 9371981917422762115126) (lf 1564735) (lf 1564735)) (node (lf 52232909938767) (lf 1044959919260631078) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178765) (lf 999920076172542012) (lf 3178765) (lf 3178765))) (node (node (lf 127005875314855) (lf 139646903238776) (lf 127005875314855) (lf 127005875314855)) (node (lf 7896134315035445444742) (lf 9298167931624653324364) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13134568224772871192612) (lf 140754334302278) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3522881)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211601) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637749927) (lf 12214501430) (lf 15637749927) (lf 15637749927)) (node (lf 15638077641) (lf 8412697195586731589710) (lf 15638077641) (lf 15638077641)) (node (lf 66527500755017) (lf 140752723886174) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11476770955) (lf 3539325) (lf 11476770955) (lf 11476770955)) (node (lf 1450129) (lf 139653010145376) (lf 1450129) (lf 1450129)) (node (lf 101553310987325458780586000) (lf 9371972933313251541088) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 140753059315888) (lf 1153024868766679062) (lf 140753059315888) (lf 140753059315888))) (node (node (lf 1253525) (lf 1135001673023848492) (lf 1253525) (lf 1253525)) (node (lf 9076653869361651826838) (lf 8264979114614571089974) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622509769) (lf 1022413882771505178) (lf 123709622509769) (lf 123709622509769)) (node (lf 141304224653533) (lf 972878686393401392) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14832607373) (lf 123154228576340) (lf 14832607373) (lf 14832607373)) (node (lf 1441185969646010416) (lf 1026922976333430842) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1843297) (lf 1044959920468590648) (lf 1843297) (lf 1843297)) (node (lf 3227927) (lf 990906280384790596) (lf 3227927) (lf 3227927)))) (node (node (node (lf 172037) (lf 3440987) (lf 172037) (lf 172037)) (node (lf 1532075) (lf 126456320278586) (lf 1532075) (lf 1532075)) (node (lf 14698504331) (lf 1144027563506466894) (lf 14698504331) (lf 14698504331)) (node (lf 909387) (lf 999920072951316492) (lf 909387) (lf 909387))) (node (node (lf 7527046280383705464964) (lf 12483338298) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12282388627) (lf 7527109346167288709164) (lf 12282388627) (lf 12282388627)) (node (lf 15101206729) (lf 1022399588180606988) (lf 15101206729) (lf 15101206729)) (node (lf 2023603) (lf 1153024869035114522) (lf 2023603) (lf 2023603))) (node (node (lf 1677910037) (lf 1026920779659116598) (lf 1677910037) (lf 1677910037)) (node (lf 94905178124558541550665770) (lf 8412643139197063512118) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122610379350219) (lf 124809066577952) (lf 122610379350219) (lf 122610379350219)) (node (lf 141304358953183) (lf 140752253747248) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 2885984291) (lf 1135024762768031830) (lf 2885984291) (lf 2885984291)) (node (lf 55531042021443) (lf 9298167921729048674362) (lf 55531042021443) (lf 55531042021443)) (node (lf 141302345474265) (lf 1044938474623098940) (lf 141302345474265) (lf 141302345474265)) (node (lf 3260709) (lf 120960776274000) (lf 3260709) (lf 3260709)))) (node (node (node (lf 204807) (lf 3359079) (lf 204807) (lf 204807)) (node (lf 103915728511141) (lf 119860592590926) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854109071898132676) (lf 1144040757645852756) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315693645) (lf 7305793436785970806798) (lf 7315693645) (lf 7315693645))) (node (node (lf 5436088337) (lf 14630838362) (lf 5436088337) (lf 5436088337)) (node (lf 16443220117) (lf 9298086849239174463532) (lf 16443220117) (lf 16443220117)) (node (lf 186922681647172) (lf 1044959917515800588) (lf 186922681647172) (lf 186922681647172)) (node (lf 8523800679) (lf 990896382364074016) (lf 8523800679) (lf 8523800679))) (node (node (lf 1269787) (lf 102263642062906) (lf 1269787) (lf 1269787)) (node (lf 68723570860077) (lf 981884782378696758) (lf 68723570860077) (lf 68723570860077)) (node (lf 16980353243) (lf 140752723410980) (lf 16980353243) (lf 16980353243)) (node (lf 3260675) (lf 972885284268572732) (lf 3260675) (lf 3260675))) (node (node (lf 15369281699) (lf 1135032459349426276) (lf 15369281699) (lf 15369281699)) (node (lf 98530627489893313900199942) (lf 8043744298613848326220) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 827491) (lf 124809066872900) (lf 827491) (lf 827491)) (lf 3424567))) (node (node (node (lf 1646725) (lf 3252619) (lf 1646725) (lf 1646725)) (node (lf 12819243151) (lf 123159664394326) (lf 12819243151) (lf 12819243151)) (node (lf 114912858300559) (lf 1144031961552978006) (lf 114912858300559) (lf 114912858300559)) (node (lf 7449927759) (lf 1153049057485979662) (lf 7449927759) (lf 7449927759))) (node (node (lf 3422724115) (lf 819749699107340332) (lf 3422724115) (lf 3422724115)) (node (lf 105015777091763) (lf 9298140892434703007788) (lf 105015777091763) (lf 105015777091763)) (node (lf 135804250415303) (lf 124809334915092) (lf 135804250415303) (lf 135804250415303)) (node (lf 206716307046456) (lf 1153049058962374692) (lf 206716307046456) (lf 206716307046456))) (node (node (lf 14832378011) (lf 1144026464598868044) (lf 14832378011) (lf 14832378011)) (node (lf 69823216705591) (lf 7600977394952135344186) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025195735) (lf 846773493613166640) (lf 123710025195735) (lf 123710025195735)) (node (lf 3293453) (lf 1153029269497610302) (lf 3293453) (lf 3293453))) (node (node (lf 15503646887) (lf 100067101294636) (lf 15503646887) (lf 15503646887)) (node (lf 8486466157489704943750) (lf 9298194953222417596492) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8707908163813707907236) (lf 1044959922079203408) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3195205)))) (node (node (node (node (lf 1138823) (lf 3375445) (lf 1138823) (lf 1138823)) (node (lf 12416589993) (lf 125356540198966) (lf 12416589993) (lf 12416589993)) (node (lf 6107537483) (lf 9371927887421373104206) (lf 6107537483) (lf 6107537483)) (node (lf 15638257893) (lf 1152999579327774732) (lf 15638257893) (lf 15638257893))) (node (node (lf 13624270987) (lf 3441023) (lf 13624270987) (lf 13624270987)) (node (lf 3959873587) (lf 139653278580836) (lf 3959873587) (lf 3959873587)) (node (lf 123709085573325) (lf 1144037459111116896) (lf 123709085573325) (lf 123709085573325)) (node (lf 811091) (lf 1153029266813255702) (lf 811091) (lf 811091))) (node (node (lf 84023517546404981246148614) (lf 837769595309211702) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8120639543) (lf 7600977392753112088630) (lf 8120639543) (lf 8120639543)) (node (lf 123159866687640) (lf 1022424877887946778) (lf 123159866687640) (lf 123159866687640)) (node (lf 9445872513900345131196) (lf 972880885416689712) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 990895282853200012) (lf 126452897726548) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 1597507) (lf 8265105217603160948794) (lf 1597507) (lf 1597507)) (node (lf 193520556703776) (lf 1022421581634715708) (lf 193520556703776) (lf 193520556703776)) (node (lf 3162395) (lf 999920076709412932) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1220741) (lf 3318163) (lf 1220741) (lf 1220741)) (node (lf 1417261) (lf 113263388508236) (lf 1417261) (lf 1417261)) (node (lf 12249124497688531386436) (lf 1144031961552699476) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 614443) (lf 1153003977508569102) (lf 614443) (lf 614443))) (node (node (lf 13892722831) (lf 13691314252) (lf 13892722831) (lf 13892722831)) (node (lf 12416606357) (lf 837764096744439852) (lf 12416606357) (lf 12416606357)) (node (lf 5839167571) (lf 1022408384273760268) (lf 5839167571) (lf 5839167571)) (node (lf 1859795) (lf 140752253567002) (lf 1859795) (lf 1859795))) (node (node (lf 3825410069) (lf 1135007170581987382) (lf 3825410069) (lf 3825410069)) (node (lf 94905178124557991190806554) (lf 981884780365381686) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 122610245066955) (lf 1022408385884373028) (lf 122610245066955) (lf 122610245066955)) (node (lf 1153061709118619870) (lf 1153024871048380472) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 11476967587) (lf 1008926172358901850) (lf 11476967587) (lf 11476967587)) (node (lf 125907571876035) (lf 9371981919621785370682) (lf 125907571876035) (lf 125907571876035)) (node (lf 141302345474209) (lf 140754334220348) (lf 141302345474209) (lf 141302345474209)) (node (lf 3227943) (lf 140752254009424) (lf 3227943) (lf 3227943)))) (node (node (node (lf 598033) (lf 3506535) (lf 598033) (lf 598033)) (node (lf 130303739076749) (lf 13825409102) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854107422429315212) (lf 8412697199984778100822) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315497005) (lf 972886380693209102) (lf 7315497005) (lf 7315497005))) (node (node (lf 11879456911) (lf 15301927012) (lf 11879456911) (lf 11879456911)) (node (lf 1098979476094877844) (lf 94566053740588) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 186922681532436) (lf 846754801915494414) (lf 186922681532436) (lf 186922681532436)) (node (lf 7986798647) (lf 8191246169420499304480) (lf 7986798647) (lf 7986798647))) (node (node (lf 1270064574753816586) (lf 1144016568994218042) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1548475) (lf 1008906380142968886) (lf 1548475) (lf 1548475)) (node (lf 1135030266232520908) (lf 1022420480646676518) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3547567) (lf 1153030368875036732) (lf 3547567) (lf 3547567))) (node (node (lf 1368103) (lf 1144039658134208519) (lf 1368103) (lf 1368103)) (node (lf 113812943986883) (lf 9371909871923351961676) (lf 113812943986883) (lf 113812943986883)) (node (lf 1876195) (lf 140752723673156) (lf 1876195) (lf 1876195)) (lf 3440955))) (node (node (node (lf 1384601) (lf 3449251) (lf 1384601) (lf 1384601)) (node (lf 104465417191590) (lf 138552827412566) (lf 104465417191590) (lf 104465417191590)) (node (lf 122609439695047) (lf 9371954915616207143002) (lf 122609439695047) (lf 122609439695047)) (node (lf 15906709681) (lf 990896381558767636) (lf 15906709681) (lf 15906709681))) (node (node (lf 10134659219) (lf 918828890909671468) (lf 10134659219) (lf 10134659219)) (node (lf 135802505339063) (lf 1008900882584829996) (lf 135802505339063) (lf 135802505339063)) (node (lf 122609976631447) (lf 1022413882503069718) (lf 122609976631447) (lf 122609976631447)) (node (lf 1007675) (lf 7674674288259443916838) (lf 1007675) (lf 1007675))) (node (node (lf 12684845197) (lf 1008919575154917454) (lf 12684845197) (lf 12684845197)) (node (lf 17114325175) (lf 8412634134196832010298) (lf 17114325175) (lf 17114325175)) (node (lf 140202833862871) (lf 1022431476434206768) (lf 140202833862871) (lf 140202833862871)) (node (lf 3244303) (lf 1153035866567475262) (lf 3244303) (lf 3244303))) (node (node (lf 3288670247) (lf 11543412780) (lf 3288670247) (lf 3288670247)) (node (lf 7047028807) (lf 9372081008709192351820) (lf 7047028807) (lf 7047028807)) (node (lf 108203214782563847118798918) (lf 124809469689950) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3342661)))) (node (node (node (node (lf 1204363) (lf 3490133) (lf 1204363) (lf 1204363)) (node (lf 3959791659) (lf 139650191573046) (lf 3959791659) (lf 3959791659)) (node (lf 13893214411) (lf 8486529207877977800782) (lf 13893214411) (lf 13893214411)) (node (lf 15638241449) (lf 990896381021896716) (lf 15638241449) (lf 15638241449))) (node (node (lf 1155085) (lf 125353386082309) (lf 1155085) (lf 1155085)) (node (lf 3959840787) (lf 16912449656) (lf 3959840787) (lf 3959840787)) (node (lf 15101206735) (lf 9372081021903331885156) (lf 15101206735) (lf 15101206735)) (node (lf 2023669) (lf 8191291199919214952470) (lf 2023669) (lf 2023669))) (node (node (lf 118209782161559) (lf 927841587856785462) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639145) (lf 8412634131997808754742) (lf 12416639145) (lf 12416639145)) (node (lf 1794139) (lf 1022413883174158368) (lf 1794139) (lf 1794139)) (node (lf 2089087) (lf 1153029268558086192) (lf 2089087) (lf 2089087))) (node (node (lf 6509830169) (lf 139647037456468) (lf 6509830169) (lf 6509830169)) (node (lf 13624713411) (lf 8265123232001670463546) (lf 13624713411) (lf 13624713411)) (node (lf 123710025212065) (lf 936852083230507068) (lf 123710025212065) (lf 123710025212065)) (node (lf 3178785) (lf 1153035867104346182) (lf 3178785) (lf 3178785)))) (node (node (node (lf 122887) (lf 3473761) (lf 122887) (lf 122887)) (node (lf 26941055082509) (lf 123158993305676) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301387) (lf 1135026961187029076) (lf 121510062301387) (lf 121510062301387)) (node (lf 1941675) (lf 1153011674090078222) (lf 1941675) (lf 1941675))) (node (node (lf 1140973581) (lf 13825531982) (lf 1140973581) (lf 1140973581)) (node (lf 12685090981) (lf 8412634126500250615852) (lf 12685090981) (lf 12685090981)) (node (lf 6107586579) (lf 1022420478901846028) (lf 6107586579) (lf 6107586579)) (node (lf 16980549861) (lf 1153018272367902752) (lf 16980549861) (lf 16980549861))) (node (node (lf 12416393367) (lf 918836587625283642) (lf 12416393367) (lf 12416393367)) (node (lf 105015911211163) (lf 8265105215404137693238) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956933029675162) (lf 1022421580024102948) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249067261) (lf 1153025970560024632) (lf 17249067261) (lf 17249067261))) (node (node (lf 1351717) (lf 119854821228549) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 8486430127586663841868) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 141302345375905) (lf 118760007295038) (lf 141302345375905) (lf 141302345375905)) (node (lf 3244331) (lf 17181671640) (lf 3244331) (lf 3244331)))) (node (node (node (lf 79791760605869320014184452) (lf 3506539) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8707709976289488486540) (lf 14630469716) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232238784583) (lf 8486511197877514797142) (lf 52232238784583) (lf 52232238784583)) (node (lf 1941677) (lf 8191291195521168441358) (lf 1941677) (lf 1941677))) (node (node (lf 14026940557) (lf 1089656) (lf 14026940557) (lf 14026940557)) (node (lf 31339772796951) (lf 8412679162496524402732) (lf 31339772796951) (lf 31339772796951)) (node (lf 12618104422856248672278) (lf 140752723230734) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17114783927) (lf 999917875270238240) (lf 17114783927) (lf 17114783927))) (node (node (lf 14698111123) (lf 1026932871938015237) (lf 14698111123) (lf 14698111123)) (node (lf 1548461) (lf 1026920778652483638) (lf 1548461) (lf 1548461)) (node (lf 69825498701915) (lf 124809066627110) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227913) (lf 1153035866433257532) (lf 3227913) (lf 3227913))) (node (node (lf 88859811120682653817520134) (lf 1135033558995271782) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 118211393151171) (lf 981896877006602316) (lf 118211393151171) (lf 118211393151171)) (node (lf 1876069) (lf 124809335324742) (lf 1876069) (lf 1876069)) (lf 3309885))) (node (node (node (lf 1006739467) (lf 3187075) (lf 1006739467) (lf 1006739467)) (node (lf 104465014505614) (lf 126458467762266) (lf 104465014505614) (lf 104465014505614)) (node (lf 999913480378728646) (lf 9371972930014716657754) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 17248886993) (lf 140751985082388) (lf 17248886993) (lf 17248886993))) (node (node (lf 14161207443) (lf 94567060373548) (lf 14161207443) (lf 14161207443)) (node (lf 105015642841239) (lf 9371972904725949218860) (lf 105015642841239) (lf 105015642841239)) (node (lf 135804653068439) (lf 1022424877619511318) (lf 135804653068439) (lf 135804653068439)) (node (lf 2056379) (lf 7674701309857208188966) (lf 2056379) (lf 2056379))) (node (node (lf 12684894357) (lf 1035941173053407310) (lf 12684894357) (lf 12684894357)) (node (lf 4228358177) (lf 8043708259921224646714) (lf 4228358177) (lf 4228358177)) (node (lf 140202699612367) (lf 140752723509296) (lf 140202699612367) (lf 140202699612367)) (node (lf 3178773) (lf 140751985426494) (lf 3178773) (lf 3178773))) (node (node (lf 3825541157) (lf 125355869110316) (lf 3825541157) (lf 3825541157)) (node (lf 13490512069) (lf 1144027563506171982) (lf 13490512069) (lf 13490512069)) (node (lf 128108608413863) (lf 17181925592) (lf 128108608413863) (lf 128108608413863)) (lf 3260743))))) (node (node (node (node (node (lf 286731) (lf 3359055) (lf 286731) (lf 286731)) (node (lf 11342766245) (lf 102266795671606) (lf 11342766245) (lf 11342766245)) (node (lf 14564270277) (lf 9298122896727891165262) (lf 14564270277) (lf 14564270277)) (node (lf 1108012517094375590) (lf 17181728988) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 5033385995) (lf 3441021) (lf 5033385995) (lf 5033385995)) (node (lf 11879686289) (lf 126458870415456) (lf 11879686289) (lf 11879686289)) (node (lf 1712209) (lf 9372081016405773746266) (lf 1712209) (lf 1712209)) (node (lf 140753327947952) (lf 1153018271696814102) (lf 140753327947952) (lf 140753327947952))) (node (node (lf 1243006692703223812) (lf 1035922481221517356) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 9076653869361651925158) (lf 7600896327959819272246) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076770979996205891734) (lf 1022405086678351898) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1711436586065690684) (lf 999920074696146982) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 12684796045) (lf 1144027564110495822) (lf 12684796045) (lf 12684796045)) (node (lf 4094107681) (lf 9371873833230728282170) (lf 4094107681) (lf 4094107681)) (node (lf 1144037465621479630) (lf 1022424879901212728) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3326229) (lf 972886384317087812) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597603) (lf 3490135) (lf 1597603) (lf 1597603)) (node (lf 12550774955) (lf 119859250413626) (lf 12550774955) (lf 12550774955)) (node (lf 14698537163) (lf 9298194954321929224270) (lf 14698537163) (lf 14698537163)) (node (lf 892971) (lf 120960775716876) (lf 892971) (lf 892971))) (node (node (lf 13758472331) (lf 12214255623) (lf 13758472331) (lf 13758472331)) (node (lf 1466515) (lf 819749695819005996) (lf 1466515) (lf 1466515)) (node (lf 15101206733) (lf 138001326563388) (lf 15101206733) (lf 15101206733)) (node (lf 2056439) (lf 1153049058022850582) (lf 2056439) (lf 2056439))) (node (node (lf 963870386017198214) (lf 981884783385329718) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 33539064487963) (lf 7896134305132256542774) (lf 33539064487963) (lf 33539064487963)) (node (lf 12765696388194831515674) (lf 1022424878290599968) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 14093884496544902398014) (lf 999917876343980080) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 123156108083344) (lf 1035945570965700694) (lf 123156108083344) (lf 123156108083344)) (node (lf 8338874188302428700867) (lf 8412724206189379584058) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025113761) (lf 124809335242812) (lf 123710025113761) (lf 123710025113761)) (node (lf 3178789) (lf 140752253927494) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1237127) (lf 3424613) (lf 1237127) (lf 1237127)) (node (lf 90673421238057828838834188) (lf 139651667968076) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121510062301325) (lf 1144037459110920276) (lf 121510062301325) (lf 121510062301325)) (node (lf 1126029664382959786) (lf 990895281644470286) (lf 1126029664382959786) (lf 1126029664382959786))) (node (node (lf 3288473613) (lf 14630469637) (lf 3288473613) (lf 3288473613)) (node (lf 16443187349) (lf 8043708252224643252268) (lf 16443187349) (lf 16443187349)) (node (lf 14698569875) (lf 124809066414092) (lf 14698569875) (lf 14698569875)) (node (lf 8121147495) (lf 990895282852429856) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416458905) (lf 1008908580038639674) (lf 12416458905) (lf 12416458905)) (node (lf 1548349) (lf 8265123229802647207990) (lf 1548349) (lf 1548349)) (node (lf 139103322218715) (lf 124809335046180) (lf 139103322218715) (lf 139103322218715)) (node (lf 3162371) (lf 990896384243122236) (lf 3162371) (lf 3162371))) (node (node (lf 11342749859) (lf 1144037459715145824) (lf 11342749859) (lf 11342749859)) (node (lf 56630151028807) (lf 1008918473160163404) (lf 56630151028807) (lf 56630151028807)) (node (lf 9445746397715736690848) (lf 140754334236734) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3277107) (lf 140753059414120) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1187973) (lf 3424627) (lf 1187973) (lf 1187973)) (node (lf 11879669903) (lf 16912449620) (lf 11879669903) (lf 11879669903)) (node (lf 100949364644899552838074382) (lf 9298194958719975735382) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16980484269) (lf 999920073085534222) (lf 16980484269) (lf 16980484269))) (node (node (lf 1204243) (lf 16912539772) (lf 1204243) (lf 1204243)) (node (lf 34638307581975) (lf 8412697176895033917484) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610110881991) (lf 1022420479438716948) (lf 122610110881991) (lf 122610110881991)) (node (lf 1693419988264484920) (lf 972886382169604132) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 10805797013) (lf 112159246712908) (lf 10805797013) (lf 10805797013)) (node (lf 4228341815) (lf 1135007169977974838) (lf 4228341815) (lf 4228341815)) (node (lf 69825364451415) (lf 140752723427366) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195149) (lf 140752253845564) (lf 3195149) (lf 3195149))) (node (node (lf 12282290339) (lf 139647037456504) (lf 12282290339) (lf 12282290339)) (node (lf 8486430125394151096454) (lf 9371954907919625748556) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108474179749) (lf 124809066971216) (lf 128108474179749) (lf 128108474179749)) (lf 3547567)))) (node (node (node (node (lf 1138821) (lf 3244369) (lf 1138821) (lf 1138821)) (node (lf 11879653541) (lf 117659958689846) (lf 11879653541) (lf 11879653541)) (node (lf 15638143177) (lf 8486484171881704013902) (lf 15638143177) (lf 15638143177)) (node (lf 66527500754985) (lf 140754334498910) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 13624254603) (lf 3359103) (lf 13624254603) (lf 13624254603)) (node (lf 11879686313) (lf 126459138850916) (lf 11879686313) (lf 11879686313)) (node (lf 12396576851988690042896) (lf 1035951067651424352) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 974947) (lf 7674701301061115166742) (lf 974947) (lf 974947))) (node (node (lf 1237015) (lf 1144008872278605868) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 8412553067204515938358) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509721) (lf 846761398985261082) (lf 123709622509721) (lf 123709622509721)) (node (lf 141304224522429) (lf 990893084902883376) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 846764701211852940) (lf 125351037140997) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1441185969646010400) (lf 102262635135034) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 53332689952801) (lf 140749837197368) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277079) (lf 8191291225207982391364) (lf 3277079) (lf 3277079)))) (node (node (node (lf 303109) (lf 3473755) (lf 303109) (lf 303109)) (node (lf 1400971) (lf 12483231802) (lf 1400971) (lf 1400971)) (node (lf 8043708269824413548682) (lf 981902372551442516) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 909355) (lf 140752253452300) (lf 909355) (lf 909355))) (node (node (lf 1215980696489771014) (lf 12482723847) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 12550824099) (lf 837764094328520748) (lf 12550824099) (lf 12550824099)) (node (lf 15101206673) (lf 1022401787203895308) (lf 15101206673) (lf 15101206673)) (node (lf 2056419) (lf 1153025968546758682) (lf 2056419) (lf 2056419))) (node (node (lf 2214797335) (lf 1035927978779656246) (lf 2214797335) (lf 2214797335)) (node (lf 94905178124558541550665754) (lf 8486430115492035936310) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610379350171) (lf 124809335013408) (lf 122610379350171) (lf 122610379350171)) (node (lf 141304358953151) (lf 1153043562209460272) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 3422871587) (lf 1135024762902249558) (lf 3422871587) (lf 3422871587)) (node (lf 55531042054213) (lf 9371954898024021098554) (lf 55531042054213) (lf 55531042054213)) (node (lf 123709890961569) (lf 1044959920737026108) (lf 123709890961569) (lf 123709890961569)) (node (lf 3309861) (lf 999917878491463760) (lf 3309861) (lf 3309861)))) (node (node (node (lf 204805) (lf 3408231) (lf 204805) (lf 204805)) (node (lf 97318390243469) (lf 123159127523406) (lf 97318390243469) (lf 97318390243469)) (node (lf 8117504253868195217548) (lf 139646433427540) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315693613) (lf 7674728318260832927758) (lf 7315693613) (lf 7315693613))) (node (node (lf 5436219409) (lf 15033475168) (lf 5436219409) (lf 5436219409)) (node (lf 846777896962130068) (lf 963864884029325356) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 186922681647124) (lf 140752723214348) (lf 186922681647124) (lf 186922681647124)) (node (lf 8523800663) (lf 8191210140623480274976) (lf 8523800663) (lf 8523800663))) (node (node (lf 50031738707987) (lf 1135009369605242938) (lf 50031738707987) (lf 50031738707987)) (node (lf 8389107757) (lf 9371927874227233570870) (lf 8389107757) (lf 8389107757)) (node (lf 15101305037) (lf 1022413883576811558) (lf 15101305037) (lf 15101305037)) (node (lf 3293443) (lf 990899682778054716) (lf 3293443) (lf 3293443))) (node (node (lf 11611218085) (lf 1135032459483644004) (lf 11611218085) (lf 11611218085)) (node (lf 98531217785703672605851654) (lf 8265105227498765598796) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 843875) (lf 124809335308356) (lf 843875) (lf 843875)) (lf 3178809))) (node (node (node (lf 1253521) (lf 3375481) (lf 1253521) (lf 1253521)) (node (lf 11476983951) (lf 125358687682646) (lf 11476983951) (lf 11476983951)) (node (lf 122609573945543) (lf 9372081014206750490710) (lf 122609573945543) (lf 122609573945543)) (node (lf 8523735119) (lf 1153018271562596372) (lf 8523735119) (lf 8523735119))) (node (node (lf 5570207763) (lf 819749699241558060) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957911) (lf 9371927868729675431980) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441649815) (lf 140752723279892) (lf 119311441649815) (lf 119311441649815)) (node (lf 1024123) (lf 6789194543922755797030) (lf 1024123) (lf 1024123))) (node (node (lf 10403094669) (lf 113258758045774) (lf 10403094669) (lf 10403094669)) (node (lf 12819325111) (lf 918836584202731578) (lf 12819325111) (lf 12819325111)) (node (lf 123710025195727) (lf 1022420481317765168) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326221) (lf 990900782423916606) (lf 3326221) (lf 3326221))) (node (node (lf 8486322021408760414342) (lf 102266124582956) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1646665) (lf 9371981929517390020684) (lf 1646665) (lf 1646665)) (node (lf 9003074083391570215076) (lf 140752723771472) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3227973)))) (node (node (node (node (lf 1204359) (lf 3391829) (lf 1204359) (lf 1204359)) (node (lf 15637815465) (lf 126456051843126) (lf 15637815465) (lf 15637815465)) (node (lf 6107553867) (lf 8412724217184495861838) (lf 6107553867) (lf 6107553867)) (node (lf 15638257865) (lf 1153018271025725452) (lf 15638257865) (lf 15638257865))) (node (node (lf 11476885643) (lf 3473791) (lf 11476885643) (lf 11476885643)) (node (lf 3691405347) (lf 15436021862) (lf 3691405347) (lf 3691405347)) (node (lf 14027448525) (lf 9372081019704308629600) (lf 14027448525) (lf 14027448525)) (node (lf 811059) (lf 972886381230080022) (lf 811059) (lf 811059))) (node (node (lf 10256777044238889312262) (lf 918834388467810358) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 8120639529) (lf 918834385179476022) (lf 8120639529) (lf 8120639529)) (node (lf 119311374549144) (lf 124809066528794) (lf 119311374549144) (lf 119311374549144)) (node (lf 9445872513900345000124) (lf 1153024870511509552) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 990895282450497676) (lf 9060679764) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 4765294659) (lf 8412679170193105797178) (lf 4765294659) (lf 4765294659)) (node (lf 123710025212121) (lf 882808887701962812) (lf 123710025212121) (lf 123710025212121)) (node (lf 3195163) (lf 140752253911108) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1351813) (lf 3375457) (lf 1351813) (lf 1351813)) (node (lf 33538124898341) (lf 13690896460) (lf 33538124898341) (lf 33538124898341)) (node (lf 12249124497688531386380) (lf 1008926169741606996) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 109412288176133264657432618) (lf 1153006176531857422) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 13892706443) (lf 13825064965) (lf 13892706443) (lf 13892706443)) (node (lf 12685041829) (lf 9371783753541599313964) (lf 12685041829) (lf 12685041829)) (node (lf 6107603027) (lf 1022413881831981068) (lf 6107603027) (lf 6107603027)) (node (lf 1859763) (lf 6789194540624220913696) (lf 1859763) (lf 1859763))) (node (node (lf 3825475609) (lf 1135007170716205110) (lf 3825475609) (lf 3825475609)) (node (lf 105016045559963) (lf 1008906378532257846) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610245066907) (lf 1022413883442593828) (lf 122610245066907) (lf 122610245066907)) (node (lf 1153061709118619838) (lf 7305766438277950718008) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 11476983971) (lf 1026940570734198874) (lf 11476983971) (lf 11476983971)) (node (lf 125907840311491) (lf 1144016568390189114) (lf 125907840311491) (lf 125907840311491)) (node (lf 141302345441489) (lf 1022424880303865918) (lf 141302345441489) (lf 141302345441489)) (node (lf 3260711) (lf 1153043564356943952) (lf 3260711) (lf 3260711)))) (node (node (node (lf 335897) (lf 3359083) (lf 335897) (lf 335897)) (node (lf 6936768500368374268044) (lf 138552290541646) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854109071898083468) (lf 9298140915524447191126) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941733) (lf 990900779202691086) (lf 1941733) (lf 1941733))) (node (node (lf 14026940559) (lf 15435874309) (lf 14026940559) (lf 14026940559)) (node (lf 1098981675118133396) (lf 1144008871808499756) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1761367) (lf 1022424877082640398) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 990906277968871456) (lf 7986667575) (lf 7986667575))) (node (node (lf 1270064576834265106) (lf 927853682484691020) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 16980091067) (lf 9298167919530025418806) (lf 16980091067) (lf 16980091067)) (node (lf 1826911) (lf 1022421580158320678) (lf 1826911) (lf 1826911)) (node (lf 3383707) (lf 972891881338437692) (lf 3383707) (lf 3383707))) (node (node (lf 56628540137507) (lf 1144039658738401380) (lf 56628540137507) (lf 56628540137507)) (node (lf 118211393167559) (lf 8265123241897275113548) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892579) (lf 1022431477910601798) (lf 1892579) (lf 1892579)) (lf 3473723))) (node (node (node (lf 1646745) (lf 3473785) (lf 1646745) (lf 1646745)) (node (lf 96768433111182) (lf 139652339056726) (lf 96768433111182) (lf 96768433111182)) (node (lf 113813078204559) (lf 8486529214475047567450) (lf 113813078204559) (lf 113813078204559)) (node (lf 17248919761) (lf 1153025968144105492) (lf 17248919761) (lf 17248919761))) (node (node (lf 10403094675) (lf 927836090164428844) (lf 10403094675) (lf 10403094675)) (node (lf 101717107859607) (lf 9298167914032467279916) (lf 101717107859607) (lf 101717107859607)) (node (lf 118211661586583) (lf 846759199962005526) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072827) (lf 8560118003799113007142) (lf 2072827) (lf 2072827))) (node (node (lf 14832328845) (lf 1008919575289135182) (lf 14832328845) (lf 14832328845)) (node (lf 139650796044470) (lf 9298077849736501100602) (lf 139650796044470) (lf 139650796044470)) (node (lf 140202833862863) (lf 124809066709040) (lf 140202833862863) (lf 140202833862863)) (node (lf 3260687) (lf 120960776126526) (lf 3260687) (lf 3260687))) (node (node (lf 3825541159) (lf 117659287601196) (lf 3825541159) (lf 3825541159)) (node (lf 5436416069) (lf 981897974504915022) (lf 5436416069) (lf 5436416069)) (node (lf 108203214782563847118798886) (lf 127558584303720) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3162439)))) (node (node (node (node (lf 1335435) (lf 3359063) (lf 1335435) (lf 1335435)) (node (lf 3959775243) (lf 112162668904506) (lf 3959775243) (lf 3959775243)) (node (lf 13758980291) (lf 1026933972792016974) (lf 13758980291) (lf 13758980291)) (node (lf 1049465172316979368) (lf 1153025967607234572) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9887652990688889487364) (lf 11543814188) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11289668611578869858322) (lf 17046683768) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 123709085573265) (lf 1135033558257041510) (lf 123709085573265) (lf 123709085573265)) (node (lf 2056437) (lf 1153035863883120662) (lf 2056437) (lf 2056437))) (node (node (lf 118209782145171) (lf 100064484294710) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416639129) (lf 8486421108292781178934) (lf 12416639129) (lf 12416639129)) (node (lf 52232909840411) (lf 1022418281220735008) (lf 52232909840411) (lf 52232909840411)) (node (lf 69826975096895) (lf 1153030368069730352) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 6509830161) (lf 981902375571374166) (lf 6509830161) (lf 6509830161)) (node (lf 14161584323) (lf 8412697184591615311930) (lf 14161584323) (lf 14161584323)) (node (lf 123710025179345) (lf 1022431477239513148) (lf 123710025179345) (lf 123710025179345)) (node (lf 3211553) (lf 120960776192070) (lf 3211553) (lf 3211553)))) (node (node (node (lf 188423) (lf 3490145) (lf 188423) (lf 188423)) (node (lf 33538393350157) (lf 125358016593996) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912724082829) (lf 1144034160575987796) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859787) (lf 1153012773601722382) (lf 1859787) (lf 1859787))) (node (node (lf 2214731791) (lf 1089620) (lf 2214731791) (lf 2214731791)) (node (lf 12685090965) (lf 918828890037256236) (lf 12685090965) (lf 12685090965)) (node (lf 14698602707) (lf 1022421578413490188) (lf 14698602707) (lf 14698602707)) (node (lf 2072821) (lf 972878685319659552) (lf 2072821) (lf 2072821))) (node (node (lf 14563877015) (lf 927843786880041018) (lf 14563877015) (lf 14563877015)) (node (lf 9224227824150620029098) (lf 8412679167994082541622) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956933029609626) (lf 1022424878559035428) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304359002337) (lf 1153030368606601272) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 55528357437477) (lf 119855828107354) (lf 55528357437477) (lf 55528357437477)) (node (lf 1026930679425286276) (lf 927853681478058060) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9445746397716005191888) (lf 124809066823742) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3440941) (lf 140752388292702) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1187975) (lf 3285391) (lf 1187975) (lf 1187975)) (node (lf 8707709974640019669132) (lf 15033172052) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523106831) (lf 9298167937122211463254) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980484325) (lf 1153035863346249742) (lf 16980484325) (lf 16980484325))) (node (node (lf 11879587985) (lf 1106040) (lf 11879587985) (lf 11879587985)) (node (lf 34638441930791) (lf 963864886311043116) (lf 34638441930791) (lf 34638441930791)) (node (lf 12618104419007622332438) (lf 1022405086275698708) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16577781975) (lf 140751985180704) (lf 16577781975) (lf 16577781975))) (node (node (lf 12550627467) (lf 1026932871938015239) (lf 12550627467) (lf 12550627467)) (node (lf 16980091053) (lf 9371972910223507357750) (lf 16980091053) (lf 16980091053)) (node (lf 53332690001999) (lf 124809335062566) (lf 53332690001999) (lf 53332690001999)) (node (lf 3260681) (lf 120960776110140) (lf 3260681) (lf 3260681))) (node (node (lf 10847144912192706764806) (lf 1144040758115811430) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 127007486173379) (lf 9371927886321861476428) (lf 127007486173379) (lf 127007486173379)) (node (lf 57731139018789) (lf 1022439174492110918) (lf 57731139018789) (lf 57731139018789)) (lf 3350935))) (node (node (node (lf 1812045835) (lf 3219847) (lf 1812045835) (lf 1812045835)) (node (lf 1450033) (lf 14630715482) (lf 1450033) (lf 1450033)) (node (lf 936862535504150670) (lf 1035947769116541018) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 17248886961) (lf 140752253517844) (lf 17248886961) (lf 17248886961))) (node (node (lf 12013756563) (lf 963864887183458348) (lf 12013756563) (lf 12013756563)) (node (lf 105015642742935) (lf 9298194935630231552044) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116066455) (lf 1022425977131155478) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072701) (lf 1153030367398641702) (lf 2072701) (lf 2072701))) (node (node (lf 14832378005) (lf 113258758340686) (lf 14832378005) (lf 14832378005)) (node (lf 4228325425) (lf 8265069188806141919290) (lf 4228325425) (lf 4228325425)) (node (lf 140202699579599) (lf 140754334122032) (lf 140202699579599) (lf 140202699579599)) (node (lf 3195157) (lf 999920076306759742) (lf 3195157) (lf 3195157))) (node (node (lf 7046766629) (lf 126455380754476) (lf 7046766629) (lf 7046766629)) (node (lf 14027399367) (lf 8043744299713359953998) (lf 14027399367) (lf 14027399367)) (node (lf 1108013067185963206) (lf 124809469722718) (lf 1108013067185963206) (lf 1108013067185963206)) (lf 3293511))))) (node (node (node (node (node (lf 548875) (lf 3457359) (lf 548875) (lf 548875)) (node (lf 11879653543) (lf 112162400469046) (lf 11879653543) (lf 11879653543)) (node (lf 15638012101) (lf 9371909873022863589454) (lf 15638012101) (lf 15638012101)) (node (lf 1908841) (lf 17181925596) (lf 1908841) (lf 1908841))) (node (node (lf 9597722763) (lf 3473789) (lf 9597722763) (lf 9597722763)) (node (lf 1450157) (lf 15033368672) (lf 1450157) (lf 1450157)) (node (lf 53331750412365) (lf 8486529217773582450784) (lf 53331750412365) (lf 53331750412365)) (node (lf 129757943038128) (lf 7674674279463350894614) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 10182981044251920580612) (lf 1035922481355735084) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9076653869361651925142) (lf 837769591886659638) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061472918) (lf 1022407285701640218) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1711436586065690684) (lf 140752253665318) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 14832279693) (lf 117656804573268) (lf 14832279693) (lf 14832279693)) (node (lf 4094042145) (lf 981886979388637242) (lf 4094042145) (lf 4094042145)) (node (lf 1144037465621446862) (lf 124809066774584) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3162391) (lf 8191246189211708604484) (lf 3162391) (lf 3162391)))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611234443) (lf 123157785346106) (lf 11611234443) (lf 11611234443)) (node (lf 13893197963) (lf 9371981930616901648462) (lf 13893197963) (lf 13893197963)) (node (lf 909411) (lf 999917873928060940) (lf 909411) (lf 909411))) (node (node (lf 11611021453) (lf 12214919222) (lf 11611021453) (lf 11611021453)) (node (lf 12550856883) (lf 8264961094718503436332) (lf 12550856883) (lf 12550856883)) (node (lf 123709085556881) (lf 1022395190134030348) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023651) (lf 1153018271965249562) (lf 2023651) (lf 2023651))) (node (node (lf 963870385950048390) (lf 1008906381149601846) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 34638576115739) (lf 8043708257722201391158) (lf 34638576115739) (lf 34638576115739)) (node (lf 104576584825607806998102042) (lf 1022425977802244128) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14093884496544365527102) (lf 140751985311792) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1335331) (lf 1035945571099918422) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 8486511182484352008250) (lf 1613893) (lf 1613893)) (node (lf 141302345490593) (lf 999902478013808700) (lf 141302345490593) (lf 141302345490593)) (node (lf 3195173) (lf 1153043563685855302) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1368199) (lf 3457381) (lf 1368199) (lf 1368199)) (node (lf 97318390292621) (lf 13825114190) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323533) (lf 1144039658134208596) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941613) (lf 1153024868229808142) (lf 1941613) (lf 1941613))) (node (node (lf 5435957261) (lf 14630821978) (lf 5435957261) (lf 5435957261)) (node (lf 12684927125) (lf 8265069181109560524844) (lf 12684927125) (lf 12684927125)) (node (lf 981902380672499858) (lf 124809334849548) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147479) (lf 8191201133424225517600) (lf 8121147479) (lf 8121147479))) (node (node (lf 14563942553) (lf 1008908580172857402) (lf 14563942553) (lf 14563942553)) (node (lf 4094124077) (lf 8412697182392592056374) (lf 4094124077) (lf 4094124077)) (node (lf 15101305051) (lf 1022439172210409508) (lf 15101305051) (lf 15101305051)) (node (lf 3195139) (lf 8560145037491505184828) (lf 3195139) (lf 3195139))) (node (node (lf 11611185315) (lf 1035953267547095140) (lf 11611185315) (lf 11611185315)) (node (lf 56630687883331) (lf 112158239785036) (lf 56630687883331) (lf 56630687883331)) (node (lf 9445746396616225063072) (lf 1022425980218163268) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3359031))) (node (node (node (lf 1253509) (lf 3506547) (lf 1253509) (lf 1253509)) (node (lf 12819243175) (lf 17046683732) (lf 12819243175) (lf 12819243175)) (node (lf 114912858300615) (lf 9371981935014948159574) (lf 114912858300615) (lf 114912858300615)) (node (lf 15906480301) (lf 140752253468686) (lf 15906480301) (lf 15906480301))) (node (node (lf 1543675923) (lf 17046741118) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407855654) (lf 8486484153190006341676) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804653084887) (lf 1022424877485293588) (lf 135804653084887) (lf 135804653084887)) (node (lf 206716307161144) (lf 1153030367264423972) (lf 206716307161144) (lf 206716307161144))) (node (node (lf 10805797005) (lf 1135019265209892940) (lf 10805797005) (lf 10805797005)) (node (lf 8523341883) (lf 1144014369366933558) (lf 8523341883) (lf 8523341883)) (node (lf 69825364451407) (lf 140754334040102) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244301) (lf 1153043563014766652) (lf 3244301) (lf 3244301))) (node (node (lf 15503515811) (lf 1144052852743716988) (lf 15503515811) (lf 15503515811)) (node (lf 8486466154191170060422) (lf 1026932873280389196) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074085041039229124) (lf 124809335406672) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3391811)))) (node (node (node (node (lf 1204357) (lf 3260753) (lf 1204357) (lf 1204357)) (node (lf 12416524453) (lf 119858981978166) (lf 12416524453) (lf 12416524453)) (node (lf 1663051) (lf 981897976518230094) (lf 1663051) (lf 1663051)) (node (lf 66527500738633) (lf 140753059471464) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10403045515) (lf 3383707) (lf 10403045515) (lf 10403045515)) (node (lf 11879686289) (lf 15301804132) (lf 11879686289) (lf 11879686289)) (node (lf 12396644407632502259728) (lf 9298194964217533874272) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 974931) (lf 990896381692985366) (lf 974931) (lf 974931))) (node (node (lf 10256632912558071889926) (lf 1144008872412823596) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1515577) (lf 837769594302578742) (lf 1515577) (lf 1515577)) (node (lf 123159866687688) (lf 1022420479841370138) (lf 123159866687688) (lf 123159866687688)) (node (lf 139104127525053) (lf 8560118009296671146032) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 990879889287708812) (lf 125353386082388) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 1441185969645944864) (lf 1144016568389894202) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 193520556818512) (lf 140752723574840) (lf 193520556818512) (lf 193520556818512)) (node (lf 3293463) (lf 1153035866970128452) (lf 3293463) (lf 3293463)))) (node (node (node (lf 565253) (lf 3490139) (lf 565253) (lf 565253)) (node (lf 12550758563) (lf 138550948364346) (lf 12550758563) (lf 12550758563)) (node (lf 1679437) (lf 1008923970718318676) (lf 1679437) (lf 1679437)) (node (lf 811083) (lf 1153002877996924942) (lf 811083) (lf 811083))) (node (node (lf 9961593089371192508422) (lf 12483354682) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12550824083) (lf 8264979109117012951084) (lf 12550824083) (lf 12550824083)) (node (lf 8265082710607389065360) (lf 1022405085738827788) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2056403) (lf 1044953871141371930) (lf 2056403) (lf 2056403))) (node (node (lf 3825410071) (lf 1035927978913873974) (lf 3825410071) (lf 3825410071)) (node (lf 94905178124558541550600218) (lf 9298086854736732602422) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 121510733439179) (lf 1044959918857977888) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304358756543) (lf 1153049059767681072) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 3422904355) (lf 1144031962157006934) (lf 3422904355) (lf 3422904355)) (node (lf 55531042086981) (lf 1026922977675739194) (lf 55531042086981) (lf 55531042086981)) (node (lf 141302345474257) (lf 140750105632828) (lf 141302345474257) (lf 141302345474257)) (node (lf 3162407) (lf 140751985573968) (lf 3162407) (lf 3162407)))) (node (node (node (lf 204817) (lf 3424615) (lf 204817) (lf 204817)) (node (lf 103915728511117) (lf 125358150811726) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707800064226900869260) (lf 1144052852273938516) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389501005) (lf 8191237152325639897102) (lf 8389501005) (lf 8389501005))) (node (node (lf 9731956877) (lf 15033491552) (lf 9731956877) (lf 9731956877)) (node (lf 1098981675520901284) (lf 981879282807242796) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 1531270608053633044) (lf 1022405085873045518) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8523800631) (lf 1153025968949411872) (lf 8523800631) (lf 8523800631))) (node (node (lf 50031738707979) (lf 1135009369739460666) (lf 50031738707979) (lf 50031738707979)) (node (lf 1423205656064114732) (lf 8412724203990356328502) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 16980386013) (lf 1022418281623388198) (lf 16980386013) (lf 16980386013)) (node (lf 3416479) (lf 1153029269363392572) (lf 3416479) (lf 3416479))) (node (node (lf 15369347237) (lf 1144039658134208517) (lf 15369347237) (lf 15369347237)) (node (lf 98531217821732469624815622) (lf 8412679180088710447180) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 811075) (lf 1022439174357893188) (lf 811075) (lf 811075)) (lf 3359035))) (node (node (node (lf 1384593) (lf 3408249) (lf 1384593) (lf 1384593)) (node (lf 12819193999) (lf 126458199326806) (lf 12819193999) (lf 12819193999)) (node (lf 114912858267791) (lf 8412724223781565628506) (lf 114912858267791) (lf 114912858267791)) (node (lf 17248919785) (lf 8191201126827155750932) (lf 17248919785) (lf 17248919785))) (node (node (lf 1812127763) (lf 837764097616855084) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091751) (lf 8412724198492798189612) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804250415255) (lf 1022401787874983958) (lf 135804250415255) (lf 135804250415255)) (node (lf 1040507) (lf 8560081975002093977638) (lf 1040507) (lf 1040507))) (node (node (lf 12684845205) (lf 963883579015348302) (lf 12684845205) (lf 12684845205)) (node (lf 140200551866551) (lf 8043699252721969889338) (lf 140200551866551) (lf 140200551866551)) (node (lf 140202833862875) (lf 1022421580829409328) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162383) (lf 1153030369009254462) (lf 3162383) (lf 3162383))) (node (node (lf 1384489) (lf 112161729380396) (lf 1384489) (lf 1384489)) (node (lf 4899528773) (lf 1135019264605880396) (lf 4899528773) (lf 4899528773)) (node (lf 1892455) (lf 15235514584) (lf 1892455) (lf 1892455)) (lf 3260741)))) (node (node (node (node (lf 1335431) (lf 3424597) (lf 1335431) (lf 1335431)) (node (lf 15637881001) (lf 12214796342) (lf 15637881001) (lf 15637881001)) (node (lf 6107521091) (lf 9298167932724164952142) (lf 6107521091) (lf 6107521091)) (node (lf 15638257833) (lf 990895281510252556) (lf 15638257833) (lf 15638257833))) (node (node (lf 13624369291) (lf 3506559) (lf 13624369291) (lf 13624369291)) (node (lf 3691405331) (lf 138553901154406) (lf 3691405331) (lf 3691405331)) (node (lf 123709085573321) (lf 9371981942711529554020) (lf 123709085573321) (lf 123709085573321)) (node (lf 679987) (lf 8191246163922941165590) (lf 679987) (lf 679987))) (node (node (lf 10256777044238822162438) (lf 918834388602028086) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8120639513) (lf 8043699250522946633782) (lf 8120639513) (lf 8120639513)) (node (lf 1008925627905540248) (lf 1022407286104293408) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 9445872513899808129212) (lf 972881984928333872) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 990895282853150860) (lf 138547525812308) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 97322144410151951708749891) (lf 963872582892437562) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 123710025212113) (lf 1022424880169648188) (lf 123710025212113) (lf 123710025212113)) (node (lf 3244315) (lf 1153043563551637572) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1613957) (lf 3408225) (lf 1613957) (lf 1613957)) (node (lf 24741897609229) (lf 117661435084876) (lf 24741897609229) (lf 24741897609229)) (node (lf 12249124496039062568972) (lf 1035947767908483156) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1941731) (lf 8191075022739054264334) (lf 1941731) (lf 1941731))) (node (node (lf 927820697673220230) (lf 13825515598) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12685041813) (lf 8043699245025388494892) (lf 12685041813) (lf 12685041813)) (node (lf 5704933395) (lf 1022418279878557708) (lf 5704933395) (lf 5704933395)) (node (lf 1728691) (lf 972874287273082912) (lf 1728691) (lf 1728691))) (node (node (lf 10268893333) (lf 1144014369836744758) (lf 10268893333) (lf 10268893333)) (node (lf 103916399648923) (lf 100063611879478) (lf 103916399648923) (lf 103916399648923)) (node (lf 122610245001371) (lf 846766896543399972) (lf 122610245001371) (lf 122610245001371)) (node (lf 1153061709118423230) (lf 7674701319752812838968) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 12013854883) (lf 1035947769988956250) (lf 12013854883) (lf 12013854883)) (node (lf 125907840344261) (lf 9372080998813587701818) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709622460577) (lf 1022425979815510078) (lf 123709622460577) (lf 123709622460577)) (node (lf 3309863) (lf 1153049061915164752) (lf 3309863) (lf 3309863)))) (node (node (node (lf 598041) (lf 3391851) (lf 598041) (lf 598041)) (node (lf 8707709976289488486564) (lf 139651802185806) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1695823) (lf 9371927891819419615318) (lf 1695823) (lf 1695823)) (node (lf 2072813) (lf 1153030365788028942) (lf 2072813) (lf 2072813))) (node (node (lf 10805715085) (lf 15436128358) (lf 10805715085) (lf 10805715085)) (node (lf 1098981675520786580) (lf 8043744281021662281772) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 52232641372183) (lf 1022431474152505358) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114783975) (lf 8191291205416773091360) (lf 17114783975) (lf 17114783975))) (node (node (lf 1270064576834265098) (lf 112159246417996) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 12685107373) (lf 9371954895824997842998) (lf 12685107373) (lf 12685107373)) (node (lf 53332690034775) (lf 1022424878693253158) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178761) (lf 990906279847919676) (lf 3178761) (lf 3178761))) (node (node (lf 10846928731713944436742) (lf 126452897874022) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 127007486189767) (lf 8412697194487219961932) (lf 127007486189767) (lf 127007486189767)) (node (lf 1859779) (lf 118760544165958) (lf 1859779) (lf 1859779)) (lf 3506491))) (node (node (node (lf 1646761) (lf 3506553) (lf 1646761) (lf 1646761)) (node (lf 104465417191566) (lf 123159932829786) (lf 104465417191566) (lf 104465417191566)) (node (lf 122609439694991) (lf 1026940569861783642) (lf 122609439694991) (lf 122609439694991)) (node (lf 17248919729) (lf 972886381095862292) (lf 17248919729) (lf 17248919729))) (node (node (lf 10403111059) (lf 927836090298646572) (lf 10403111059) (lf 10403111059)) (node (lf 135802102669479) (lf 9371954890327439704108) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804653068487) (lf 1022420479572934678) (lf 135804653068487) (lf 135804653068487)) (node (lf 2089211) (lf 1153022670817132582) (lf 2089211) (lf 2089211))) (node (node (lf 14832607387) (lf 1026933973664432206) (lf 14832607387) (lf 14832607387)) (node (lf 4228358201) (lf 9371864826031473524794) (lf 4228358201) (lf 4228358201)) (node (lf 122610245099727) (lf 124809335144496) (lf 122610245099727) (lf 122610245099727)) (node (lf 3293455) (lf 999917877283504190) (lf 3293455) (lf 3293455))) (node (node (lf 7046766631) (lf 119858310889516) (lf 7046766631) (lf 7046766631)) (node (lf 7047028805) (lf 1008919572671791182) (lf 7047028805) (lf 7047028805)) (node (lf 108203214782563297027211302) (lf 17181638755) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3211591)))) (node (node (node (node (lf 1597579) (lf 3408215) (lf 1597579) (lf 1597579)) (node (lf 10994520700901422022666) (lf 113262180548666) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 14698520779) (lf 9298185947122674466894) (lf 14698520779) (lf 14698520779)) (node (lf 909421) (lf 972886380558991372) (lf 909421) (lf 909421))) (node (node (lf 9887797105876965343236) (lf 11543830572) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1499315) (lf 139654889193596) (lf 1499315) (lf 1499315)) (node (lf 14027448465) (lf 1144040757646000230) (lf 14027448465) (lf 14027448465)) (node (lf 2007267) (lf 999920073622405142) (lf 2007267) (lf 2007267))) (node (node (lf 819738705199775878) (lf 100064618512438) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 101717040758936) (lf 918834387595395126) (lf 101717040758936) (lf 101717040758936)) (node (lf 12765696389844703002698) (lf 846764697520144416) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 69826438225983) (lf 972891880533131312) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1297089471455625232) (lf 1008923973335646294) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 13624729795) (lf 981886981401952314) (lf 13624729795) (lf 13624729795)) (node (lf 141302345490649) (lf 118759873077308) (lf 141302345490649) (lf 141302345490649)) (node (lf 3244321) (lf 999917877820375110) (lf 3244321) (lf 3244321)))) (node (node (node (lf 319495) (lf 3514795) (lf 319495) (lf 319495)) (node (lf 33538124849165) (lf 126457528238156) (lf 33538124849165) (lf 33538124849165)) (node (lf 112713566560397) (lf 1026943867054456916) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859755) (lf 1153018271159943182) (lf 1859755) (lf 1859755))) (node (node (lf 3288473615) (lf 1106004) (lf 3288473615) (lf 3288473615)) (node (lf 16443220153) (lf 9298077842039919706156) (lf 16443220153) (lf 16443220153)) (node (lf 14430134467) (lf 1022424876948422668) (lf 14430134467) (lf 14430134467)) (node (lf 2007269) (lf 990893083829141536) (lf 2007269) (lf 2007269))) (node (node (lf 10805780629) (lf 102263507550266) (lf 10805780629) (lf 10805780629)) (node (lf 9224227824150620029082) (lf 963870383869182006) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224362949183415074970) (lf 1022425978070679588) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 17249067233) (lf 1153035866164822072) (lf 17249067233) (lf 17249067233))) (node (node (lf 10773096719422698307588) (lf 1144034160575987719) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1026932878448541828) (lf 9298086866831360507980) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8302034753247350751392) (lf 1044959920871243838) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3457325) (lf 140753059381352) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1253511) (lf 3482023) (lf 1253511) (lf 1253511)) (node (lf 8707709976289488437388) (lf 15301640276) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232238784527) (lf 9371954913417183887446) (lf 52232238784527) (lf 52232238784527)) (node (lf 15906676941) (lf 120960775733262) (lf 15906676941) (lf 15906676941))) (node (node (lf 14027071633) (lf 16912449541) (lf 14027071633) (lf 14027071633)) (node (lf 34638441930775) (lf 9298122878036193493036) (lf 34638441930775) (lf 34638441930775)) (node (lf 122610110882003) (lf 1022408384810631188) (lf 122610110882003) (lf 122610110882003)) (node (lf 16577781943) (lf 999920074293493792) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698111115) (lf 1035940073407561804) (lf 14698111115) (lf 14698111115)) (node (lf 2072765) (lf 1035927977907241014) (lf 2072765) (lf 2072765)) (node (lf 69825498701911) (lf 138003474595878) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293449) (lf 999917877149286460) (lf 3293449) (lf 3293449))) (node (node (lf 11342766243) (lf 1144040758250029158) (lf 11342766243) (lf 11342766243)) (node (lf 127008023044291) (lf 8412724216084984234060) (lf 127008023044291) (lf 127008023044291)) (node (lf 13134568226422340206660) (lf 1044959921408114758) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3375425))) (node (node (node (lf 2885787659) (lf 3375485) (lf 2885787659) (lf 2885787659)) (node (lf 3288702993) (lf 138553095848026) (lf 3288702993) (lf 3288702993)) (node (lf 999913480378728590) (lf 9298194960918998990938) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 15638077617) (lf 1153043560330412052) (lf 15638077617) (lf 15638077617))) (node (node (lf 14161240211) (lf 963864887317676076) (lf 14161240211) (lf 14161240211)) (node (lf 135802505322663) (lf 9371981911925203976236) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002144061571270) (lf 124809066496022) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 208915598884972) (lf 1153035864956862502) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 12684894349) (lf 1135020364721520718) (lf 12684894349) (lf 12684894349)) (node (lf 4228325409) (lf 8412643141396086767674) (lf 4228325409) (lf 4228325409)) (node (lf 9371954918371161194702) (lf 846777891659677752) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3227925) (lf 140752253861950) (lf 3227925) (lf 3227925))) (node (node (lf 3825606697) (lf 11543707692) (lf 3825606697) (lf 3825606697)) (node (lf 14564270279) (lf 8265105228598277226574) (lf 14564270279) (lf 14564270279)) (node (lf 1108013067185963174) (lf 138003609256030) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3342663))))))
set_option maxRecDepth 524288 in
private def p37010 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bb444651118c921c0637687008f7f217c3df510f806200dc2528454a21b10547ea510b8f260542381c6ed0e05442624d8688a0670dbc39a488d8e0240cc446480790be201a3e7c5650e411d563aa87cea20f1bb4834870089c3138435c510584360d1c8565103806200d4143822104b1219643984b110c93ffe7ff8698a20309ac6df50ff83e2358a875d0eb00b543f6132826b068543ee02d90eb014143e624d8682a1ef08ac1b6827aa1eb3fec3ef4827904e223c41a858e908f217c42340b1807602c2879c6690be51d6e435875b00b51e8e408819f0fba1e8a878c48f21a3434402d50d580b643540df50ef8c92172c16982d103760d142f0870121db211443988848f0f21ec3c348639106218c34c475d8eba016a86fc19f21be1e2a3bec87d0ef943ae7088758a1d3039c0884c199832155c2ac855b180d30668748c190ac6317a874c5650ace2ffa604cc090ad23142816c13d023d1d968168764a1cf12b403c50e58086011c13a47cb90e61f2a871c87310cb219434c50e18f361dbe43d876ea1bf21ac3cf50c7a1be431c62a50df8aca15a460848238da2136441185f29c2321f43b24de3828e037403c4d679c22359c2f88de2a1bb037c03c50db807a1e2408850d98ab6314a86bc3a7099543563d387588ebb1d74083885d0f01434e02d849121a31d6c435880ca19f010c13d47a990d61ea2866c9d113aa01e2865c0d500f143260a48078a18f159c60250c584360d2c19750c3850e09da838d0711fa9430625e83a107c542fe186830501ee04ec09050bd855e0ab482850618dee41823ecc7d90fca20c285dc6f70dae1cd285cc6f306d641ca7facff5104d42de06e81a4a113422439a482190e6208285ac0e100f142ce3f287d890a3217c42850378de60dac81b488d911a1f3c391c6ef0e461a4419550b1906e1642857cffb10fd42b63798365206d42ae25c85570a3d42a64418836a14f1b2c3348720a14b07ac13a50a381a602da850c63d0d6614fa84fc3c90be5412641e9048a13b13e4186509b892a11f284cc41b0895425e2038078a12b13e418450938c0e1a0a7e7c6fb1f9e0d047e882ad055e41523c9c87b0f2540c6818805a9f9f1bec321822f04623f3a848c4b909b5423e37d83710e6d42362fd861ca117196434150898d560cf242cc8590c69421e2128644a10b1b6439950838dda1b3439250538df61adc15682af20a61502840c6fb0a8e058429e853b0c861adc1a1474f8e9e2202820c6f10c9e41023aac75510fe1c0283fc22b0c8941f633380a904b541ee4478826a0931bc429185210c564122393c6ef0e4d41e61f08fcaa0ef19b439350759102220c3f048059fea2012839c6cf0e4920f6376888d11221d543a7887f105241ca3a8c751107941ce29190718c461bfa289c55108a1143e28780750a2541be327906a8a0f1b8418645018a0e1aa4280506d884e108c013506b8dde1bfc834d03d20cf1bbc36586690e4517de2e685f6a0cb17541f086dd0c09410e20d90428e13193c38450638e761cd2830c3710e69417e1b9873490ab1d5442a8634a0bb196c1438256905f1d44417505b8c9e41662b386ef0dfe21fc3aa8827111a1f8a82bc8831051415621590538852009a828c421083a009a827c7211fe73fcc414504d812e0e8c07f8026a097213c44950498d1e1c82823c5d70bb2009a822c6cd0ad21c82400c85f1001410e3339016a08322343aa887f0dfd40fe3778722a07b40cc446484f90e6213a42bc8570c69208e428885f104540ee31a882d10be216281cc0a904b940de149832a8e431bbc3905035904e40ce447887ea06321743ae42d787320f92166c2cd0d460b5a817c77d205b21f43ce4157897a14ea0aac15700060552815c2a1067940a608f86e10241409e14f83069f971b7c7e544e78d561adc27f44df89be139c35c50258066050403c50238baa1912810c1b103a21afc168501f8362074280ec049073e106c1f1501ba02e191437c8162a033081c102825688e711cc1cf83e287d70fac80c83e907ce11b41cc844aa0330fec1fe844a87d711cc1f550178df60894322501582921034809c047041201e2808c5370c89403e110866709ef107c32244f189ee13c435c500d8092100403c500b82ca05a416a47a790fa1e9a803c205200d40260a281a4a00f011c0d881ec8feb21ec3fa50058b8216f40d081a30943128403c50038dea197435d8712a003102c03c4707a0021c1c43f87550f9e218419586310d31400631086250d320cac7ffc86510e61f4a7f3c6f90ada3f9a7fec4b309b13fee44787ce9ff31bbc14986cf06663f943914ff79fd6163a7fac88f10693fce3a788909f9b3f342a04ff185420b522f3c5d30bcd3fbe37086b89fdb06ec13e82408fc71bbc33684150e421a3c28f47538ea61f8a7f5cfd310693fa637c84bd0aee3f9e21285389fc31be425e8577084a15023e8c6ef1fc21d5443f8fdd0fa21d3c44887270c3e1c027f2c8911fc7220c3e84fe18dde1f3c446832d0d221c927efc4870b1d3f7619786250e013f6e377882710521d543a7887f11221bfc30f87209fb3181c3724fd78c6a224442bc88310ad3f5637884b50a3d3f4e447888c8e0b19441a687049fa314fc35b83409f9f14fc7e6c4c3098a009a7e5c5d503d618121f5c39f07d53f2636d87389f8f157420883c908c5) (ReplayFast.packedGroup 6 0x18ac39051b7908e177a40cc3af0c9612cc26588191026211c40785df09b246d630383c30bf946ce4178520a36340f438051af902e22228d6c39907c546ae8a68487225344a444451a98e02469e857832ca32b1b1c8bb8fd5078620ac8ca85fca34b12e48c651a38dae0ffc20685fca343192482c519fa0ae147a8cec3c308f5466e3ee805aa333197435d8710a32f1b8c40ec81d10d946563ff91938c0e1b8a8c8c8631121463e18782cea2b319748ac518d875e42fa8c5c74f10dd46260a48516a30f052428c51858c121b928c1c225068142c68b190b0a3030d4c1a0517fa2c621bc373517d8eb245ee3db81d6a2f309dc13c822903d945de25c8fd509b22084415517584560cf28b9c60920c7192c83150bfa17e40ca8b8c1cf059d45be4489057206545b681a8700a2d719443805169840607d44335167875e3e528b2c5490895458e82b874f1f9945861d7915f8966132a8aec7470ee1456e08987870e95456635d85e6a2af023c05b51558926106c23d5153882621127facff50b2145462ef914f8996205c424514d8c9e1bfa8a5d0350e0521ae243886aa1d3109487451498c9e43f48a3d0350dfd45162728516a2531d442c751278cc6154438850fd897243ee209851ea1e7150c29c50ef8aea1cca874c5470a71431620a851ea17f132c855c7f31055427e07b811ea113104c29150738a0213fc260811ea0e315ac25e8538a0c70ebc2ef505f90421362781cf030be23e8281cc6090dc540ce2098fd4a04300a487d50058dda43ba7fcc54d20093f763768706904717344114fd1a22642fa7e6c6ed20e13f1e37c8fcc911f00d481048838dda3f7243ec6d1213d21ee37b908887d701241f548738df63f423f1c5670fc521c61b58ff890d719ac7e34869887644a2433c5cd224d218637b903290bf1bdc82f485d8df643f242dc03d21d121662e690f290971bcc86248458de242aa382c6ed0e09210e3339038907f1bdc83148338dde41ca197c6f3065d177e2e585de820b00ac08245f38b9a17ca0e0c02d0381070e01681c2837f00b40df43b1805e0ec204ec0290139027e014809e814300a40504113807a044a088c03d0221045e01e8116822b00f408a410f807a043a056c03b015902be01d80ae83b300fc0ec41db807e076a0ebc03f03ad077601f81dc820f00ac08343cd80820f321e7c041079d0f2e02083ca87a301041e847258dde1c922fac5cd0be90e5e4418396902b220c40a48259106210a3afc88f0ebd2076447884a901f223c40e47c7911e1f1a005c85d00151fbe42e87ee8f6b21743da47ab90ba1eaa3b4c85d0ed11dd642e87748ff7217440747f990ba1fea3a4c86b0e911fb643587ec8f6721ac3d9478b90d61e2a3bfc86b0efd1f9643587f88f831f943e0481b907e209240bc83f1035200e41f88029023217c42c47ff90e621c23f9c873102d1fae43988448fbb1f743f947e78fba20423edc7dd0ffd1f1641987da8f8720cc3e147b790661eda3d6c8330f591d1e43e87468f7721f43f5479590fa1e523a2c87b0e891ebe43d87ae8d3321a434c476190ce1a623afc8610d3118d642d8634872f1f9c1cb429d8f8a0a7210fc7bb043d016e3b0805a8eb31d7c02d47578eb2016a3a5c75700b5002e3a5800a8e9b1d3400547498e92002a3a3c7470015450e1d7864b086e026c12e91418376178a414c891110620a429350778dde41da195c6f306550cce3798332865b1bcc19643318de60cc237fc6ed0dfd1ca637787288a471bc429145278de2149a28fc6f10a3d148637885208a4b1bc429245e18b9617822f1c5cb0bc5119e0248466a247010c89151178bae445a816c0452059428e02190a2a22b125488a50a98cb242a2887c659221d430602490c0a187088486150858dee4212814c04520510b5e02482d6a08b19b482241578df2055a815c6fb205511ce0248472a03f081480f41ed808e07b21f3c04907cd0f9602483e487c701241f143e980920fa239ac6f70e691cde37b87368e671bdc39947398dee1ce27e4c6f71f91074601a81d08a7b1be429e453b8df214ea1a1c6fb0685150637c85408a731be429c453f8df214fa38ac6f50e2906e62ec81b8874b175c1d246058baa1812090c0450241048e0228122824f01140934125808a049205bc043016d02ae01880aa823f011408f45e98ba617a2301c5d50c0518062ea86008bff17542ff45fd8baa17f21ddc03707750ee601b83b8877f00dc1df43bd806e0ef21e0c03707810cf637d833c867f1bec19f43418df60d022f5c5d30bd517b62e985ec8e331bd438c47178dea1c5a389c6f50e251c4637a8710a24b010c8924ba18dda2e8288dc6ed2235440e32d9102a1431be485047458e8a002a89fc5a10a2144f60498644a277016c082877d0eb10e861f385d707421ae289cc6b9020244ca89bc63f046208bc35c9135897e130401351338c7e18f404c9046a2633b2479983891e2944be23484af0ade10b2896c3a3085a006c263512b832e064404480aaa25311a42cb84aea24f19a42fa512581aa11ac891446788ce0e7c1f25123812602da890c26304c20c125d0c6f10de62e8288fca550ad229ca88eca890ab629fa88dc6f10dde321288cc0490a01445e1ff84050749445620d847ea2270114023830ca153125434447558dda1d52420cfd3108122068548880911b)) (q (ReplayFast.packedGroup 6 0x13d427e86b8a7171e749c4c77d02094e1e10481eca56712e495953858cbe0ed42f653178d864c5c2c853838cf219129c0c41f0a8614f2829c6b720a54dfe321822f04623f1a293c4b90a4d4df61b48833062648469088892a37312d42b391b8a6f7106c24a91caa6334c644365379883e14e29bbc13d0a314dd632b8355249d4dce43686e6a4330e1437350fda43243f29b8d1b10e414dbe1bf86e6a6db19642528682a6d7173443e5369827204829b3d0350a494d9637f903521894d8e41390c4a6c31b1c9afc6ff26bb462c371535b8af21ce29acc13b02494d5e8c586e6a0a715042159052a6ab0f8436e84fe8f9f1b343e74fcf8a6a3f3a9a9c8930ffe1b8a9a8d0b3113240fa9a7c56b02ad4d36212847aa6971cfc399534986d240fa9a3c56b21e54d1641286e2903b1b8c2f9c81d0be54d0e81f862d06554d06153833ca67f184c341533da52240fa99dc8471059200e21b880310914ce62b78732a66f101c1e05335879241142b48895100e118a999d16d21894cc61e48822a1eb0c4c1b2910521ea0e2a997c6f70db64cb614f86b8a657086c1955099892642628c7c8951126211c3ff85e10dca06ec8c753298d560b3a993c1cf0cc2095a412c82510dd46de8db8874a64b051c991c0df03494c867e9903ea63f0a9408482d0a63b097c12d81c7044e009a98dc10d204d4c667e98720a62f3fac3905141874e450298ac4bd23b948563309214a4631bec91853138042006c08c929aa03b4074322531181f603e435c530d88364be23bcc7db0ef14b9e986874a88ab04f4973444d88aa18e4226530f81961e8c24542ad855a08bc1a0530d8f0e043a985c63b0c861142984c6710c894c1e206861d0bda4c1632a861ca60716ac2d48688a6031afc2f647c38fb61e42140c7590f860a027dfc07725293c0e7818fbe8013043c00481d6a5ff162c28752fd8a9247b297dc40107d14be63339240a5ef051c28b52f59e5a163479052f387e61d6a978c6df03d617fa977c6390c86095a976c66506171af438c430386161aac18152bf819e4afa07ec0fd0d714bae2d48510a5d30414001809ca5cf13b409052e585f20bb435c52e38bca0ef2970c44107714b7e0748106a5bb039c083877b0f0e216a96dc1db0f5e1e923c1c7ad0f054b6617081a903b54b4e03d92d2a5af38443b8527d820a49f408852d3815e4b4c3b852d581de054c088878b0f2d4b4e708809ea5a3021c06780b68e473f4c7fd8722a59f1ad43538308a59b1bcc34688110faa2254391468d8d1a1a54965d03f1fca0caa964c2d1258f0b54962c20f03a14b0e06e9008a12f00dc84b52c18bca0f0295fc08701554af620d92bb8a9a470a95cc4cb102a21ba95bc56523ad30ee25c84b318754ad6557834d17554ace363855709b12b7e1a48ade9eab3d7c7aa858d1d854ac630f903ea55f1d7c43652ad85263f72955d0ed0bbd4aa6348832aa54f03bc08752a5810202ba951c14105a94a861788124a53f324c3048c8aa53b0bc409d831ea53744d428152998d96419c8258858a52f09bc322529580ea0c7a949c6cb20ce4614948c7ff11254a3e0d481bea51b09340e8528b877a112a86ccc6321b2316256dc6490ca22b6a56fc34715bd4a2601b8031089d4a1e37d82a71fdd49ce1539272a50b12cc266528382720492940c1e90c0949fe082927d8efa1e22917c371245d4986930920aa4f708ac919527986e208ac83086ab068549de325923aa4eb1da43c0527386da49c61158342a4df104c21b526d8d861c92935c14b068121ee1b8887aa4d30a9c1b6921ca4cf1b34392526583d60c32931c0f7024149862c8880f1069497e347862b0a3d4876115921ca4bb08941ab833ca4b7225c444872724b3187c37f48618db6218292bc349110549563619228a4a71b741f085fca4a312d436191b8a49f1af4389524d8db6217a925c6c521c549263128700a48f088412d5245844209da921c6bf0d7149061108644a47f12d4290523d86e21ce291dc3af0bc548e60e782d4a46f0d4c91ac2a123b148ce1a9902a867f0d4c19f5231854244dc815522f8456418443d86ab02ee0d0a916cff30a4548ae8368644a2e31afc8b852298dfe40f43925227a26e0d02912c5d50dba1ae2911c4930836472a910c6bf0bcd487e317851ea43b0d0c0bb833ca437021c01352198c9e45b290bc137023d48560e785e8a4271b742ff433f85420cfa908c7ff0dcd483e3af887ea41b01dc0398518a41712cc26d52098c86096a903c2930659481609e812490f708ac43d5203828e146403881a4a403189c39051ffa06a148a8fec145063d47ee15082d0a3070d5c8c151f98272047a8fbc1cf0cc217b28fac65f077947ce8a69035206547c631186fea3df05847e751ed883e470a8f5c16123b947a633283610e31479e1a3821b065d47963ff87d2a3c70c3c37351e18d9a1c947f58590a3bf089419e51dd883e152429f51db85421ae2440c703110216428ecc22b068143461fc820321a212328ebc6c31fb5475632486fea3a7154438c51d1844a40aa8e7c1c704ad473625a91b8a1e7107c87951cb87c211ea8e4d1bf0b21471e1ce83b8a38b1b5c39951c38cce02a42284fdb9fb6147c311862b0dfe40f439051b9a2c63f6c28f8891237147063f2880ca37f20dc41a874f1fa61bfc8dec61f0e4146ee7e9851f2373) (q (ReplayFast.packedGroup 6 0x525c09084c50a7147d68fa8450a93b221c42385e2a9370a9c8ba549981a2455aa4bc1392806498c29f5495897a15e429c54938cb2085433f909708953eb67308fad08ba3e7aa48c3c9291f1824411548d82a61e4c3bd548b87ea0e5422d9430a91313e4090548782760bc408f5485877251241cd847aa9073844a2054818caa17a2a3fc443015551f63ad8773015951ee2ff83e681fb03fc07e547980f602ec04f547780ee14628bdd17b0f1d09261248644a8eb0e54a1e547388b650f2a38c1a903ad51be00a800f028651b62048078a8d70ffc03c541b8102506aa31c07d0052032c096803d0e961d5ca3187870f263844087811102a605449ed809f097244143ec90fa8ecb1d9404f54698b4e0692a33c3fd08de0f8aa32c40308860ee2a31c0cb0b1a00f4a30d0310f42067aa2cc0d528b1517e23592d0a8bb13a428752ffa5fe067a89fc3ff028e139489f545b885e0ee2875c07d018e43aca21545988de02daa0ac5ad028e146212fc40d2829095612a863b04bd515e3e183cea82b051ca0a54558bf607b29c5d38b033d514e20383bca8a3101428a544f829251362068514a89701ec0565243853e490aa24c39907f60ee2a23c443095d51162028510a887031c218809ea88301f404f543f8db215f439c543d87e20f2a86fc12d21be0442a1dc21700f150e60a380d1034950de03d80bb015d50d698881208603052418f42fb85f60c0435c543387fe0f8aa18c4d707950bae17982eb0d7150be108900ca85b23a44738078a5e70104979542b801e005403c5429801a004c03c542785860ac435c52e99c224ba2a12c06d284701c428c52df88920ee2162c2170c390ace15982c50d714b0622192c0811b04c496f408b81160234322542189d2505aa0fc409027a13a4288541d88be02ba971c40725c5506e22e80ae8ebb00ac3ae5419872a17c41e65417827a498aa0ac03101ae01e2235c46b0c89504e2be923c8e470d9c10d8722a82315f484252ed86ba4bb287cc65521f1503e2a98177200550361328644a817036c21e808d015550260748104a80f04f42748120a80b04b407790df021d500e27980fb0241500623b9122a7ff03dc81653fd83e206a40e153fb842e083c2f452dd82564b729fcc4af205f19642294107833e40bc083500181c24002970c40325c14fde04080aca7eb4fc41bf8d92a7e70e041bd8d6c9ad335a46b683891b0135a61c283871ad14fc61c2837b1b054fbe0479046a7db011402392ce99c312d49b14cd799ae33829f5cb5706ca2eb2670ca3106ca286a66bc36706d228123e2c0bd19ad1dae7e98724869f199434f83610e261c6431f85d30bae08cc2a883bf19c20d3c3b58d250f8a061c9f547c599c20d843b5834f0cca1a7c38c85510e261f142e985d7077e349431f823302ea4fae12d8caf27ca1a0469453e58862031c05047c58ed60d840c680a319c2199434f87190a9e18fc9ee86b30d6a34ac3e28101208e3416031805f0a311f1628786b50d3e011409e90470a32047403b831f05a11dae332869f06c21c642a7863f0d6a06040be825b01ba4024168434f99c2199434f83610e320d3c9f28175030234121a7c7670efe3384332869f06c21c6437e93e50302061c66e80e9069e34740998104869f33740748d210ed61f143b3877f0d6a1a7c11982d5039a0d3c08283230256348c94e8cf0a7d304ac073810ea7cf272483389d4a7cb199431f8361050e096a670c28719c14f8e3b3819b0eb54f7e1358cd4a7ab102428c53d1a7a237441fa8deaa1ff4f5487f8d4899c3174c332869f06c21c642a885d7077e153c31f93dd0d661ad42ea825b04ae05d4051818727c2338410882d10c3a018c03a9047063e0404178827299cb04c46744ce1a7be33946708129026233a428c8cef88121a1a670ccef070e3382677ccef00ee01cc10785191b0d33be35986b50d3e0b449f18101208e017c9f280e901ce33ba9f2c1050ef61e1c1c3831f19e60b6408753e3870e0dec94e8d6ea7c318fc9ee86b30d6a17542ec869f008e40640f6904705a20bd40804ce5a79217542ec8dad1ada36046878ce51b2e0804064820f026203a41fb81050f0240c401f803d1aa633dc17a81eca7bf1ad434f830f05a14f7601a803104b94f6e06193d980fa02729ebc1430a314a8e951831ea7ab07f40fb8d32a7a700bc0168d3ca7a30fe41fb8dc8a1ab06a486a53cfa522419a9e6c0c30196330a974c77d25d14f2e22483bea79300ac0178ce69a9b35346bc81f31ac5353610081f71a994eae1ff93aaa78f34ac6f2858d1be54f160a483ff0a314f0e3c68110a78316ec2d88710a77f02ec81853bd818601f404e87658eca067a9ddc3f10ead4ee62ee8d24a76f04b40884cfd808200f467e53b582761a9c35985d50bae1414281846d07c94ece206861ca2a3192c1d79150a76311c496853af897214829d6c5d30bae0ef29d5c5d50bae13941f353a98882100c1dd53a7851a085c342539980664e629d2cd8b071235e29d1cd2d1b120e246bb53a181b612ba9cfc7af0e9530662b48a4c98131c6c60c8c08a73b34c46c783891af54e6e1438684a73303d40449046a72f1cec399539582be056c01352158d7e4852846c40121194e4601e93911c654236105908ca7270e641de53918082395c731938f827a13b49c6c3ff0a2913f6212847e89eb) (ReplayFast.packedGroup 6 0x19ac40855ad9942560c43741c98cb6530c2d184ab2a220ee40e485ea911f223c16655ab897a1ae2ad4c66b10a94fee1ad86bf23ee48540e7923922e24fec2038255014e4092ad3c73f153d569686f838cab470aac01355a1a5e22a62acfc4250ada54441149502ab3b1494319832eab3707ac1825599829614f2acbc6df03d60c22acac66328a938967d584311c49564e98082d32b230e9c08184d0ab1f1b1c3714bb3a5e22ecaac6c7bf0485562e110907c9db316d42dd8ed8ab13181ca6d55878da2438aac2c1d3061e0c12ac1c5cd0d8a54d2a82c2a32a0956063188332aaff10141dc439da70a0e721dec35b0cce1534054884327ba064c0ca81cf038e16ec08492bb089a10748288063077955861ad81a102165582a82c2232a0955f631c864304b94dfe20d937e887f0884aa986670442174c8fb81cf087d554e2e9866123ee554cabb529788364a5c9bf54e1a9c203f4322822d02c554dea9b81629f930dcc7e4557b83a617faabad3012aea17a21ced1f7242a490c1ce9574aaf31b1c26d5577a3ee4854abac407077155ce20d8450aae3008c0b1556f945e55b61a38a00a4731afc91c556b8c721a1a27bc65909ed55a621b823b0715559e06c80aaaacb05b412e55638ca62042a43c0f7290d0e6e1cd842caac315340548196a3a30d448e8555f80de01b418f537f892611fa829d37f20a60d02aaec53b0a7a1adc3218340a4e30dc493845e3875e178caadc4b508261492aacc07b013a4b5ca1b4ebf870e3afaaabc7c710d9178e99d85e2aaab521c08f810b05a1554e1cd8644aaa3084c18f554f8396009aa4dc36d293555361cd83b8aa97151c9a755498d8e1b9a2f9c5f30dc9551e09e8120aa8b07ac13952658dbe4992aa1d54306fa0dfc75b5503aa0614e2aa1cf0b07023af2aa0c4b50a4954fe13990a304f554f68168508a19f011c867553b816e09e2a9cc515027a05241815537803e131aa9ac6f1096a218aa99c31f05a554c69bf9053068554be0f28026a33f1f3c25c8565233e2242a96c65b0d114ca634d9328aa57196c34385a32a22473e11191ceaa530a7c0e390c0aa4f07aca79830d060a008ca92c13b0241548e0f586df25e20c14303830f0dc95486115902aaa3f03cc090551d8ae64212a8dc2870cb61a1412b860703765452a8cc6cf1fa63fec81f862d2159430611481e5037111ce9788fcb08024304239853ea353444443f8ffb1fa619248d4832f0d2218b481f55178d861b3c59b55158c92178282ac6b7054a41542a055138a8e54423f0c6c30fc21f7c3a78fd325621c02a80d51104460a8c0e381b906e6099c0ef92ef2a0214e435092a2aa23542c9ca853b0a7a1314a87c42b004d54360f481b8aa17130c214853888a7107c054866708a5536e36494daaa1300d4034803300ce0c7c1665507a5460b3aa82c1c70371540e3598644a2830a848c144a7894a02a4985844d2282210a250c4a709415406a8086b70a71540629e85390d42130c16781c7272953fe2b6847ea9fb196ca7dc22504ad53e61a4870110fe3fec1b386cf215a18b48d854d990fe18b4a6c54f7844253d632d8644a9e73f2c97894f188020f8a95ec493257953be2a391eea68f12f49a347c18f82222a8d8d1b1207d439e25590e6a44f1bec9134fd78dde3f5aa70c64129c14b0620492c0a6fb1b0c9be53e18c6e4f82083c131020d4cce2ac9332a2ef1b1c8bb51e18abe478289bc6fb226d0e8602483a0a6a31b3c9a8538586b64e12391c3470e45437e07790dea9db1b0c9b8546381de518a989c06726254cd63369334a60f085c9834fcf8a523f3a346c6270d1953ae2ab90b0a17f12d485f488f840a223a221c4030885437602290dca9d304cca04541b8182506aa0ec0c1283950661fb9418a487174c92153a78cb64e9a9fac30f27e9539e05d92d2a9a307ec0df51858d8a46121cbc5cf072d21f6335887ca98f04f4a6854af8802531aa2ac35f295d507e2ce941ea827082ca2a52df880a4b7a9c9c6d928254a3e0f8928ea6d719ac9b5533f8caa4cfa940c6df25014a36106928ca54304ec95051698d9645a2433c6cb10cd216e095885a90b31b2c42c539180764e421fdc3fb2725539620293aca9c71b5c39c51f78d7e47da8d6c3fb2359119e1fe846685af0fec16b501f806a407a9a8c36b26a240da7ebc5cd1fae419aa70c0fd012e058aa6fc36f268152ee15294baa9bb414485e81590681536e18986e4887f4be421f8258a48f0a1c92354d99ff60caa9c2c6bf039e210c9c282270446009c152810905a9535e20f85490a790d761ae924ea59751242fe46258c3e189496554d58dbe1812a69c40d0a3142767e581eb2139432610990c8a9a313bc09147c990c61f2417354cf88121452a66d22103a1532e0d481c0800f0f2c00380aea99308b489e54c78bf60f92a62c0d508e2455aa61c65b0d0d53063218482888700dc06d844300f200641dd547f81b651fa800c2152001025604b80950c8952fe2179448a97b110ca2454bb8546009aa5cc4e50b014b861cc92e0a96f106ca5ac6590c8952ce32784130865437609c90dca9631b6439a51db8df6476a87ac34721e952be2a8830aa95b460c80b94ab82ba056482354a98cb2106ca069114a94f104421954a58dce1a3c26554a387fa0f92a50ca7514ae158c540549f96223f2c5d954978272)))) (q (q (ReplayFast.packedGroup 6 0x440c110828721ca411cacf94f70852385c0134e4582be056c0a5854706923914adb8887110a21fcaf288470ffe3fecaa48a4514ea15ac7f490712a16190c50d890d921a0d8ca9f88e711d254ba486c64f0692212c196890d121e0a44b0580269c8b057c0ad854706421be432d910304420a1c872959f208e53dc21493951c2f385ca9483749c2f0884922953f25a206c412c4bb38cb217962a1841f08a10a7644287f3099506b61de873f2b4e151c2f28bb3094a196420f9347221e112c1d385470df21c1cade895317321c14acf84b30d8e221c44291ad170a21443f987ff099e55241898315293e561c33583c90bee03ac0d6829c9767569c39f83bd0bca564cadb888710022ecc242867b09361c1cade8b772c3a2e1432894a69767564cadb88850ffe151c37c870712a2254c5bb8e45173215ac25e90712a2618f41518e1717660c4c58886e121820b2435c4bb38dce1bac36486c50c0e2ecc5884e179c2e3d5a722c7ff0fe6563cb10915e9c2f2ddc2b58fe91ec62e1422d845f1ea23914a2492bf1e9a10c470b470782c248da2f2c3bd0a8e1cfcad3865b22060a1caae86870bca181c383864f0dfe221c42390630442439437c835b087e53bc5d8555d8a8e168ca85849b094a19ec34084850e7e5574383895112a62e14327841103921bfc5d88887075e2004219558dab1a221aadecab5121a243cae755b78e0a1c245605593868a0d3455a890d2bf925a620f92ba8e0f2ddc4b4896b2ba5179632c82872b7a1a1a1dec73f15021cfc54e95a70e0e12d41a487032bf21964252873f0a9a589c88783bd2c5e280c10d85e4a6171734335841510211796328829f0e0622143ff87f3110e1efc423865926162a4cb2186bf0d8a580c30386e5061e564c0dd85e52b6e0912985c8e9053e4c2cac795150bbe29d40dd83a72182112c82881092b4304742608100a617181c30495a0877b1534054930b077957e639f8a810e7e2a74b1d96370e7e2914ad3870706921c0c43f84b520f6221439f86ed2ab657e419396352496590e5498a992c83184c978524b8b9a492ab01c6550d0e3fb67f685e8abf30a7cb2187072b4e0d24381887f1ff6193c44287f3096a1ffc44387bf10021cfc501964104361afc19595f90d22580c18795930376090413e91930d0d590e38395a70e7e1954b20c3490e0622143f99633152558feac795fbabf6132aafcc655090a19ecafc94b2ac77196cb1b829f2b4e1c1c1a4873f0e0612d444287f3110e2004423835b2b2258ec522563d8c122fb2b1dc2210cb6104cb1cd143152556460e793012b2248e2b1bd5a70e7e58bc38356358fe658c2b01c88b0ea622143ff838b2c061b92b19c4b52c630ebc265562586925892b17c4b50692286c54e962586ca4ab2383c7070e7e2a02383c7072c4958b63099214ac4b1cfc5184707ac4a1c1ab15c6e1226d58a6082877f1019589e43f907b110a1fcc2a684b50296149420790d7089558961a995212b4e1cfcb12870310fe41ec2a683531b4a0a8425a865923b21bec0a5833b0a4a103c3225625ac460d34501562386a60894143907c8e0f1cfc522873f0e0e2a02b10c6072c391c1ead3873f0e0e28c432786ff10fe41ecaea955aac3f485433e93faac3b0e9c1d78bb10caa4882a84d4490bcd1c1ead3873f0e0e2ed45bb8b1126af193c18986c926ae1bfa383d5a70e7e1c1c38188850ffe54245f895e11645580e303827d0d0d5426ad3873f0e0e1c0c43f907b06a60a84b0191d88e0f0d4c15095090df6569c39f834d0e0e2f744b58ac10456196c8a094ad2aa6052c2078be92a82586e81a91d48e0f569c1a982a10e7e193c37f888710fe211c400907b23b20d341a995090df6052c0ac815d2ab6270457690470456196ca7b9553081e450c63d46d586921bb41b282930daa1c1ab0cd0552c2f18f435c55ef852657bab0ac353293541561519054ac27040c0c7561186b645c2b07d4bb0d71561e37684b32b0d11cea7984732a151a56318869506555836212853cac1743040dd81cb24762beaaf7c4b32bdd58262a395130a7a007415490c103ca06cc212953eac0f158c8865605806200cc0c756038296556c540518185424602b00c3f90eb53b1676583351d8957fe1d794a6abfb243ca7755fb8c0e57e61d385e689170fe4245526f875e49baafbd5b9032157d68578704abe7104440855f19f92285aaf7c6d51fb957b60dd8240abd7563caf4c60725e1579e02380490c09579644295e38ffe578618995df8d921b9a956c6c9255957761899548abb70f0c2fb555d86ae5572aecc64f082610d2aebc161228157560a59272aba70d5ca7755d18296556c52055cf86a653ba840c56f06e242021b7c36f23a157360f49512ab97151c0b0934eaabb151c0b0955cab9302bc870d0e1033d1d9603e80c30ec94e2e93f810e8f6b03a4098938a89a300ac01784d0853b075c3da829cab8f15547e455878b9a561a3a6c7b70e99571615490c0ab8710942b6853cab8308b41148026a4df1344937810301360632adfc6f30526441436a8ffeab7b02a48e1930b089a096420e92e2ab770b44adcc103099956de04d844cab6b19342ef55b3a20a4794a6d55a586ca481a3efc3130d920a4c1b291050fa61f5c7fd87cb0ffe20bc3ef82e92a925694aad47618996205c3b055a78e82569aad8c5cd2b5f) (ReplayFast.packedGroup 6 0x1964a2a8a88a5f3181c2ff49b3a5f226caa4ac579210931be36d8734936752544d98c6f2b1612d48a5835310f5452e37e96372c5e0d345574c6f90c2289a4d9d495069231bc53b924d06921c0c43f907b110a1ffc25a96250cb23144b2289b32b1d31be26a90850aaa58ec53b914b221926ce24a9092936326c44d9870522222b8c9c28c6eaca71b6c2aa872f14d612cc363931aa7271b645139393247a29342aa910caca31a54431564f8afa4deab26c6130d0d58e644295e50ffe552459d4b45abca2d12628cc512c722ceab25ca77142258e625a9624a92f143c7a15495ac724be45ea531b8ffe208498d52f98a92107ca4a8707292e4be4b238aaf15b22a9cb24c4b30da9591e1ad8da4a5f3152420f86590dee1b6c14f8fc906e6444c2bd93f92c86057c0ad904725f227e2a4bc7070e0a21fc7fd88850ffe0d342a4841f292a143c32c86f7119a233c5138a6b2c86086caf295490296057c0ad8a11061e0cbc82386db053e0dcc7e8902706fe0df4322949704c23adab21c41f0a92477485095c189861314ae08644a7f301ac01b803100ca4fe49444bd597aa58e298dd31b2a912f5614e94dd17aa29da98dc30f2636136a5eac9f90e0a0d3443f8ffb17aa590ab22cb3b2c0e2ca2b21ca27043642b45084bd58e0a21fc83d88851f921b6c1b98555221a2f54b1dca4d0afa29aa5eac7ff10421b1c5ea56398e762a22b04c3c307923f2c647558ba9ba2e6aa95c7050dfe193c55c54dfabc2132c58c83af169d1f7e87a834704fe1f7aa6ec2a106a645d295cd2b92bc10a761ad8da505393d3624a841b089d3696143958a97ab4244aa4810d2c112f4e24a841b2385210e1ad82a1044a52b442181c729b90e7620183c085871bfc8ea864f17bd0a7639d855306b61bdc14e89b1136631c45ea864f0dfe22143ff95e1168a1b6ca6f839d173631bc1a483af1eba564c7a6429d86b6196c39d86f7096a0a1c110843f04b6095c0538bd30db60a7c7e4837329be0a7454483491eba3694287952b09d20b0c8134bd3896a0d6c5e996392c5e56bc7ae5639896a0d6c5e9962f1b4658dc9578b5516321c0c442887f0fe641ec266955b0206052c0c8563797562c2cb1ad5e50e050a765b88ba52c360ebc14e562fac42589e5aa834916155886af0886f102a1d3c26583a723ee586c1a492af0b963222b0dcbab23aa2e925e9c2a123062f4c0a5961d10de57845aa8b19169e586caad561d896a415c3a7955b0a4a47c45f1560b9eea0e047915609861e409a43cc31306ca21e4af04ff58ab23fd44b4487990f21d4c1c6538b81ce04ac9c555fd86aa435aafcd1e52b49574e1d391f690fb0c3c43e51e5a3ca5782adec0e7271556de1ac949aab5f051c0d254df844a537a8bac37122e9436e422814d029e436a957c6f305261b2495795e0ab4f0a7c085831d05a136ee379836505261b24af08dbb255d4906332834f2481564e20283c0a1b712d41b282930d925784437886d102a54d43e384d1099a173c2e882e705d200fc3a3812b21b555e6303955da5e229eaaa7c4b12b7154be1b9943eaa57137c28754ef890e1564a4fc8272065488601b80350bd93d5e2e98f56a31b553caba50d786e25482631cc631fbb0c4c5094f57a3b60a8425f92272aea05740e591349db31b6427f4ed58d920c4c1d792b90dcd3916110955298c71b9c3648a1297a7089437b955292d31564886490d8c0e494a43ec7f30ffe1bac37386070d1e0ef686b85e6839312d48c641ad835a1cfc54e41ad877a1cfcad381ad039211cc25285430cb2107c228809b0896443c9a38349014a21f444388850f7e1ffc32c834914ea563c303868704fa280c10d8651048521f637c87052222243c57d85d3076a13dc1149395004e13148ee4473894a25a20e4c73f148a569c39f81ad069221f4adb887f1ff622143ff88210fe6221c0e4890d2b4e193c3df8313077a151c9a781ad06921cfc239836306fa0dfc50d8a751406239c474821b2c12457c76c82430b4e10c476a4473ab4e193c18b8313077a4d3cae181ad06921cfc3768695143611cc5e984b30d8e563cb18915f099a3f7430383a7053604143bd878718c614f429d86390d42179c5494c638aaa043c26d4bd395c2301c633821b082256ba43ec1c9077a151c486934f2b4e06b41a4873f220608841438e4521ca22143ff887d17a60d6cac786072a5521f6ad3873f035a0d240e48e45110e2004423890d077a1be42a390a129ee103c14382210cb60ef437c873f06b610fcb1c41c9877a151c486934f2b86569c0d683490e7e1bb40e495b7110e2214af287ff2a922b845e98c071686086c328841108e656c463341c9877a151c486934f2b864284ad381ad06921be439f910304420a1ca7b90e50852318c384870122222f4c5e0862117d255240e488750c0e184c428887d17d9318e1de86f90a8e243485094f70852088414390e522064d3cae1873f110a57943ff9549168611cc63386c5230a1b94631860703913d4625995789c8b0c4c187870922222c8c5f48e17853e5842486d5a7035a0d241de873f0296056c0af8e450626385cadb8887110a21fc42387f30ffe3fec5228a1b1ea2190c214842512193d4639f83bd0a8e3d448388a750966563cb18915f0c0e0e9c9108a929ea318e432a907114ea12ccb188a929c2f151c19086f90cb6)) (q (ReplayFast.packedGroup 6 0x195c38c4e4598e645345444c73896a1bc4442887f21c641ec148926b2ab52bc6346855327260a746398af10e8632547b2864f069a1bfc57b887f228241ec0a5955a98e70a74150917518e52d461a9829c90f71cec43d4af1a1ae0a72563c71b2cdd289e8279032853b0a745134a4da0c62e923efc6612b210a7614e835f14990a76526924f0fbe0a7452696430cae29dc9c984b50dea0d9c36186bd2cc22b1c313866916a22bc44018a8295e32a9c5778af10526540cb2b86dd15b12d463468e45255e2a9a563c4b508260d9c361868d207e467c44988910fe61ffc82b8c092ab60c94b3394df0d1a2b1c3559665242a181c30994db16a159969658af0acc3195c34c82910526249c553961f10062d3ab21c29d0fbe590c5264ac7ab222b645638af12cb7184c929564b844e1912b21ca7727260d9c36196432c9619a454296411506200c4fc564b8cae0a7c25a903f112622443f990572ab60c94a9a89f90b96592ab21d3932c861b0c53b84b506ce195c14f9393207e224c3f9963113f2592eac88a82a49f195c92747dfa72629dc3ef964b1421595e2b291a4ac970a74526939314ee104c1b3865304360d1c96696438cd21af4ad39642a597184c96585e6ac871a3454292f12c82534c99b8a831e970ebc7a548038c960ebc32b86f5050e4904110840f25de096c0dd809b100648ea928d5ed059d293614e83670e361a342a987431efe0dd414e868d0aa6590c1a28a4d06b627e2526c367272629dc209821b0ca64b3433686690e3649445428a4d0aca3f2c1f08a6aac871c6c3a18f652c3b0d245444bd5ac3a224214ec29d15152e86149836506261b245d0429d97aa0d7c14e4bd5853a1af45ea55dfa66e0f042018682a7271a3451d4c71905e40ca5eac29d17371cec32b8712853b0a745cd8a8a97434a2443795de9737590c1a28ba117562e6c8a5870310fe41ec9c94ba18d1a154c5ea8e032c862e84b258b5518e21b2414984b521c60d6c3e9910515e90a763468553053a2eb43a18c9506923d9214ed643053959461bc837b06ee3cac7708f412b83084c8fe429dab824ad43468553053a4ad437b8e0529ee0a1c9778f2b039a0e0c1c38f4123fa3b82b21cbd5249958be1c283831dc23cac85b81471f754ad6b1792b4ab831a342a98bd51ec9540e1b4966715de2bc42e58944936721bcaf0468d8d1a0d4c34689b326f70a840b091d8936756544d94c098ace44324d9c68d1366588c4fc49b393660d3454449b398121a341a9966513661d0c1b48f49054236c437d91d9067652dc2c2965d1ecd30266048a10a5f30d34b1a521f86c65482333c66710853146336903e9727438c82b921e967712543434945896a0c4c36186ef2a6a1f2443781d325f2536a34cc6ef0d311a36a818c09136656543a1868d09aa143c59d8b0b06d2251259dc367128b0dd47bd468dab2a540c60489b30d1a2cec4a28b9296771b0c1b3894516763174149834913631894a7c49458a92107c36184bd23ba59c429c468dab2a30243468b9318a23172346c9b1136656543a1950318121a345858947128a2eacb2b965b06d21554ae0834d155e4e145d2864920d64dec5d355c186260da43f0838b04fa42a2346c4b52b2a0d9cae096430d1a4abab21d5952c8e58baae0c3670d8630245aa83492372473459485550e0621fc7e9906726f62d424d8cb9b2b2a30244d88c70aa0726cca818baca7f312cc9fc5503936630245ab9595192a51561a49634a7f35154944c6f31fc65942850c5652399425685095c10a7d371636f85fe9813565484a850f13661d0c6048a8b2cde1bec1158df9296e371288ac16124e53026b0a8c089b8b161c60c8fbc981342546049664983330645354c099812152420f86f913661d0c32c96471b8a535c29c950b2a06057c0ad86b30452562c9fc88cf004d371632c841f0df21b0c4d987430aaa161cb368725092a052c44992890d061ffcb2186072b1e267a604c9b30e86160c60491152cc130266e28f811b86562c6045321a64221fab35c219065d598e362866b2cc542564d986e1212a12f420f85492cd61b0c8ee85392b2a59c2b39c3611b4959c62aa81612cde052c2a4841f2cda114c8e18403275a403e37c900eacdf597c513566d8e4a22447f1874f2cda1c148f38baaacdb2bd455783490fa159ae8ee8161175a597c37c91dd029605845d69595248632546458349222221fc7fd884b2c8e2bdab34cff321894d0e3e993428d331a3434c90e321664d0e4499342accf419cac188908d1b18c4346566593662a2ab31c6090be94256aca9094acc326ccb2e89b324a32a2c53b92511511597e1b38a8aacbb2a2c53b85671499596e5cd8bad2cae159c5be56598ca20d348d8565797362eac9288baca12b4254b0a8a26acab101c9d65645869a27e2b1dc4050a3156a62e684152b5142564d9909508362a2c53b8a892c762932ac5d4a9215142564d987432c8e2a2c53b8a8913f21b0c8dc83670ca2293484a906b2b1558ee36191b8a22b42a41359114ac5f0d241a38af4a12b196414f8585092a42a4944868305120a2c84a831d201a11f413582652c5d425637091212c5e09ac133909508f958be6e18dc50c89562e24a91cb150953ce37b907ea8ab21bcaa4514b97562e4c259914a867f058419f4b459f9215eca7949b186922d144d849b39366) (q (ReplayFast.packedGroup 6 0x1b6425e835b04420a1c881825b21ca095c0539501039a071c0ba8187158e3f8482a9123154e09d40808119200e50ac30a83d90bf92c663468b192c6a2f8a1d9c2c3053a1cb4161829d2bae0eca3e8c3670fa10ece5e6874305861a345a88b7117be143c1d98b55075e3e4432d95de87670d6c14f917123ee1984abb86bf24420c6c18e83b3003201e414793fa97bf2f34b37829d0df21b8425e92430d1a2d445b882c306b61d0c54183af17be088432d82872bbe096c78d8181070e3b425efc6e12c5e3dfc7ca8f4128920f0417884050a092d46161835b179a1d0c5a882c306b62f3414e86f9097a1b84921868d05862f7c3a18c8715052f7e3a18bdf17c644445f2c887108e2f56110951a979b0a74161835b17492dc65b8834917c52e9632d8fc906e6088414390c30af64b4412d4b55974a0d246444b29a66e0f04201868695eb192c5ea4aa78c8610a421593dd004d1cb62a592ec8a6712cc6fb92ae877b195c39d871085871cb41af82c3077a1d0c39683530a6605dc1ba966f1efd223e59494f916f914ce1de82c30e5a0d4c1ba87432cde3ab47bf81830312062c7678e750a663872161c2c3077a1cb444781770a1e2a263a18fba942342bc42549738cda5962447ca89111e0ef439683532cde0b0c2878743053a1a34a95888510fe1fcc7e9897324da306421285410a7a12c40c1818b1d62133476e85331c5125ce1de8a8a911f2a241de85550e5a0d4cb37868d2a5621fc7e9926d15150b0e370829d097a0ef439686f906a60a7c921888f15e218f4212842908561ae4164897302b60b0a4b9c72d053a1be414f86e1097a223c578863d0d720b24165842b085210949218353077a3054161c68d2cde2a241618a1110fe2bdc7e98972942359bc382887f1fa62a2c4b9c6c3207e19b44b989752182009a447c29d097a1be437092430e5a0d4c1de85550aee59bc39683450d1a223c55c8af515ee193c92a488f8d1a223c382961b17c6325460b821b13f3194c4fc488f8d1a221443f87f31fa63fec9368bad17ca322c10d888f2c610ef61de83530e5914ce06187b4877b0ef4396835f0a661a3455c8af526ae2a9a299c72d06be0ef4299914b0e5a0d7c1a28a6b096628441b292ad15112bbe910918c8a670d7c1a2829d0df21a3425e86d90af2317c57883630c7218f421485332c6e086c577869706561f4c85987ff111657845ff4aef8d1a2bbc5e685cb075e4abc2658b550fe622148a64bff8e0a2d525e6cc892c4a2d3a577cbe32c4a2c62299c6bf2aea0ad615a86b8877b3d1436d872d053a1be4346835f0a662ae457a8ad9229a12cc44287f30ffe132cac783af0c0e2bbc1de92428a6714cc7e443bd89621a8432a83bc95e314e40bb85408a671cb41af8f45053a15ec2aa829f0db61be41b9952722262f34578865524861afc91085350a6614a484a4af1991e4534443888510a220843ff8bff061e55245788c5a97ff0c1c182810d03a63d445ff8c5b2cc63162647cc5d182e323c64484b32c1219aca474bcd8d1a2f8c5e6870509661b1c98d88849e8b0a74722c5791f91305608e8100958f12f42bc85408e5b1cb4383829c955f190c29f487b8d7a413a396c87b0e59293601a803305a928ee2a58fe893f319b420892cc8e5b4ad44fc96370e5a4ad44fc868d16e22eac5578ac7229a221c4238653220e2e9c97896410c0e29324fcc72d256a1c6c3a183671e920dd44fc872d256a1c6c3a18b510d1a1b0c1b3871b0e8628ec329829d0df212f43709243182a321e1d78f4f078210147b04c1599125964883866d190e41e460a472d8e5a21ee14e86bd0a96413a396d2b510f61cb4b1b836514212d5e2bd87388e5b21ec9c9872d192a4d5c5ab472da56a58dc7228f470a1e2d44397872d1e8a2bd462e8b550966367cadf4f45a29a58e47a28885061e1a8425886b70fe656ea7a3c29d0db212f42bc8f4515ea2d5410d91e521593d1614e86f90c9e4534af28887110a21fc4458aa7108e20047fd87530436479c195814b05221504207863d0d721afc5a783af17aa55a491d4e45853a525c62fc6d926b52f5618783af0fd61fcc91d81bb059a040c269488f8d2e0caa43dd39310f62a248a68885111e597c5d64b518a1e3d82447c29d249a3f242bc965290f74e4c14e92b510f6453443f8ffb110a1ffc4438847111e55245ea90630dca1a445a88373175a4cac57b4b519e922d447a3874329c6184c2bc8c5897ab1be430392f116a20dcc62f8c91097a1b84921929e96a31be47a48f450e861b6c7e485790a52316c9218af1a30a3162447c29f27260a7495a887b229a21fc7fd88850fe6221c3df864f061e223c1b98bad15ee1d0c10d8f6506561a5cb188c8b0d7e0b440be913104fa4942447c29f1e921d0c36d8fc9060a409c2bc888f150b04dca8f487b992a3f241b98579292d0a7653b8af110f61b0c38d829d0d1a0a841aa86bd209e2f545a8814b02e20b447f88a111476083c1b48e032ab60c7c2aa85652cba20bc09d814914d6225c280906707c22a12701d16f0e492f5614e95b715e12d4691b829c95e32d4453b93930d1a154c43d871b0e86380c361829d15e208947224af1853a0a84346855310f61c6c3a18f6514ee1b0ca4d965115e2476488e814b17aa1c92578c87b0d1a154c38d87432c8a3d9243dcb5115162bc443d829ca09f) (ReplayFast.packedGroup 6 0xd94364829313663f8c94492070962575a57ec4b314e52b2e1b282c306420b642b5837518da370425992ae92ff12d45d04879835a0d142a7871490cb0d248d38702900721bc9578fe32b011f2e1ae8aec843b14fc14986c906ca0c4caf0886d0f8e0ba44378fe327f221e4afc832b025a087496a453fabc221bc82b83130d920a4ca9a935b0c5e436a161d5bf05861c5c29f47c9829657da29fc53f0f920b0caf190b90aaa0dac364903f0c4e419cadf871b05260a74432855f0f960c4caf092af10de21b42588fe30f8e441417482e7021a074c53d86bd0cc64ac44a28ad721b2200c5e549458dba56ea3e9c28704e91f2eaf190b90a7e0a742af88650f920b0c1b586c9207e19b483395bf181a2ff4af086570dba21bc35e95951fc64b2c5dc91051816200c562453f858656fc29f87178cae1d042a787168a7f14fc3e4836b0d92578c81f866d20ce42e414983130fa6310461a8565185e1b741f092530c0a181c0e987cb29b51f4e364855b0abe30dc61686dd07c218140e9961b0f97555c17347c98586578c85c855506d61b2481f86270c5a0a4caf0886f255e3f8c25883330296152c29d453fabc60dac364903f0cda291a161d5910586595c1b586c92bc640fc336862720ce42e414986f306261f2c29f8a7f096a159434c87c9068e2b7c0e9906515f914fe149836b2bc642e483386c9207e189c336965705861f2c29f849b0c3e56fc54b865b0d9208841438257298659340dd860729b621d443788472a6a178463c47cb9822431c61286dd128914feaf190b9223a0b0eac8853f0a8e595caf190b90aaa0dac364903f0cda189c31695bf0e360a4c3a195e110ea21bc95788471fc612c419991050296150431c8425083e2efc565828705863d1c60f453facae0c4caf190b90aaa0dac364903f0cda18b483395bf052614fc31c8425184a56644bf8acb220a0d1cad987d30d32181c3e584b305ce45dc602497f92fe2604b2fc287239e544aaccd645053914feacc853eacaf5644532562f904a58bab29c2872985578eaf18892ab230d24ac85651850e1a1a9cdc65b273559162b08a54ac873f64929518d8cda4632af9c55f0b21316e437886d0e9e3f4c62d51f18c9e57ca432c6c910c91c5635e871490e3494c5ec486585261bcc2ad84b523e114fe1b582930de60ccc438853f0fa6189c432563f8ac241da920c6f5248158e60d08547084a15b424d8c8b08f64e342de5637881a4db2ad1d5a30ace59a2abdc49b2af558be32585e086bb19941ae562784420a1c139562586ea09cab10c64304e955ee2a3957aac3b156c87d561b8abe156c6168c3717ea5826ac49252abbf126c2b695c302d2170aaebc14b0a753f7e2b08fdeab7f0d141b586c90526578c9a155bb87c21422ad1c66d0ace1ca2ac8c6c9136155ee2b685c293630a4c1b589b0aad3088413a55638c721a12aa9c6dd07b213faa95c2c1032d547e2a6951b894a170a3b0c5cb075e1d82911c5712445543e50f9509a4a628aa14ac5d1052a1d7aa81c0a5084211421dac65f20a20ed401354df8dba140a1dac3b50895525e25e8c88a91f1d3c5e683250e054fae32a8aef8d7e2bba9c9c6252361188625a8620a6f3040c16653218dba184c2fe51d3a07a47528b8c65b0d0918868b886210c4e4c8437f46638cc6474a9add057096a14943179534a41f172c90791d4a6a30f6c1d252b18caa184c958532b8a3214128bbc6dd2af514fe1b582930a7214fc2aa814b22ee1c9298dc69b107d4ad610d9350a563542430052ad827a534a94fc6570d764b2a5aac41516a94a1e8a6903d208949ae2bc94e2a4a34b44a628450992b195464a524f8aaa535a91dc221264d47c685c8b931126189c87151e584360d2c5b890af065546d6379821b231b1044ab151779fca0cca8b8c6ed10c6438c448888518b545be336872097271bc43908893172622428a5c6df0bf9451e259963ea2271b7c5d350e5897a4a1a185c35f06154306871882b0a3d42ae26690ab0a3d417e32182769e9704740134f47a0c63d1630386849da31af41af8712992b184c3424a11869628448b54c8fa0be224a645cfe902d63f82644c54926f1321e32a85e698bb22143f984cc98b74ac437f4c59aa16543c29c432f8c5a0cba0afc15f0856150260bc1e52a7d3056304886697ff464c9294be38cb6096a2fbc6690bed2f7e2b28a6a979b415c3a791f12a812eb68a3910c9757140c9e28508974f1b1c25988210ffe13648da958e88a715242294b71869645aa5aac3c922ed2d3e20a9194965306440cb808902c52c6606880b6961705848c1488f8a561912346c0bf27ed0ece15495a28587198411082870d121a1412d861927410a7614e83b30e5a0b0a299c36318bd0ece161829d2bae0ecc585962716321d0c346850f22960d242998c5c8d1b2c641d98b0b2c4e1b243468b7116522eac5d6914d0c9e0da4442887f20d61ffc7e98ba729b640fc303866d24a6223a594d61d16152c661d98b0b16aa452c1a48c5d09660eccb13962105852c2e1d98b190e860b0c1ad8b4f16162eb41b48b28969f2c641d98b4f06ce4faa5a7c3b305860d6c58c874316530dd47a44b1987662d5458c82c30cb60ecc1ad850f053a1be43468221050e554c5948f4b169d2d5614e82c307662d4636c857916a21ce25a7cc892c6a2d3a5a8c65b0af2))))) (q (q (q (ReplayFast.packedGroup 6 0x2f3443794db0c0e4db46398be88fc3555c35f8b1b06c61f8411587072302052c60d8bcd2b7d306e3618c750cd2419cb2c889115ca1d3c8a6964717ad1f861b186bf151a419c4488a290e9e555c1a487032aad0e363f0838c9637223c14e8b1b18361afc93d8a2898371afca478c1b2aae22443a78b71229a1afc8748bd72c8e2b92874d55711221d3c7f186a121d2495c8ee50e9aaae22443a7914d0d7e28f260dc6c30d42419c81f872518ea19b42aa90e91835523e36195570d7e1884add948f2b7f22448338a8cab77555c35f8a8d145241ac8e895b38ca227ea58dd27b163556b6514815b14253f762b690e896371afc1b38a28911f223c58d8fdd2b531afc5494fdd9fba555c36286bf0cd25854accca292b230d9cac1c349207e560681e8702a32f1b148cb88669fbb555c36286bf1e2e2d74af0886f0e9e45343828be92c8e2bea78bd5570d7e284c5b9d5e106d2316a447c88f16371afc5464ab182b628aa447cb1b0d8a162c35f86bd0d461a7c34e869b249a3f241b985551562221443f88890ffe41ec3a886e30dce16442c78607061e0e241bf8485060e2dcca2e8f171eea448433b888f0aa52dce7e485550d461a7c34e869b0cb21a1c890864509ee103c7ea8a789563555c35f86a3229a1c0c1a2834922ea2ac45b94b1b8d8a1afc58d88850ffe3f743734b1b8d7e555c3818349068a4534351917516362ac63829647156155ee33685670e414c4e20a9312aadb58e4abd52578296495aaabc6bd0d7e2a4258dcb7302b62c6aa8fcb5d02b62ec2a86c6bd14c9540611b8436a3931b0c8e454ff8a923fa2a53c5471fd1524e1ff83e6a87710942bd8538a7f3410492d8725105e1a3cb0e535b81ee4d260478162a68b12942265327881650ea989c66d233d4ac6243855d0b1d4abe20c9086a51315948a4527d8d861c82924c6570e2148861148c78a36f156c39391631121469e3679348a347107c56351779fe620ca86ac6870d16195c3a147b383e24352004c78b0f660022895d1850c1246da79dc3811e75436e2758480a1b312d426550c7835a1d0a639cc73229942e620d84950895421e005879902a1406e24a908a9fdb12e42b190c49e9b545487691d4907720ec2c74f478ac643f27a2c655192a184c7f64ba18cb22e826fbd5f5220937c6110828706b64c9a6ebc413102137061618dbb82b6299a6c6d5e110de3f8c3a792492159321637895a898ff1bec83f4b459c8a2d1263cc6f9210d13de37c84f698db126ca7f4c5580be4c4a61dc6552c9917de36585f690e719647a6473d855254322a2c73d0a8914fe2a5835902c20d04351853f10e530b680680790086120260fc6092c5e4612412c825230915162a28c1f0e221a6c99c4c1f8ade18e4608d3390d5214e2605c6dd253d10fe143843e977310242574bab8dae17f25d0c4a50d112bf632c868329261a2257cc4a50a9a547c2de96371bc52bae2b78c8895bf1cf42a79198957f010401e84dc954f1fcc3ff914693571f2c8ea497f8cba48822e4c3af0b91200e304934522e51f2e304935c8f8f15ac25e84251fd24d542d491ca8b93121ca53453f8c721c62199c65d0d761fcc3ff821c85d31cfca8e42e78fba1e14082421dabf61b8a0adc803053a08741a48c0b02b6143c1738df715fa4aba173c15b0de60a4c3648c0b10060a7429f95e110de08741a4834712fe143c189836510da1f1c17381d305d20d143e586f70b920ccc3978afd1b7517266058803053a08741a4956c8667196c7f186f32a0a26ac25988630b9618c42e48df10666157426b814b1bae535c024944923ee307c4e584252c963f1a4d5c10d1fc626b44d59511157e12c40af8aa7029614c45d04aa7954e150255fc815099a26ce0958aca92ff31545758c3b12fe218a0adc31306ca0a4c3648803053a578443687c705ce074c174810d10de3f8c43a8847043a0d1c1a4834518161f2c4d986d90dee15e425e8c8902be2eac284850300920ffc28c806700da051c0a18adf22562afc05582cd031a06ec0a5853102b649dc199904715f2086432a864495bf15e436c84bd0a1201240af8bb904420a1c05b82749367200c14e821d069214fc6058a7e92ff172c2e68c792c5a31fa401c80312fe0a4c364831306ca4fe43e582c3035a547460595e50e0631542b789b290070b0c0d687cb182230b499c86a90ade1cdca8e8c0b06ca0c4c14985470a76052c56f95490966200a56fc349068a2b7c4d689ab2a0130b61a383490f960b0c0d6951d18160c4c5758c5518764abc2e58d8d1bee31e4a27921498230d243e582c3035a54746058313052612d4539954910de4abcac18d8d1bee2a5c0a491a30a29302e3e58c058e7621e632b8ed08f970b0c3e5829d043a0d2443c8a9e954f4154553810902012ee632d8425097a15dc7f0815f02962e860ad8333208e086480d4acb81ce49f243cc87913cf195c2a5830a90f31f2c14e853f05862a023e5c8792c6a279c3e58879058606b456589b38a8e26ca4f3c7cb10f225fc161963519091f2e16181ad0cae1f2c2a286bd0e211f2e32b82c3035a279c13e87cb1e8a56ca3e5c87912fe0b0c0d687ca93cf21e44bf82c3035a43d43e54879858606b41a28349068e21e44f389e91606196c5d08c851596597a5d0c2c3052612d45d08c9b0b964aba5d0d2150c0e184cad694da9367) (ReplayFast.packedGroup 6 0x475443f907b0456298c34f869d296e57448c04c43928a0f848e59281023a41b2601cfd5105e496a5f0c56714a52ea653e84330e0e28b25a9c53715392d4632d9141202e052c36ac40f2a8110ce29b8433150e2a747e6834905ce0d9c888887f1fa63fec57985550da92bce39387250c5a4aa236acfcd05ce1924a7c8a1714c63f341738349222221fc7e9907b0daa29f43f18a528dab3f34173834906ce1924883869f0d3a2a5497890790c0e300436a8af30cb24a5a579cbdb21422f4236ac6a324ca495c15f8f4288673f341a4853705ce1924350869f0866324c621836729f2441c8d48b53191a052c978860718022f8420f900f0a822bcc2aa91e50d2248a2219cfcd06920b9c350843306ce46a4888814b10fe3f4c63985550ada15ac8419077180510ce29b86bf0d3e1a6c62681ad08662fc432c84a5083e150c9b68ba109ee112c10a826107f6101c302861c886714dc6268fcd06920b9c32483af18021c04303888710021b54319821b08662c0424296528dab0b9c29b8c4d1f9a19241a48c010e02221c43f8ffb0c0e1bb42e586a1215a2d9c9788c9f1fba30ac33591f08a6f56fc5438a631f9a0b9c5d48349222222243a888850fe6221c40086d52b7e192434d8b5114fa47fc1b98e451f9249345ab850f14e21554296853714a6457c2c788812c1617241d384850cee112c52051ff85ce3f3432486d517520d24888888714fa20048ff8a711fc2468c52985c9148147fe1738fcd0daa2ea41a49111110a1fcc53e86a122be0ebc8ee8a4096a33f341738ba90692444443f8ffb0daa29f41a48a1706ca4414af789ff16a229c25d4cba9145a1b5453e81610d4247fc2128a52a3ff15042bd8a52975356fc8ff94dd175147fe5318a2d05ce3f3432491d5110e20042e486d51482481c53e46d5abf61b54adf82e71f9a1924351869b23fe2b945d495f9247947fe20a8c43171a156493891d5029647faafdc6d51f9a56fc173864906921c0443f907b14c625a454355f98aaa2eb258dd1d5110a1fccb1946d594a6298c25a8fcd2b7e1bb417386a116360dcc1b88a17145a0a4c90786d50da629c454a857d26aa57de4a292ad24a52c6eadf8a87096a3f34173869b0e7250fc2aa8a7123aa458c8f994eb110a21fc41b858f033a066c3f9907b1636457c266923f075a0534afad629091956fe7e682e70d361cfc99c873321de1554adf55d7a2da4432adfc73f0c92298c5298a7d221a20b4417884711121c041a2834d17aa27fa253c54d094d56ee39f9338ab5b01c4ad4c075034949fe073812b24fd54f6350869b2a7a13faacdc6ef05263ffc81b559986ce46a2aabc6a11fb9547e51688431529428636690a0a8770b9c35e8a9b0c924164529526fa49a285a903c6a123d546562bc8c889feb1524a1d4fcd8d7a2a6a78bc14b18e7151c29d4c01a0c643b43804bcf896a19249b24ae5896a15649b24adb896a49ba55dc6cf13610b9e35f82e7151d17d644287ff110e214436286a30d3617d4ac286e485cf1afc1738a5e8fc30d2490342e7aaae0b9c3f086ff0c3e1c0c1a286bf0d863c5ca4d95988fc30b9c36188850ffe1b8c30387e125e23c5a4d0c4250a81210e1b6949b057e49922b9c14b291d0b9e3f095a905ce0a742b981ad238915ce55d95a905ce0a742b785730aaa1a6c3f095e72aae1afc4d08c53173a26d45d38885229a1c1437f8bd715ca191c42149a195760b9c14e95a90aea15cc2aa869b0fc2579caab86bf096a2d3c5ca89a118024d94323864f15b6210c5e74b4f8d3646545d38623110a1bfa55dc2e7053a56a42ba856f0ae615543f095570d7e1a6c55d8a4f169e29b255dc69b18a62e9c4428a3d86921c0a173d5a90d7e0b9c55d8a3d0af629e251ecabb05ce555c3f095a90d7e29e42aa869b0af229b45278ba7235620e44428a3d0b1e1c1424292fd13f52aeead48fc915761afcad642e795761f84ad495570d7e3f34a7182e729d63fd4350869b2a3d0b9e55d95570d7e31cc3f095a91f9a538c55d95570d7e1a8434d887f20f625a417385572a3f56b45368a4f07c2251417e86049f9b555c2aa90b11f9a0b9e43f907b05cd3f3635f9557157631ce63987029577555c55d887f0dfe191c382914d0d361f84af386bf11a228f442189fa957756a434d8abb0aaa48f255dd07b2aae56a435f8abb1f9a42c42c88839106e1ffc3a795e10e0a2d1c1b78ae49f9b555c35f8a7905cf12d48b18fcd247e40cc28f8837110a105c2c787f3099613341fa80e902620b9c1d84abbaaae1a6c3f095a90d7e547c5d388851575547e35f8a6d0af22d6255dd14d0e0a2aeaa47d55b206a4532932c6a30d36566a92bd265271e3f2a874c6730c8931ce1a48a2895771a8c3508aba983715546444abb961647ac55d4b598d461a841a981610682190c2a04b55a316453258dc4b5110a21fc3f9907b099a48fc7ea80e9020a0214447d10b0ef51f863f0888f053a2c6c5aa81ad24992d563f095a883c3589c32d828703c21a14344840b0c392cf632c8c7e96372c6c3f086bf167a49eca8f4b3d8fc2223c14e869b035a1cd258dc7e1111e0a74aab86bf0d362c6c60d951f035a43bca8e87332672155459e815b14562dfc5ca8b5517392cf65ac8b4716562d5459e4c1b8d7e0dcc5494b1b86da0dc45ae8c970b9a1b240d6822b0e0e46041a98c7b0296)) (q (ReplayFast.packedGroup 6 0x2b3e5ac8a2a88eb10cc1738609159d0afe1738ac308ea10cc15f91d510fe3f4c5f2855b053a159c2aa92a920ce3c5c5289265163628fa78bc433057e0b9c561847523aa221c4238be50ab60a742b285671e2e15547a58a4925e249943039063146d3d2e34d82e708662b0c23a82bf2bce1b0c8ea88850ffe221c4238be50ab60a742b38f170d462ffc45b8fcb25e20f7c30390632a2a1b9451981bb061e1964252854d2a0657147a59596a55310cc36182bf05ce475444287ff1e2e1a8c1b1952305ce2b0c23a8433057e47544428f1706c6213c1b38be50ab60a742b3855514a228ac9329197a4e615cc51f42bf88662f9423a85650ace3c5c17386bd0d461a6c52a8a7320f22a5c3048acf06c60d9c517949b057e0c140e99196959f1b0c9cf44758d7a29fc95489f708ea0d8c1b391d1144911d6173847514f6192478b9107159e0d241b68a2488eb0b9c21992a913ee192478b86c30d3e1a74110828729ee210c7e581eb2a8a09d4512836308ea0d248d8866d14954aa6173864908663c5c361834d0e0a22143ff92a906c65964883866d14f6292c9788bff0c0e563c53452a988661b0c44287ff1e2e1a8c427952314f5474e59382c316f53c5e21986c30d7a3c5c5078b7314fd3c5e2198ac317ca156c14e85650ace155417386bd1e2e28645048a0d23aa4aa44438a15108e4994a1d4f1788662b0c5f2855b053a15942b3855505ce1af478b8a5514e64aa454b860923a53c5e1b482e708660b0c5618be50ace475478b887f0c5641ecaa0814b2a0248dc50f550185ce2b0c21991d510fe41ec78b862b2a82052c3618c5b0c9241ac5f2855b053a15942aa950124ca2c6c51b550188661b0c5ff9237145550ee8b98a06a32f0b9c8cb8432a79f0d241b391b0a35f0ebc8a691af22bd2076304881ca32f18248cb51d386d24f3ca6d4da5868a36928b7d0ed229925ce1b489729e2f1b0c8e9903e966b2e241618b34959f45bc8334ac3959e2b0c52e4acf85ce54343248be50abe158421986c3159e291c52c8c5b20d62ffc5304ac3aa1a2b0ca1d8f17146a296ca7cd05b148d3c5e78b88bd117e573c5104f17aa1a2b3c1738be50aaa1a841a48f17235150eea868acf2aae2f942aa84330d860b9c7e692a914c218249cfd35320cd4aa6350869b2bce4d541f0925320f2142c28686052a7a082c007942b21ce4a5e05984809f9b296c2b28a58959f0d9c5674ac38d7a29945f2855508661b0c173864915860d241b391b10cda49945234ac38d3e2b3c561866d0cb22884523841b18fd2b3e2198be505ce0d8c38f83691442282c7e6949b0c120d142fa911095870b9c3248be50aaa1a8487984330d864a5c8d89659207e0d1444a8847094e2b3c2b38ac2a52f2f942aa92658d7e2ea28ddc245018a090282cc1fb2a293fce307858f0b22032c2464c938296476261cd07b237530564b48ff32af52106420917295931b0c5644b2d85862cb25f2cc1520b21af46498c3924ca224482b9033221a29545f28a42a4cb499461c52719122415c92b923ea4cb305421986c30d7a1c948538a970d7a0da44218a18a4b70d8c93d4be58d3e1a745f25257829648da61ccc1518721af45174c93982a30e435e8a2f182a1af453f84331926416414e92078d422aba60ac2e7086630543618649187248a41b1836924f628128c0d1d3214d30562198c391926416414e86a1182a481c92b843305ce1924361918106c648a292bcaaf14550f6e1ed847aa40f10cc36182e70c9248a460a905908661b0c8e6836314f64606853916f909e224a60acc1520b210cc36191cd1872210c5124c1588660b9c3248c391926416414e86c3108648a436186a30d420d8ca918fdd10da287c7e9916e955f151c0b08aaf2301213e3ff884f08660b9c351869b182a56148c24c6d884a31b28ffc6bd1485416621986c305ce543482c8ac98692444443f8fd31591416651086bd14ca10cc36182e70c924754914887f1fa6429c1b48fcca01f4e7c0ee4b41a5e22d027a1c7432035324e219937d19260b9c8e98f430ffe10cc36187250d864dbc8e44fcd9416210c5304f4385ce22148ea4c9398721af450c8a2f1e86224c8538c929e8710cc35e8c39145e1b0c17387ff0dc61824649c843152d30e621986c305ce1af41618c39112622443ff874f1926286437186070c124bc454b4c9386924442646d39523b930e62198b538d862b261b387248a6f0da4419443388662d4c564855f187214da564ca71191a14de7e68b5305ce14dc888887f1fa62b248538a2d2a3e49ec50b8363106532367e682e708662d4c29b911110fe3fec34f869d187215842ad8a5314fa3f84212814b29ee27fc1b3884a98733f341738b530a6e444443f8ffb1fa62d42564cac914592d461b38af295932d4c21985550ab62d6453e4537868a3f345a982e70c921a7c34e834d0a6e1c1c5a88ad315d2416458d8ac9157a2f9611594b696a33f342198b530d3e1a748e8822506c62d4461c855b28764fe4a5b8bc696a32d4c5a8943b14f92d467e682e70c921bfc43f907b110e200442382250cb61a7c34e94b7202e2d44207914317b514de35e85370866162c3a18fcd06920d341a282e70c922acc5f286fe9753106c252865908f615341fd90988c6718cca80443388662ea45164c7386d2419c5154ba997523f345a982e72876) (q (ReplayFast.packedGroup 6 0x10cca86945513312516304936a8fc3266452d950d036a0b9c350869f0d3a1a6c5ab857b084a0d8c1b9854129ee47540a5887f128a3fec3f08aa493331f1c510498394ba217ea868433036a1f1c34d8a2106923634505873f10bd25161a5884b215e444240ec6c7079219ac40e47c7a9ba06d239ec30f230906d60df81b514cd1bae20083e4896f196c92342658d8a26aa0dac4b704ca06d40df82e723aa221c423906314890b26831884710ea1b8c347915084cb06fc35e8a9f0866099439e83a705960a7417382c90c8619640da86a10c921bac37f88890ea20f6424289be8e7b06d41738843096d09960df8a810592190c32c81b5037e10cc17386bd0e7a09943e384a5096e210c1d383d89087192495591d48f8f0d1425a829d153e19249998a5684cb1cf416484950c8619640df86bf0d7a0f641fd847d04ca431c85443d987b2112a39ec1b508660b9c37584b685930b9c35e8433037e06d41648a9f0dd7192437f8887110a211c3f987ff2a2a1b8c37581bb0d1e0c3c9bc84cc85971964252881885931af40df8a9f0f8e153417381b50cb219241a29111110e211c2ef83a70f8e129440c869f0d3a52dc887844b05ce06d41a29111110a1ffc21986e30d92103c21981b505ce0d1488888850ffe563c43f907b0c920b2c16481bf0d461a6c34786c51532579c4a2884315021cf450d4945881e2cc46038c130e7b1cf429290510296568240cc41f0a86112a3e3c69f09ee10cc173829d0c921a7c34e94b7037e1f1a1ecc18b089d087e8b79062836b0b9c25b821f036a10cc0df83d9067e2c6c53343d98c122fb458d8c4a843f06d417384b70c9210cc30481bf0d420f645f68c8118960ebc10f8c910dfe46bc443888518ce20043f987ff0b9252946138af5084a15dc578421f85ce10cc30481bf07b23204350821f1fba309a10fc4b705ce10cc30481bf036a0f645f6821f18950f661ec8945103206d419f84b70c0e06fc173898324a646bc62b498387b2251440c84b7036a0cfc0df821f182520664c1856d1031260e903869b0c0e579c2ff84b7036a0cfc0df84330d42087c7ee8983170a056cae68b30903312dc0da833f05ce1a6c0df84330aaa15ac40c821f180d25161ec8607037e10cc3508c3d155e26621ecc1bf0d7a251461e8743096e06d419f81bf229a21fc7fd86bf0d36181c2fe83fb0bfe0b9c35183d90a1e3e442ee8ee90592407c7b08b0b06922e3a1ecc60724a60f64567865b15aa4bc43838b39220a2e3a567c6830d0a038425749458d7e1a6c30385fd07f606d419f82e7096e192421983af0dfe46bc44287f30ffe52945678944969f190c2254acf8d7a1d0a0dac2e7096e10cc0da884fabca47520dacacf036a0b9c25b86490866182430381bf0d7a213c6408c4b19221bfc43f907b12d23d0c613484f8c0e2b3c0da84b7037e1af43a1901b109e10cc1738649037e1f1c14e4acf8c0e06fc9b68ac3835a299a4cccb8f1b82213e9788b38836b10cc1738609037e2a6434d8607036a17f21efc6c71ff906d635f83fb083e19648b2869b0c0e17fc20f869d0cb2408c0da8049096e06fc3508485094a213c1ef8ac313323232561c2e70c9210cc350829d0dfe22243a889bf9836163a427c6a10a921254252841f0b0e14e2420c54720e120663638818896f06fc35e8a9e843f0b9c1d7842f0c9206fc21986bf0d7a431c8ea8887100257fc2e4829d043e151c420421f88660b9c32491d5110e2004aff8411075e10dc063884724ee00b483186110c1e22143ff87f3037e132c269868f096a12dc10f89bf2275210e22b94a1175a315a420c4571f2a0fec1df83c11f4a007c038845d016e399a3e3ca8115ca295a19fc2bf037e291215fca35057e47fc19f82e70c9210cc7e48555175a2d3c519857d146d0afe15f8433143a056c503433f85ce47fc21991d5110a1ffcaf08a070d360b9c21991ff23aa221451c8fc90aaa15e45d38a36857f1af452181bf148a0dc451a833f057d11d61b8833e857f0b9c32484330d36538c2aa91d5110a2e9c51b8a39287e2eb4519421f8dce04cc26941bf857e2f942aa86bd043e06fc5ac8a2e837f087c21982bf15862f942aa86c305ce1af435082c306ce286423a81bf14aa5914336829d207e43cc44a8a43108e18ca0dfc367037e11d610f86bd08ea2a5a0dfcbe50aaa1a8415f86bd043e10cc1618a1915861f1c539855f037e0a748798a42843f10cc15f8ac317ca155436182e70d42192410f82c306ce0d249e7910723524444336814b110e1504423841f084a28cc5288a090c6757a4831421f85ce10cc56182bf17ca1554361871b0d7a1a8434f869d043e475444287ff0c6643cc14e87430abe2dcc4d586e30c0e2104ac58a508c6710cc1738be50aaa2b0c15f821f23aa221c423863322e6418c3039357235e2b3c420c2bf17ca1554350884125e21f1c5044841941a210c5114633857e2f942aa8b591439087e5f28555057e1a842198ac30ac20a74879866d0d861bbc17391d5110e221443f8fd3207e01fc1b18369143a281c4278843147d06fe56182e7096657a48a841ab9082419a03fc801108e19242e583af082247c48319277086e06ac319861100fe06fc3d4821e9e2f182442c4e938d7e1a8434d83dd074a4cdc2fe4945875e134c7c88133271e2b2c74947c7a4a64d543e392ad1289) (ReplayFast.packedGroup 6 0x189634b868f06920d9c312939329b21c02364c47904f11a8e33e94cc8ccf06d401a803305a517d60da931f02124b147f845c9836a01a401a803300ce54ca219ca0902b6287a173c7c714450a565128557144507a632a8aa6837f19849fd41b58d360b9c0da8433037e17d436384b303d21bc414a864923aa483c443888510fe211c3f988210ffe41ec1d684cb099a1b9c3719607075603ac0998609067e15542ab934b05390cfe26c9091079a0b6c3e1810e857f056c50c4295886617d40da82bf0e7e0a7414a85f503d210cc0da82bf0e7e0a7417381bf0aae46948ff869f0d3a1a6c35e86c7067e2954a5b84950cb21a8c50c82970dce1b8c187860722421a1a14bc55709661b1c437886d102a203c266938b21210a562fa81e9037e155c378843309661b1c17385cb02b64ae4af0802f075621bc43690572a6a203c14a85210a3e0a5c55f92ae867f155c25989690d9220ac5d38a96857f06d40f484330bea06fc25982e70d7a1a6c39987350aaa469415f90ef0b922efc364833e8b9306d434d86bd086606fc2fa81e90e661cd415f90ef0aaa12cc3638ba126da181c371886d101e13641e19061249a099c30289bf16c20f2459742bf8a361354363829d0a1e16047dd8553203642a420d84950c0e09ac371847d10da0f0c40792b283d3199c3f085f5037e12cc0da82e70d7a1a8434d85c9103a217c2bd84250a82260caf382bf1d2646bc8a886070bfe238450c81e92729260e21985f5037e12cc17386bd133247fc4c1915093331b1c32491af0dfe22143ff86e30c1228fa42fc81d086617d40df86c705ce1af442f8999235e09945dd4999984a200c5df485f8bea06fc0da82e70d7a0afc8d78a54903b10cc2fa81bf036a0b9c35e86a10d363fd440e8a5523aa221460d8ba6903b10cc0da86a10d7a3fd44cc82e68b9310cc0da82e70d7a1a842e4881d1fea266240ec5c9086617d40ad82e70d7a26640da857b037e10cc36385f505ce1af45ac8a2b04ca200c5ba45c9886617d40ad81bf096606d417386bd0d42172476a82be8b933fd48f585c88fc31af453f87e1086606fc17386c7109e475444287ff0dc6181c9788a0e8fc329ec21982e70d7a099453f466785ce10cc2fa81bf0fc226ac14e91af103a06d4350869b10be2bac53d8aa3110a199a551cba70aaa4d2a333c7e1086617d417381bf13560a743248701036a1a8440e91af10be2bac46588c70e0a0d244fb8667144926ae25986c70aba4754442884f0fe620843ff84cd24161b9c09995bc8fc3115c21985f5037e135417386bf0d7a1a8434d881d0fc20a74287855d14fe2a5c5d3883925620cfc32c841f191247742a492510b1e397c242845d08960fec7ce47e1836a1af434d95bb14fd0cfe35e833f17d51b2633594908b93213c5c141bf836a06fc3f085f508660b9c36482e92822525414e85c9109e06d434d90612822525421985f505d20a7455785c98bea0b9c35e8a1923aa21fc83d8a0f12d228220dfc5f5037e06b42e447c782b628322e4c5c90d930b9c567843323aa22143ff87e12bc228322e4c2e7159e10cc8ea88850ffe06d434d86c90af248f462f83632bc21f8450281b505ce17d4219829d23aa21fc7fd88850fe6221c40082650c921a7c1a487c7163a0ebc2e489ab09961a5c43291e502963f841ad8aa2963b0cfc58e47c7a34613dc0a5966a8d932b3c3f087c705ce17d4219829d23aa21fc83d88850ffe09940da8b41163625a442f8b730d92056c5158bff143d2dce504964f14292d062fa8433161728940ad8a0e959f1f8435e87c714322abe21985f50d7a26fe0ad8a2e8f6700fc3d947e1886617d43f0829d037e06b492681b48fc326fc3f081b508660b9c35e86a30d363f245578e45213a29fc1328a7a955f1a6c35e82e7086606d43f089bf155e115c3518a732a4e09945374aaf955e29a4a1f8a4a955f2d5c4cc926b149126fe1b981b4875b0eb430785de9357475444287ff0fe60ebc57a94a4933329541328a508fc306d4ae387e09307182454b485f867e28fa3f0c1b506e617d442f843305ce2f3c22b89830fc21b1428d858b036a1af434d8739152e1a8c34d909d0b01217e4c185f505ce217c25a87f309960eb426681c923aa42c48b1887f026220dc83d858f247e032c07495f490bf1af452a81b50d7a217a4c1c5f5036a0b9c35e882b110a25a48ea8a5510bf50fc53947e1886617d43ff86e705ce1b8c30486070de2172c25a90e30fe6133407586bd0fc2217c52a81b50d7a50fc9788c6490bf12d426681330392458c41b96291fe51f8634d86a3061e0c1c2fa82d9036a0b9c35e8bcf0fc22a5c5d584f929c51f865a08c648beb217c52e87e105ce54343e381b50866475444287ff1442260c52c899929b6282c4d58a611f9215f4523866b06e617d24d5c7c72a1a1f84173843323aa22143ff8a21036a260c52c899929b6282c45e88bf0d424bc44d58a47282215f433d8c4293571f1ca8687e105ce10cc8ea88850ffe28840da899929b6282c32486a30ab24d9434783732a452666303860914c251549788a0a9307475444288210c924d8495986070c120f0c5d58a608fc326644d5950d13061f840da8a35148e282c7e485552355266635082e7036a5434219899914b646541a49111110a1ffc52c958f05ce10cc30486071356282c9788a609357)))) (q (q (ReplayFast.packedGroup 6 0x365a951c637104a1a7c30386870d0a45bc951835f0e314a8e2e985d50bae1c342229247030248f41df83af1ae234948ffc3871b2d45be2e98a92989f0d3c2e98afb189e34d4658823d1a721c346a24c4f869e174c57d8c4f196a08e465d870d198d313e11d823f23fe35b24e7cd41196210c469e4825904a313c8b789cf1c1d45be412916f0ba6175410b861d081a4a8c957c67d1bf14a8e10b909d0c6e1a24627cc4f0e852096957916f139e209418785d30baa4ac410b861d213a0af403192ad254618dc6258688a56318fc35a82bd1b5a0d24956895302da0d02956c0310c7e1ad49cc83412666028c0849046904b20949568345139e45bc1878c4b1c1d4ab695789cf0d6a174c31b85d90d3e36b416a928d0d0a1a1c6bc87430b760e1c6974825a2de085c18785d30baa20941a2861d081a37e4625c5d30baa431c9564825a2de4abc4e78217061e1ad42e986370baa176434f909d05aa06ec9468689218e311c625882518994abe2ec85d322de0c6c95781d1057612da957d16f255e0c6c4e7863d0ba618dc2ea92b1256e0af4967861d213a101c227935716062edc5f9834726c332ec6cb84311b394d5e31e8637089e4ccc69c8cbb1b2e36742188ac104764a8c6b6533386920d3455a52cf999635246d6823f16060d2455a52b7a2de273c31e86b50ba618dc2ea85d70d3e0b5495b92cf0e8616ac2da8451077e4c1c70052cf8baa1a7c96793071c1d4b3e2e985d5080a0b1470752b7868a45bc18785d30baa37e43a190c7189e4ab66238c4b189a4ab488852b18c7e18dc1ad825c980319246004825904a5452957c36d0c7e48ca956d18b230949966578d1b0476345a8b7d26522de4e748638a66a55335a40c493a29a0f341c685823b195945be93289cf22de4aa4697867d1a614aa695483851b1619f46c75195881a2baa8b7d16f27da1ad434f866705a605bc084818523294aa66d692a38cfa36c2932d16f24ca49f634f86b5059d49968b79248a4a301bc03981a4a4931ad434f921782f60b4a8b7c5d30bb2485c35a869f24920b444e7863f0ba618dc2ec925122de2662928cd8b1af20e0c6d65249939e174c31b85d904960d6c4cc86850e864e9469786370d0a16ec34350cd806a18fc31b825b039a036c03c4c9b8baa175c27683e693bb34cc2ee8d56939f181c4e789dd13a318dc4e849cf93ba174c4e792651bf1273e2e989dd0c0e273c183813d0512326c14590cc9937174c31b840924ca1a0a4eecde10512175493e8607139e27746f08c9b27da0c1c924863724a21a0c8d18df901c204dca3652498baa277431e86b50ba618dc2ec824b041a07449248349295a28aa924c5d5249236c293ec609153927764ee860913c5491eb1e8bf09bc3181c31b92510d09273e30386370baa273c34292491bc12bfe580860915fd37863038637139e274634285d324c9273e93589cf0baa491c30386370d0603841098de113a236c26f0c24b1a9617746e989d388064eb24e8c6070c6e1a0c35a869f068a0c745268079081237e24e7c6070c6e49ac341827d19360b642e985d5139e274c64b8c990c1618344e88de10be2359417a82691a064e6c66d8afb0e0a222c3a9834d061e36c415e8ced01ce04ac087878d206202f41c849d18ba627544e880e104261a9c35a86ad0baa1a7c1fe90cd21924ed41d0526b8ba64944932d0c7188d49462ea9249a18e48f2923c9df0c12279291ecc4b0c123132651d4ab0681326e2e985d5193632843048ca2860f1a9c35a830704ce4b3a8cad195226548c69dc8d16a42f083414381d0a40f37546e38431198147fe3868d76a3e3060422551eb9a9635ec11d8ccc989f06b462746eb8baa175c37551a9a74a34ba8d1c6b50d3e0b4a8cac6a70d6a09ac1348304a2df096c0bc8d699ad2348468e83831a35092e2e985d90496459610681d0a2bb36c4890cd8f070a34c2887cd450bba3732876c63d0ba618dc2eb8403219711441df50b181ee4fba857c4ed08f531166228a86a13b102c575509b8c761a12830ca4d2461311614e8c44a0a310248738518a07310248655023853a2a1a7facee11f6616347e1498b853a262a7f9c40729093fbe361855b18724dca1d9c3b31fdd3f6e25c92b69faf1a6c3508c269f6b16a49244fa79f62399422e8fa29f3b39742308f9a9e97181c6434e699f6a3e9c22e8e689e931b6425e8c269e8710942414ee9a14e28aa749c0631d253b5602480430836426a749c05f0a2d397e36290389b1b19b493e4c918dae579a646c05f00c61452234c63908d21a0a633c3ff081211ea632c035285d315e01183e298871b144014c27808a01242844c258a86306e249844c980f45740574bff82c22fb62a395c297d701ecae44be5870e0e047a44bbf85c2076a5ddc0f3242d2eae024946a970719a410d86531fad2dce04d961290cf419c825886696c3181c9b5442b836a1be431e842b2c1d2d6637c96170a812d060da86f9097a15e436c9619158d1ca63658728965f1aa429a87328e2b0d7c38a43318eaa0cc258ec361096d2bae2ea85d30c392b3e8a690ed24ed2abe10d834b06ce2232551c82f112e20c48598b50937f10149bb49ab8c0a17fc1cf94f0933308440e84983883a2cf242fc209254520760da82d505a2083c8fe4815897215943668fda8fc3022401347c78df256aa195c3470655) (q (ReplayFast.packedGroup 6 0x37e28f8cde1257e124c9685005a00a35c4880c0c9018a0e0c6928cbf02fe365a802c30f0d6a174c2ec869f04964a346cb8cbf05a20e140638d251ba6372409f85bb216d352618981f51a7a06a494781d7046609fc3db8d710f1e35246928d811b92031c65f8de1018233526f0c63d0c6e47c495f4d818d02374a6a4c3850186365c9f48cbf030a339a67cc131020933468b2823301392da69358cf71b0a0e246b84b39847e4a3a56ac1f505c2075a4e8c0bd01923342487d3f127ea36023e9c63f219d144e3e983630a2618fc2ea890f200e09cc1439164921f2b5435a869f05a6243c3e983630a2618fc59c804719ee09dc956834313a12ce656a86b50d3e0b4c48787d306c618fc139827b00864ab442e89d186ca28c2487c90f13a21d0c28981ad1671243e28989d116d21f4c4878ad5050e2aa48b2834d1b1e36c41bf92491a6127464878ad513a219f46c786370d3e1c4438987d306fe060c69849d19a92144c2ea8b630ba637845ae490f8a2617545b185d316ba1f4c56a890f1bc2362c1be8d78921f1f4c1b185130c7e2c0c13947d395aa18dc34f890f13a233e49ce8db10fa6060c38847d395aa144c3e9890f13a233e46d8939d0ba62d7435a869f16d24ac43039111110e211ca8a81bb242d274648785130fa624dc49c86370d3e0d1438989d116d133e64878cf915fe10346fc490f8a26174c3e98b5d200a2da467c8607121e0d148888887108e54540dd8ad50d6a1a7c33e82d302f64aa2802c35f121f33e428987d30ba62b5435a85d90d3e243c5b4834f13320b3a487c6070a26174c5ae8f4d0376243a67cc5130baa1f4c5b185d316ba33e46f0c60916cd33e628987d319f22da46a4c34f06be2b546c586b50d3e36b41c19295059d33e63e98cf91a92144c2e98b5d15aa1ad434f900499f3144c3e98937127236b44e8c34915f62c42487cad524f91f4e487851313a233dc3e9824b15aa1ad434f8d8f1aca0b841698bbb1a05243e3e98353121d33de2ea85d9040e07b2487c7d313a2092c56a86b50d3e0b4c3338cf9035a33dc33e8287121e04240b78185226648f48804cf999ee1d0a487c9e912a637dc48749d18a26274467c837506a61f4a4e8ccf70c0e37844e852b18c6e1a12956c0330bb2175c04780f5004d33e631f8273160636fa626d0c7189933de1af87d2960717542ec820b03d91f4e3e98b02976f061c8994b038a262b5435a8d810baa1a7c16782d1200e33da3e9c5130baa1a7c56a86b5059e401c31f85d30bb22c0c03080430fa60742581cad50d6a1a7c168863f25620d045819333255a12da581c6b50c7e4ac41a085130baa1a7c56a82cf200e2c0c5db834f22ca5892581d2b115aa1ad434f82d1059e18dc1a38b03069e1c648b2817d1ad12c0e56a86b50cce1a7c98f90470a261754167900705a218fc31b8b03014644cc12d826b1776360c6aa82e119f14ac656a86b50cce1a7c16880f5208e144c2ea82cf200e023c289863f29564a8e1ba827a99ef2eec67b82e11aa54a568b28d7895ab2b542898fbf275948c66fa83f91bc9313e2e985d72751312e03a93ac988f1924a4e91d495ab313c15d8ad50a264a8c6238149256e4a52623d2a30ba6312c6278c471bde1c348634ca387ee372a650cd3d27fa355a625d2a31946144c93589dd189e48c469f85f1068a4ac42ea8ca1061e312a935c5d50bb24e1a918c51315aa4a8c9188ca324d6372a958cc4f0c6e1c341855231a56e4f1269fcdc70bba34fa627d231189e37e2935c5dd1a85313e93586b50ba6176434f8743069e4b1c651926b0e86144c31b869f0e32050416081872aa24ac4627526b99464a8c3a0926aa54748c46fc523d8ba6175491e8c46a4632b54289863702924a8c91892b7829218dc2da95510d0d4a8e0a48513252b51dc18f5231aaa21a12651cad50a2618dc7078ca302920c7caa880770d0e43362da85189a9306247004ca395aa37d25f8c6370c7e4f7403c828f2986433412b4bc99c1e374c2ee8d4a964748c46974afb8c7e1ad46514ad58baa144c10b85d3252a1872412cb2317922fc40ad8b768a27209431b869f15f6144c3898711139f060c9234513904a2bec95185131a92273c20694d300e62baa4e7c5d70a262bec6a485d30cf6514c412834f0bb2266431f86b51bde1c342a891a902e236841a092b7259e2b540c389ce95ab2b541a38b8ea59f2b041a38b76939f0ebc16489cf1ae208e458051a98d6a1a7c16a4d498c6e1a1c41292a31bea102428c8149028e46a257dc513104a0d3c31e85d30c6e1a7c8b292cf0cfa1a046a48b0115f62b541649365158135266a486b50c6e1a7c185835f1b5a0b5411f818719954d966fa866329ca0f629abc40d15fd4b3e31b8ed110494a8e3a086370d3e491c9e08688a48f18dc3428689273a45be10b909c95ff08545754513904a45bc31b851306160d3c8b286b50d3e062c0c382d48a2720948b786370a261a047684513904a174c2eb8aff077e18f431b851295ff18f42e986370baa113c57f924717d12bfe41286070c6e1a0c1a7916f22ca174c2ea89cf2b6e4a8c3869361256e2bfc2ee823f197d4ade57d834717614a8e6638de7086237328b2c5d30bb245928b7c607104a18dc342916f25464adc412863706154ade38692b18baa0d3c57f85d30bae1544923923d077e0ebc6b88cbf047a) (ReplayFast.packedGroup 6 0x372434687cd1a4a032c11c8d13063233ec91e90de86331f3469281fb19ce1f840c48d97070e0dec18c8d708fc307ec67380f30066011411c8bb68f9b07ec0be8ce68d1b37246e781fb19ce16340be8d2484ff08cc11f823d1a7a45946b8423983f605c467341fb84fe08e46c2810303fe07ec6b8860f1a7909fe13f8dc904723614099868d19f6039c08287810f9a1eac0668d491ae2355c1838cf68f9b039c01e8dc904723614099802b0baa175c3bd87810f0e40c41f693d107e2371c1f384d502260b641708b031aad1d6e2ec85d700621f82346c2391b0a04cc346878102061ad434f82d1020a03a48578d128d1b09fc6e487ab0d1a03340608d491ae233541348d568d1b09fc6e4875b04723614099802b0c6e40c4020803f0076371c6ab8cd50d1a100413486868d1b00ac13f8dc90eb608e46c2813320620104346475b87da0fc4346c7cd1b9509fe11c8d850266040c35a869f04fe344c07482d3020a183c3bd8d710ede1d6c3468cd48eb708e408186b50d3e0b4c3078d7105a236142e985d901aa0e246928dd30b7606941ad807303a10c661358db4850302f49fb427f84fe3744692427f847236141bf83891b6a35c4133827f1aad08e614083191a4a08e46e68d7102ee47fa375c07b01390c666e88238850336041404239863234945f88e111a2608e465f86eb1ae205141408dcb0b6e42da375c0c519a24f6218ccd13047232fc1408bf11c224f6c6688d811ae108e668980e917e21df411c8cf91a4908e618c8d71047203a49c48bf08473051414080db00622fc43d3812b1b9633ec204901321ba355c1078d3d02fe365c11c928e86330a0401880e917e21df410981050256372c67d840921b90a065f887a700560c646ab803f1a9232846b881f3200a349409886eb0eb61dcc1408387046633446cb8cbf0c7a18dc1ec8173257e344c9fb8cd4a00b32846b88bf10f4e0c646ab8d491c22401465f81811b99401666893d91a2637460b58dcc99a3174c2ec823304764b1469e4ca197e21e9c18c8d571a9238446508cd5200a32fc03d8cd11a4a027411991651ba234f2668cca119aa401465f807b17e21e9c18c8d571a9200fc3758dc91c2200ac0988cd11a7a51e40f8875b0f3e1dcc0578487033d40166508cd517e21e9c18c8d571a9200fc375802b0ba617649468d3d03e240140b98d13010205fc692813128f940162ec85d3251a040c8d44de181d233e2127c63d0c6e093c0c5844b257d328618c8d5717e21e9c6a48de10dd632846928131200942be0bb8dcca00b34f40f8826b1b6a401416c82e519f604ecaa84de18086084c5f88e110ba6176401a81d1251a08cc65f92e927b204ac68990b119f532865f887a70632355c69e8ca1197e37466e88b391b2d37460c18dcc994332846f04d499b92174c2ec80cd0182031c0658d7119aa32fc692928d1bc234f4650c233251d0c663758dc9063203340608d7104d23352375c3ed215d0c66375926b05ea33ec095831905b200ac818878d27d11bae2e985d919421e343ba8d491ae209a466a944b016232fc22b845d251a371c69e86eb03fa37426a4d26b05de36d40fc8d3d05760de46cb4bf18f122fc4650d1f124d52fc63c4802b1aae00fc5f88ca119f604ac6a4917d0eae492494a8dc8a49349242048dcaa52b03340658d712b823492924cdcb194233ec3c4814910b6135491e8dcf0b3a14428beccfb0baa175c1f690af22de37441f98dc707ce440626a885aa15f174c2ea917c994332848808d708ee31dc4839c0bb2895328609d8bf11aae00fc015863f0baa175c13e81f304ea049408f801b20e6328403880b301a203541f28d251b92371c09893ba99432fc409d863f04fa09d4092811f003641cc6ab81f3007e00ac2e985d5215e3494098875707da3282857c13b17e218fc13e8275023e006c05b8125034a372c2b8863d0b6e42ba839c6a70172033406480b71b923494238846f034a16dc839517d858a4f42880c13b2aa22fc66ab87b10ba6176416c917d008a0bc409d92491ba207dc0ee85f11b8e075c0d48d3d041e074415d910117e149266e9863f0cfa09ca6a4c1f303ee35c46a48dd0994332841628dd0a2fb0b643c4917ca47b13542ea85d709ae372ca498dc6a3e30bd416c917da7d233ea651c03f03ee1d5a18cc03f007a355c17a8cfa84ff374c13f8129026a34946e585b9216d09fe13f8319194607d401f85d30bb240148b2928d046632fc01487570e9638443d781d7000a0272802c03f1a7a4f4c0d4917c86330c6416c82e1177633ea651cdd30cfa1a049e84319861e183c18c82e119f6339c69e81a902664f240fa803f04fe374c651874b0f5e076433e8dd10be2371c802910187fe372a802cc9b1b95328e650867d1ba132861f68ca307e61f3664d8dc68c1f1ad434f824b05a10c666738133279207d40e9803f1a7a06a40eb87b10f5e1e9c3e68ca1063209fc6a4874b0c1e37426a4c67d1ba509fe0fa90051a7a06a48808d71247a09fc69287af15aa075c67d82dd027236d485b8dcb04d616dc66a80c11b9109fe13f8cd5018236046e4427f8f4a09fc3e6804f03ea09ac6da82dd063109fe8028d3d1a924a3c67d823304fe35c48f88d25247b0dfc05e93df1b6947c605c813923e233540608dc9034a16dc6e551f1827242dc8f88cbf018e37242db92178b76))) (q (ReplayFast.packedGroup 6 0x93e0288caf19921a34127859b198d093e028824f195d1a360a38cc4849f02e40d2405380a232bc0be8cc680a3014c0fd80c3017a274402893cd194e19fc1348ccb1966077466083950be2093c655868d195a03bc3c787e1079e1f0c9db47e183ba330426a84d7199233142ce87e08f1f014406193cd017a329c4e88269196619fc66581dd198217c43c7804301721ad434f8cc50812432430782d28d1b07ec0ee8cc1072a1a34a628ca91992135c3e2d45710b5093e061805113a24f3433f8ccb017a329c1348cb303ba33042f8878f008642c4127478f83f6174c2ea80350f1e271a127c0510186274405e8ca704d232cc9e6867f1996077466085f10c7e1ad42ea8cad049e32ec1a08a2b064609ac65e478f8bba32c2127c0510186274405e8ca704d232cc9e6867f1996077466085f103f6092c65885dd0ba617545464051819601444e881fb0f8a0e9c1278d9d04d60dec6dc475b8f5a4ff2183c04719ee43241834283809e014c65b405193a202f4028868119b50776237811880a301440ba80430eb600c4043904701ca07746688d0083bb274404390a280a3021c4e88051214504662ea85d7294501464e8867f00a21a0470740518bb227442e9928d0cfe021c0218031208e1e3c22b847108de33cc35a869f0d4e1acc5ac826900a207ec1d3863f0baa33e413587390686144c08c89dd0bba34fca0c8d3b0be21ff451587b706d6077208cc46f08e2010c0188087208e1a9c35985d314f215942ad8a6d150613fc08c849320720a0c95f4cf98d661ad408081871a0133ce4e8826903f6174c2ea8d611a8e377470485dd0be22a3265bccb702210f2e1ca83ca8f1f274404380430062411c35986b5021a0404135878f01ca27441348043009e02e40878cf305ca0b846c18213028240e46de4cf39aaa0b7c6a78d5b042651ba3c7c9d104d6061402182690bb2174c94680510f1e1edc6798cf91aaa0dec6a94cf98bb2174c946803100a202e417282e11a76360c0d482130cfe05040ec80791b7e0ff42f88db699e71edc679837b1a7651c46aa4cf39aa651c469c4cd5a2f6043a668c10d009e014c0fd845708e211bc6688ddb02220e5465bc78d0ff20f2a4e8c0c901961acc35a89d11ae235cc02180870062411c65b810d1aee05d40c38100996f33cc3ad86b50d3e1a9c35993b116b235d46bb84450b524afc1a785528fcf030c046927528810efe1f8903085af0fcc81841fb83f653940fd96550ba6176416b81ef1bea0efc1008d75251a1f9a627c5d30bb2353494690fe8fcf174c2ec81d1049612da1dfcdf503fa350a16bc1fb1bde313c91882d70ba6175c6f280cb196e33549e583bf198a05c42178d1528821db43f3849099ab33546ec8cb705ae07ec6f78c4f1bca032c6fa8ce519d200ac9798dc6996f07ec2e983fb1b2e0c3c6da8cb7198a0b5c0fd8def189e3794065923119fa33e421793ad1b9634549f194409b9707ec6f78c4f246236d46628d97061e32dc67e8cf9085e0b5c6f280cb0ba6176403b817119ca1d5c70880a1046607446a1823f02ee36826e4d4830ead371e3cf819f05ad32de015802d005232dc6544cfd9ab2344c67e4db583f637bc2e985d727951d76074875c9b2f07ec6f78d970ba6175c1df84491989365e16b8c4b03f637bc62792310ba637d46cb8ce91b0e36d41fd8dd89b6b080c16b80c3005207ec02092f30ece00a43ab877d0ba6175c1df842f013e000c0824cd599aa07ea6cbc2d7018600a462581fb1bde174c2eb83bf07f610bc0b88d1500fa027c3b38d9725e637626cbc2031b0d360610b9096996f32c41608cb69ae303240618cb499ff04b467f4d59808200fc6ac4cf999f207ea67dd02314b9312e09a8d868f8b032c3e24c3f9882182461f49d384d6243a16bc1fb13a6360416b8cfb01a218f42e98c4b275a0fec20190ed25a251a423d4cfb9b02274c2d981fb19f60b5e6c089d305ae07ec66c85b31ae136066c081fa9b0b18dc3434d81a9ca34aa692c2172049274e0fd965513a632fa67dc0d12b524eb265fc6370d05274e4e981fa97e318dc57f868885af07ec2e985d50bae33ec22b82d71a4a4eb41df945308062fc465f8d810b4e4db26c0c1fb1ae356b49d64d578b4256ba6a4c35b03a1349e22b85612cb934962ea845705ae349c22e8d2499f707ec67d89d329ca37923bbc7b70eed34f609c81a49a4b274c6944d1385ea49aa67dc1fb19f634b406085d30bae0efc217844925a632ba67dc1fb090a174c2eb8d13077e33ec0c1817d0a9a4eb403a80771a4a18fc85b907c9a4b174c2ec81d12351344e31e86b50ba6176434f818102fe05e467c91c3259133ee31e85d30c6e175c8654cf98ba6175c1df4ce78c92441a66ac5d307f533466fe8ddb09ae340265fcde908ba3772650cdf31bb2135c67f4c9b8272498a3adc04501ee1d6a5f8c45f08c237525dbd2d701392da61ff8c9a83f737340fd8dcb0b56374a0fdc1fb1b9509fe02280490a0908e6030806315d507ee0fd823909d209fa0fdc1fb19ce2a1413fccfb1b9a07ec673817102fa344c13f8d249607010c90d427f825a03bc0fd8ce70312061c6cb8cbf04fe4f6c3b3878b0f52043c16c838516d236146ab82c1251e34f23f0c1430812145a3e6c0f3280d08e66e682391b951a3602192ac847308e40fd8ce70633050c9ea42399b9e) (q (ReplayFast.packedGroup 6 0xd6006800f0066236c033806500d201ac382887f1fa601fc19b90a724da36341b18367064e195401a43279292271c2958976806b00d401b930080ff00cc46d800d0e0a22143ff95e1006a00dc3648928801b440c01a803700fe00349808902801b01fc88188b1001e00cc46d86c300ce0194006806900d60c9c19b8ac9239a460448281eb11de24042ea90f7045631e405b4327a20622c446d88eb02b61724477407fa20622c4007803311b61bbc32a8659115623cc8a691af043e221c47e86070c122414978925311d60c9c0ad866d00fd22c688188f89157440c48148a38d9e566a43ac6c3059b4844392403391c201a403389dd063e00cc01a835f0599208e48e82c30b9224fa401c00f0d861b948c2860711611e3e2b290fc8e7b00f48ad4667824240f48a645c98542172229fcfdf1fd63632295d273054e41e40f586df1fa10c9e88188f4824315846c6403b886251e2008c22b0a7d003e033806500d201aca1688bd064e1cf40338065001e0034008806900d614ac0b188a31c8a2d147e483370a2a048446083e711ae15ec3c7803b116d19369c584da807719ac0198031006a00dc25983c91c3e3b9473b8f851d2a208c729812b27d20fdc0fe803b0f1914ae46d873d02b622aa193c73d064e22f429588da8bd70f247d0452b915649340ad88a2864f0c9c46d44c987923ff2193c73d117a440c39d8327118e228c0ad92f911dd0c9e45e873f1316019c03585190e76440c0328033006a00dc0348fc906e60cdc26485eb0cb214ac4a6890b13b21bcc2e686c5053e4c0433389cb0c3a0c3c304864d22561b9c1938e788bd700d401b85eb13b2259c362880313961b2632a93008bd717ac43a44c986e63f249788fcb03d6132433e86c890eb453438288f28bd7262c44288890ffe1d442c88199053e199c18796052a921b9c2a986c50af22692295c06900ce0194035833706e63f248818031001a00d401b865910e6132429585eb016e2332295c031006e21d437f887f111241ec3a8858f090a113c226840f0a563f544db82651369233632c8031006e19ec33e905f089d13261b98065001a4bc40f5867d2a750c9e7578f7910de13241938862918f24cc0ad894c91634bc44c8489d861e0a7c333473da9ba1cf243ac6490ca2240a3c7c065001a15ec05b473dac2a1cf23c1c07b01762edca25473d93c624dc2e48dc105422542374c3e50a110cde3c780790aaa3f2439e942d113a109445e83371182157c36688cd0f0622c44bf88d1118e4bc43039063053e199c42388db061e21d437448c780221554463497f918225fc47089d111ae4bc430388db14772d54ac749d1802217bc463c3e7093611ea19bca3b11c241e446b86690d963f847f483372b2222aa19bd49b06da0cdc90e489d916e158446685691182210431e87c78dc206d414f87c68f0700c401b8c248e7b1cf42aa8fc90f1e01e444e88c70f0600c401b942d11c2156c2b388cd116e2744455822b24e64d040a58177117a523c60d88b093a341e446b86690d965644470473d8aaa3f243c78079118e1e0ca168567116e1e3c03c95b7118e155483c86e10dea3f24a1688bd11ae22ac25a873c92ff1aec4bf473d91ce0d141b389d10e7927761af88e6913b1e3c03c889d118d239e0da829f149922764ee836d06c61e3c03c85551f92239c2b388ab0f0622dc370907911ae1b2c33488bd096a560c47086f50e7a0d141a3889d044219949ee473d8d96419c34c889305221ffc921866711b61cf446848e78aaa3f2447349dd8f1e01e42aa8fc911ce1e3c03c88c706c615547e485670f0622dc83c88d713a31b2c35b86a1006a199c18788db20ce224c3ff86e5230a181ca4088d08f1f15547e4878f28591ff602380450d6e1aa418647e1808e010c321827a8f1f1e3c3f088c30ad222ea3f0c049008a15543708509097a1f0e45d856711951e3e02480430aaa120424184251196156c24d88ce8f0750b44638565118100ee014803b277d1a3636d90ee88db181ca8443078ace2f3a029c0531f1a11747c3405388c2117c7c1404f80a2014c0278cf103023402141c6c318b61b92127c46d0231013e0298051009e05e40c38d2c809f014c028804f02ce05d4696404f8506014c0188051009e02e40fd83a70d661ad42e985d90202093c3468cdd199e039c06080bf1a52346c204928d0cfe0c1c68b8b231a3204143c193fc8d1b1acc35a81010506014c027814703021a340608de70b6e102428884d5159633aa346c181049e3362141c053050606046f7428380a234aa127c0310bb2175c581405380a603141418d75049e0a0c1d0c6811bf1093e127828380a6031c1d080511a52051c0628d73050642da1d0c0b9050656bc02980c500a2346c3408d308507014c0288283074216dc2d48d2c8743031c0288d290b7237b2141c051049e485c695424f80a6031c6f2405380a601446578cc50b723332029c0531982093c66493ab1989093e0298cc100a232bc05c86a70d66155412795af0a05093e35386b50d5a175434f83a107fe3312029ccab03f61a9c35983c3072a014c65480e7049e155426b85090d1a1e3c3e18ca708c20a0a3e1c4d703f60e5405c915708ae0a0a3c7c4d70aaa07ec1ca86a70d661ad434f8b59050629ac2ac8a688d1b135c65480e703f60e540288caf0506116c66185b71989) (ReplayFast.packedGroup 6 0x1ca42ad8c70961f156c39487250e4e20bc92f400984064162002c29f059d000e0f980090ee602b4001800519a9212605d90e120e51f5e10682ce8e531ca42ad889724da22245b24729909221ec44b855b0e4a1b34419907724da1ca43eb834515e60d645878a2a865b1a5c196484996b621242ad889724da1ca46188c4920ee1c945fc90792a2d2d9639286cd0e5241dc39388330c3e1bfc5b24b5b8ab6225c93348498ab6225c936872911122e5c83b872510661b345b288970ab61c9436686c1106641dc93688491852154494f8b5b17a22ef40e48c1c97a34bc483c860718c2418c5e84c298ab649b43948a9496cb2d9464e4b97a4b246da587cb97170241e45874b5b963e07245ad4b6598d22d9483c8c288e5319a43944dbf9456526c5af4db988264d9c8a64d978aaa3f246cb4db7899a1b9c6dac103061e0b4230bc08b0155078e0f186171b89365e2ad85571532365c83c8a749b2f15642ad8a5692ff00fc3a6897e9b070d448a08225054248e433081cf2ac917e62fc90069ae31bc46eb4d61815255f48e14d5b9dd63b9c2f88ee29aab1d3c3814d5386d2568a69fc36920cd34ee9b5904b2089349eb10847c99f34a3c57dc7ab0f022412006c00d15f533de0069050968300345a0442b801a10aa5d5c00d17550ece00683b299e70034a984cf1801a47ba66ec00d2b9d2be60068af8985b00346164cdb801a48aa1dac00d07693346006905298b3003462c4ccf801a4252665c00d2c5533060068f56996f0034a8944a1801a1282659c00d2b3d32c60069510995b003482a4cab801a439a654c00d2709329e00694ba98df00348644c25801a4e5260dc00d20012ede006931c96ab00347e74b45801a489a59ac00d25352c0e006913495d7003489b4acb801a44e2564c00d22652a0e006904c94d700346f14a4d801a41b24f1c00d208d27760068fc693b3003480949d1801a40524e5c00d2019271e0068ff8804f00340134079801a01e24e2c00d0cb64c7242ec0970859024e11586fb2a7e09ec139808f012619dc42e86b5281927060d8824d251a1954a6649b7801a102485a49b5825e043a1dfc041077d04fe09f90b68f6700b43d949b18c9657fa2fac0210be9269614e8b349323156c9fc498b8e36349a2f1c64b0bc5260e0da900a920b04ac48243cb87de0f2a04cc42701311b260da86c88a570db4295497f83e251c24bcc5d7130525de25f935092cf15ec7a1495f836a569a4a8c1b523f525360da91da929306d498f493f836a4cba167c1b5059d0b560da82d485a306d416849378af23d22499c69d0d3e1a8434d82b2925b06d48c74929836a5552491c6ed241d248632a961e923b1bbc8c649198caa4b2a35fc6bf2ae924561b495189223003420682151bc5242ea0e858d21c124160738104877f032c1df49038862208a003c12b01ce135c00393c291fb55bc474c349069a27b2467c373248903ee186830501f65492090c0430092048424088cf0b060124021842508f9233e4748043009204841dd84810aaa3fa447e88cb1166017c031890311ca1f0c45f85190e32233c71290be9207410485388d912031b74af348fd80860124090841b08f9233e02e801306c202aa3e1c05f00920114031869b0d424caa1ddc63908f904864748121119e006403188bb11a61f0c45983bb090e22fc1d78f8a8f8704843e1841f0032018c32c928a91df1a6c3508504824322ec09088cf0ac223f43e18049116623bc2c3932111b2429c448874f0e0a4bf444f4121919e23f48a6887f1fa6048446e48fd91ca197418548f3826a1b9a3e1c5850f8623ca47cce9708ba3a6a3e1c7c311de22ea47ac04900863b5c71b845d1da523ce2c289c5138226142ac88ef8092010c7d348eba0664cec83148e7a03642a410a8495083611ecac5840115d511de23b864485a706d416948e1810202f43bd877d0ede1e4c3ce92a502a615640cf44fb89d24812092c0d12011047e09d940325ca047c09284fb2621236e30b86848123449405b84af012252d246bc4571a4e59742ac8a8091a3003499348cd89ae437a463c5ab0e8523060148dc8800f1dd43fc8006917b0fd401780cb026a1d5a45bc14328a122c60a1963a88cf119c9c148ab98de160a44ec6e10b0a13fa446c6c30d9631f2439c56914d1208e06194408d63003435890bd20fd200e4018ecf06fa3b02401c3891e750a960da82a505a9026611680b501311b261aa8ff08c6b1f5c859882f111614942e4c6230e010c9e8b69540860f1854341407f82ee3caa029c0531c9a393c22d8e4a80d7205c31a4069893615b49a64067882a40ec4b44065836a3fc201ac6cd006900de1a5888c806b157c39040338c9e45b481940318d9e0d244d8400f8ab62a8cb0e400d801e236c0068823001a00d446d807f110a1ffc44e8802801b00d4007803311b61b0c0338065006200dc034806b001a0cdc03f9181239a21fc7e98d8d060e181c97889b712f221cc4af83af235e07ec3e389a4860f003c46d800d0d864d7403f400d806a00cc006800f11b60c9c2e4891104362dc4443887f1fa61b2418389148d93211c2e586ef235e087c8b9918d1242181c496925312310c1e018803710e62464183812112460b2c4c54327801a00cc1a688db0626236c01a8033001e444444287ff0d861b9a03fc033001a1944380834511cd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29dc7e147a38f46123a30bc67501b6185a5dcc0d5177136ee54e8a311b76286a85ec6390d1142e651782c314312d365a68dc1174542d65b782c3162d38ae86d8e2a97e318dc5f886829d2f156c25a8e96812303540484ea58cea1912741ce991d4a17c474143318ca20cc2677c40d19dd0cc610d833083bf09e40f381df22f142c620684090d15377e0fd83f707de377a857c41521451c9e60191630c56224439350ab8086012424050a3896a42aa5c1c41317050a2e144828b00f10a36146828f00f1354e3678d5295471bbc3659191214d172631283670ab62c3c55188910a3e1d3c2e44b3b8cb22cea3f1c70310fe41ec7e987e2906b30e441a50958c9227ea563cac70aa541fe891940ca0db51e496b90728dd33fd467d45ff8bfe1ba2131c2630c890f661ec8552a0bf0fc43e24e3787e238da5e2ca87053a2f12485c081121541661ca83ef079d41562c6819ea0a7293423d50518fea0f3a826c35b203d33862ac8ce0a09703bc9db5047827a4f5246bc8d72cba262c52b490b8196242a07dc6b701f52fae0988bea9967151c6594f8b80c23e2a81ec6f126153e1e3248f8690e7159c439503b83e24b622fac3530be940e61a495989f6315d49bf41138256044a5a0c1f1299525de49b8b408847108c4bb433f8d2e0cfa56dc64b15b533061a98cc09183030c4604beb81862faa667c6f9199d32ce37c8cb29f3b1e1c42d4f9980f2329c64e4f938286534a62ecc5d0e01311622f8fb2934b2a1c4d28c449f1b18ec13a480390063e32715c48109c218f423f4af78f1a1dd48394ae18c8606e4526449d893a2b8457b4ab59f6238ac2188f9295532ad46e08aa8968f0b0c5a34e5b819602f472d4e9b82c2160a72cce591f3139a674d8f9d1cd140ce0bb8ec0a04b03140638f20a00b401477e4e4b88b6392a220c441032d408620983269cb3118472c5015994e0b52809c59d0a1d40362a6850e86731cc419c500b817a030c709500585c23a6229ac5352a6d40063bf8de09ff31a7c35a86b3159525fe0d4897e800702fc0014fc7869628aa79bc3851e813b067608fc69df71524a704e81825e3a02226c44d003e10848fa4ef38a5a154a746ce8d030e113a2a0d1230a8106de80381b705a53a3631b863d0895040635a86b302013a1e65382d09d030b8400142c780ee0b1a6bcc07100da1452163c0730a290976163825884a318dc31f825c848f091c12886449adb18dc31f825a9a6b18e490443e987fe0fa264bc5cb0b9a325a129d42b2852058a124c25304911d76098875c969f007cab8433986721ae2591c48107fe0f9a172cb2324ca27ea16fc1fb04aa32d46b68d791bba34d216ec2dd1e6e3a341708efa85bb0b7c74382dd1d010b7e16f82e51de5278e31d8b4e820304044f143e788fe120421183e69fe300fc8104fef808e081c03c4feb81a234f27efc58d1e4937566ea8fbc9f2b031c05d8e5c9c47032c7ca4d7b9afa35ec35c46eb9c461bac72e409da7ca027403d8e509517010c5454fd19d4e38544818f1a9f9f50a405548bd840622f27e3cebb1e2a0e147884fa99f523edc1f98f9a9f530fe41f88fa89f4302f486f4f95817a39727c8c1a1034601e27c6cf111d760dfc78c4f8b8092017c7e5831e9f0f4aac8884ec184fa44c41c383831d813e16116913d04e93e0e36e90068bbb08ec2ee411381ce044a16bc04105ad3de636d829f06093d5e32c90b89e931e1c88085109e8704f428b4f3b828e5112787d1d3181d3bde1fa90ea9deb1cbc3a14eef89aa143a227c6370c7a113a3bcc45d28361de41e54eed849a559a775ceeb1dda08040f98ef49ddb3bac77681f71e1d3bae0fa820303fe3bba773cef703e63c42772c2032c010ff61fe85fc99970a9c6654ee3896a3fba76bc4b516c92fe62ad922d17f1001e23080069da73ecc71684311f293b3e71484311f213abe71f845d1e393a6e734845f08b6395a413c559104e3fb274bc62717253a5633593309cf315d439b4e77836a175436f932c9ca7051406f88d08cc308842e986610c891ac635a86b0806f086c01b42b5836a0ad2608c6430ade30421a8c3512935393e39d835c9c9b157c3924e4b87e250c271bc45d28361de41e64e25809210046924e1f81b6100ca234df381aa010c0a488d08edb1f6c3b64ded81ce4eda576c36723c106de0db81ec893b1c6c570849d15c52b86570855b0abe2b5a570caed0aae2b82545c0d300f129de6eb8a7715150c0e0228047060537a641a85909bc7011c10580789317162c4c5449d8aca2b6224bc49d092e01e25efc0430092120a53bcbdf14ed377611f85dd8bba27ea6ebcdd71502155c53a4dd78abe156c5344dd58b1a3eba6e9c63b219d374660c8a571516157453a4c19983215842af8a489b9f16a45dc498b9316156c525426f84de44943224dcda03e0b4a6e5c49b0b8937260da8355209d10ae214842a9b8f1d049ba4dc58fd61ffc2f086e503760c3c1674cf3896a33561d7914f24ed14ae2b68cb684f708ac1b681eb24e614aca9f808f04f532c680f8c31200d3276108821705a531c61dd868898d3193c8b6915298c349a45154c49abce275a618c613190d30a603e8150983b084c107825497f31b0c2ad87208a7f158429f48f381961b9c37188f321a1189e315862721812f460b08cf2972f011c0d88cb096cb1ca42ad91b296b7) (ReplayFast.packedGroup 6 0x174c77a8cbd0aa610bc25184a904b2468c8268eeb1ab21d5c7089543195d09660628ce503f60e9c31f85d30c6e0aec12c82e51a0e07bc6a68079063a49aa65ec7431dea1a9c35991dd16ae32f48d18fb91a7132f631f81fb074e174c31b82bb04b233f41724caf997a510468849d3939e177433d8d2f0a5a062c0c18ce50ecb146c6628ce91a2a01f487545dd8bba16bc2d48df88bbb17742d586370eca177431b93028ecb4d5c34145dd8c6e17742d9818302fa06046ba86828bbb33fc2ee81710312362c2a78de503f61d946878c4b1b7a08cc0848ac904d234744e98d29195e346406384311fe1274e2a78d8b0bba06240b88cff1a1e274a6dec6b522ca0b3a687c00d0582094447e8da08ecb162c33e8d0f189644843b24d0f8cfa0034160825102122b241358d0f11fa3482687cd0f1b6133fe2ee81891b1600340b8854f19fe3612684c2c11ad133fe31f863704b6162c35386b30d6a174c2ea85d913321a241678599058a100427f863f0c6e096c5428cff11fa1d922eecd8b0bba342425b91229aeb12dc66f4d0f86f6370a684c63f0c6e096c3438cdf8d6a174c2ec899905a917762ee824b0d6a0b4c2ee8d8b02ee37e433e824b19ca37942c58d9d21fe34ac0288d0f007e337c3da8d089a1f01446f54cb584261a9c35986b50d5a1a7c94e826b159517760bb8d8b196a34ac2ee8d74996b18dc15d86870b16174c2ea82c508023efc6958cb505de33f66de83811ae932d667e81fb1a56343c6728de5005e067c65a94609b5b18dc3444bc985762f226c5c18b030e362c6d4c6b50ba6176494682d49b17062c0c3825782ea1ad42e985d904ae46a44cc8d639a660b4212bc63f0c6e028c12b810127c235a431f820f253a09ca6a3c07517e1342e6508d0a999336a40fd85d31c1233246ee8d469a9f113c2a94d1d9a3a080c0fb8d4e9a3b362c0fa8d62921f243c6918d1d06ee34826c3c60f2345352e1288d4983f6174c6d88e0f199a37746a54d438bb2175c2a98c25031934e62e985d91a912f2631f863704b207ec1d385d31791274e08489d3159117761c48d8685bf0b7c2ee83871975345e6ee8d42997709440fd85d31a2d17760fd85d3197634e42ee8daca42f05d42e982df070e36826c9d3f3070e364a683c1fb005e33f45f987571c22331405088c11a0d03160288d1b018a32ba908cef302ea113a697c1fb074e18f431b8d2e9ae741f42a94d3383f60e9c31b85d9041e5332687c0511a52033468d4d0b83f6174c4ac8987075e268a5f9cbf303f51d960fd83a71a424d8465d87651a1d32d63ce8d331c2232d46b989031a1533fe67f8d2a9897312c6954deb83f600bca304de583f60fd46f24d9d8d4e1ab402382691a263fe2672cce51a5535066fe8de70b1a34b2697c70d07b1084610882ce9987330c6f58d411bba367268bcd171a4232bc6ee8d2ea41f18dcb285209a0b628da699c1f903e634ca61fca87053a30fa8ffca53226a28228f5d0d501c6272c23e4bc9979247ac4fd4f438c6e3d0a8fdc20b06112aa65548b0089e71b8487084f3204d47d699f8dd8a3e31b6c8134dcd853e37347bc5135943e0b0c52b501f8caa407a7a1c4e91e850bce179837485ff0dd417f9568a0231be48084ee7a26a3b9a8f7c6fb067619127a1ccef1e850ef698d83bca3830fc41e691c1091d476e00e80130036089c66d51d3888a4e826ecc68b260a1a225f9c3ef1bb12c865908bf2a387175463c51bb8dc20c228dbc6c3267a1b9a8d9c1f705ad464614593028ef31de47904fb980ee01bc25747799e3a38fc78d87791d4d396631d868896bf1b0c3678b5e8d6f1adc28245038a02140c36e83e4966b14040248b349cab0fe47dc4b5f8d962d7a270c4eb09c12e1672c845b08be3952598cb311709046608c844ea31f143c76e5181a3023022264c6d1099137a661c8de8969330dc0ad8b48987b06b461e48838d9a220a8c6c4a50cb21142441c6cf110546064178c77912e36325bac36916092c9e607815b164d2a8655e82c315412c4e5de82c316252a8e2e68aa2967f08a45ba43d78c2a0f5a441c6c3167d18d61b48b08865b18941b38635110640d41964b47968e31da615c3c907bd2fee3369590966330ac5fd815b166145f6ac08d8c98470b4c0dd91ba965b2cb4611517b85221f7a8bcc56926e10e7e1cf885c865b0cb4ace47cb8d9a1f2c888516d8dbe18541fe94c2a2b74444ad9870087af0f5c8a5514fa6ba1c0a89ec43b1d4944e689b844aa05f0a1ca964e81883e40ba05fc0bf1d0144de31c868288d311a423e513583ea07fc7785133a01602ec71c51318cf2098a227c1fb074e113a29ac0ff0a6944ae4f6836513d5448e35a916505a92d3e4a88b4f1d0d095616082549bab375476e5103868e4f6230cc61b0c3201e2880c4032a9927664ec947aa1fb037c80450f7853e0b42583cfcb160d43bea2c801f28cd43b631d8686a1d703a4a46940897cb2f9478a837b1e31439e074948d1bc132b665682d0a1c306d4996509594b20b9c5384bef8ca242525bac1e704e92c865ba8bef05862c8286ec6c326321b9285cd0b91535436e9c592849513288451483af143921ee43d8a88859b0e141bd82cca1a319a4557c651155d432e11484f6a193420c4488b718e9e2dc2194c32921c5430625484a300f1088e11180269e170e1478550bf8b06)) (q (ReplayFast.packedGroup 6 0x34b40288101016207ec2e985d50a1e509490684d5232a380461f811900f22eac2048ddb1bce3504020839528ba340409681dd008207ec0068e0107ee00bc1d3848708620f2c66387f50e9608040fe8c4f1aee27046a241dd83f600347008d2d00a20e9c31b85d903ba483ca6641dd83f60fdc006802f074e443c6a283b103fa466a08cc1fb001a465470083f7005e17542ec81290286052409e8ceb1b12340407382030e7a0b6417081ed1ab902c608080b10b6a0312058c00d0202162c2ea85d71a5a379c028811903ba02c41ff8b6907ca340422b812d033e07ec1fa80510f421fec24740b1801a37f470081fb1bce0fd42c586371bb60e5422d8687091e470440485f10ede357413480b119b10776006859f1c09046600685d30baa4d5c2068d77058a0e246c44101801a37ba062ce05001b003402f8063018a1464006823900c217642e98101069e074402f805d00c637e438685511f9e37d40fd85d31b42345c6624101801a031402f80630a3200340628df902023bd43e941018472012402286a70d66174c2ea8c271d2632844d489a3134e18246fa40c5801a012402286a70d6615340628c27191a342a062c00d00c616642cb8bf0801b1a9c35986b50c6e1a7c2ee80c5020204640c3818902e205f40068b5903ba0d3c389855122ca19f465d8681069e33240fd86a70ba64e5c125858d1985092e28985d50495077608081190bba077418c83a083bb04040c381dc823304040be81010232061c127411982320d3c08080c50bba1a9c31b85d50d3e4e5c2898f930aa2152c0c4800d0e2619ec9e3824b950e0a74b378b89178a30d45688b8318810466080817d0496040408c824f8312342431f863704b6174c16f424b8232077433d824e83bb1ad434f86b3018a1a9c080817116b217746a74119830e040608c81010bba060c41f4119823218fc35a863703ba096c12582e505a9092e08c863f0c6e077412d8cde83bb0604080411983060406080824b0eca177406281010232092c2ec85d7031a30940ee8681089e350a0eec1dd04a21a9c39981dd03f600bc7058d3119da383c6668a7700a204c41fb84d51a96459411992e90f12328c6f68d651a26340a128c60f1a95092e08086b504960b4c08085dd018a04640ee8177196a0d7c35387390e8632fc0718df883bb07ec1d386a70c7a1acc2ea93570cfe2bfc9e3844f08022a1c14e8c41178a13fc23d9207185e0f245fb41198202062c6d441018c7e174c31b82510202046412d82e505bd046612b810184b2174c128904d1a9a34e40ee818b02ee18f406286b315e21774080870d0aa648342178b3b189604646ef8d591a5633144608d1484b3468c0eec63704a2177406281010e1a1a1c35387430e72096468982f1253a18fc359935904ea07749068ed884b31a9c06286b30c6e09442ee81010e1a1a1c0bb818b0d5a3fe40ee850901aa18f457885530a1e10bc251825884a3094434285d90ba618fc31b825b133246a2342c251018a177435386b30c7e1ad42e985d90d3e05d45ac868513320d3c6b94685a3520946080867b018a177431e86b315e234ba080c6371b5a0404342869f0d4e1acc35a916f1af636c41c18d8e820304040c58bc9273904066d686b5193a4272062c5dd018a040444e817d0306060434092c30c1e094433f8d48913b227406281010d02243c0c4915c921f22746c380c4913b040406280e307410406080818302fa03142ee883fa586183c93e43d98a961612080c3d90a9603142ee86a70bb2175c080818702e204240138ac904d620fc04c8584820304041ec80c50ecb0d3c89143d98eca040406285dd07b232fc77a890e8ecb1774062810107b207ec1d3863d197e1d0c3b2818702e23a346878ac70a1d1d962e985d923524a34908818c8203177431b81010e1a351c6fc94d30d05040606281010312092c8d143d9a6ae4aba080c177031603140c485dd0d4e1ad41098d9d196a0404180945d061904060fd83a70c7a18dc0bb818b031233943b283d881c703842048c6e818b03140808187031205f40718d69069e2b2a071c0c50312040431b869f0e2605f40c3854b069e177433d8b9b1ad217642e9899903f60e9c2ea85d70d3e4c1c07181090b0a02d401340e381c618f43598141042e0c7c71291eb113a15fa080c0c502fa04046b485dd018a04040c389cf0c7e18dc12d8acb8ba60b0416f49cf8c7e18dc0c3825b0d6a174c2ec8999139e45bc16749cf8c6e1a2477a8b571a46346c1bc8d2082030624062c0c50bba1a9c35986b50d5a1a7c080816b03023d0ca1c8aca85cb1ad46b1410185ca35a44e782e5018a17748d48d331ada028c0ba945d0201273e17280c50ba6175420682c51ad10b9606285dd05ca468c06285dd0c6e0524677851885cb483469c40c58bba031417281810c7e18dc12d86b505a218dc66f90fd0d0d0b960628d6905ca03144e786b5069e34cc16a4b57a7e6364c6b749cf869e337a172c0c51ad2273c062863f0c6e0b940ba825b1a66485c65d42e5939e031417285dd031a1a9c31f86371dea1d0c34384450aa62d5c4e9d2d104ed273e06286b505a20b942ee80c50ba61754162863f0e86337c7df907d174a154a172c6370d0a093e31b85dd0d1242740378073034a491a062c5dd139e274c6c2824f17e6062c0c180c519ca05dc38681fb005e) (q (ReplayFast.packedGroup 6 0x5d45f140658bc621c40324aa1836a541a2f1c0650bc61cfc17485470a9a2a8452d843316412a862a3854d154248bc1ed8aaa964328d48a48a58963f2eec9ac82d0955747cc6004aa98cb61a9a550d22f0c4d248632a86190d0521c639f854f1811178e39f849b17f510ce523856314b10f6e5fb90950ac610ca173ca4b14d24dac53d40658a9e0b9c54f82e70a9e2994173854f14320b9c2a3854f0a9a21c449085990b5e2a845d28a43074242e41a99237029605c40ac815d00ca0f6c0dd81cb0bc62a42550c3690d9e380c4199271164124862a789210aaa372c5d249218a9e0da425a90b9246e052c8bb852090e30b9c412c5470a9e29fa1edca4d07b6009a173c2e714ce0b9c438854f0a9a431c41288e91b75209650d8a45291e47cc0a58555246e171424d8685104a2cc4554834d0e12575c443888510fe155440087ff1ff617148828485176a52cc4d883a716d62ec2438cb1f05cf0b9c92d88710a8e1534490951714c6316c51a8aa10c0e536c5054aa18c9e416c92a906b1f9a29849298a46924321c4173854d12422a842b98a0695431b0c62d86371fb623a4a6d86070ae628cc4f78a370ca2494c8358a3e924315cc52048718a8e30cc2a382e714fa21c4474c357096e05d491b48718a8e1b0c62d854d185e41ac37f922910fe3f4c81f866d141e21c45fa8fcd2c1230da438c6c30a8e153461786ff10fe3f4c81f866d245215548358c5b1496126ca6d95dd0c0e06d491b835302e225440328fbf037652146438cb111d22b3c4388bca91d3314c9098c7485cf151c2a68b3311d22cac66b86c31542313c31082e718020a446e0914d291e221c442814b06b6248440087f315b6284a173c6c318b63f6c8dc82e7180241bc59648e98a9a151c59988e9164a2a865108dc1141523a65958fdb189e128c31b8aa10b3216bc60088e9155622143278cd7220e1ffc5968dc118ee2852596ca052b12543a595ca2d0062285a592cb3700622e32555c63715560d9c5ba4aab955618dc55088850fe621fc7e987ff1fb612d48338c791b822cb459286dd036a2464b188b2a98f357845824aa18e0a45345504b338c4e2cca63bd35520ca0f84639c4c103ce092a627c4b523ae18dc2aa8dcb23fd312e327864917ad18d61b3863498830d34aeb4c3fa05e30d644e9125218530ce1b48a0e985f19443278ab6970f071c1674b33966600c45c34c27a49a16647e44c2586b61f7a5e5cbcb162e57745ed4c09a45e0afa5dec35312a12ebe5108a0b16db51545314b1f8a8e2a0258ad1cb26aa0f8494084c114992c4e8f98a668ae715cc91b4aab955612d458a863716252c5658f8d5317792aae5b68bc71b822c52550caa115552c365d783131619300650e8a0702b629025fdc5750b890afe5178a9b057e29925fbca530ac629c25aecbb11b822d725b5d4db036a3d2a589cb1316d52fce11586b897e321cc5254bc981aa455a5d2c56714a90036006901089e700342794b93801a47ba5c4c00d23b52da6006930896b300348744b57801a44f2270c00d09c12d36006913085f7003417d4b3d801a4882585c00d2195091e006824695ff00347524ad1801a53d2565c00d21c1185e006861684c700341314ac9801a50d2563c00d1df509260068248856b003415a4ab1801a3e12137c00d04dd047e006811e88cf00342334477801a11da4eec00d167902460068090939f0034a1347c7801a1f1a1d9c00d0765270600694e09347003466d4999801a410a4bfc00d18fd253600690e4812b003404a493f801a53ca487c00d261923060068c7889ef003427b489d801a53da41fc00d2991206e00694b68fa70034a5447d1801a2532045c00d011511ae006846a8ecb0034a0640fd801a03f2389c00d28bd0bae00682ea8567003415946b9801a4e0a27ac00d09e91ad600693108d67003480e46ad801a24fa278c00d09e1137e00684de8d4f003480b4645801a191234fc00d0d711a16328864f158118fe9048a488c7b0a7c8dd46378ace4602314c6692b21189e5858a7c8c1f2a6c3078a55105e159c63b460f94ca302452a460d94962fec51245dd823a2cd22ecd0a70bb21b0c6c691cd148d17665298a9523424cfc54745d7872a0f3a2eacab116c5174e43688f28b9329c4289d0a114c5142631d868289ff2d3464144a394460b0c506448f803e009421489dc8673003437b833888d3206c1ef444f8cda469a21cc03118e5100632a868687cb1b1418a860d0dc9097632d8221050e097425b43a194e6159453f433f867e2a7a1a7ca7b04f6283a19fca81148a452453a432d93ee47dc53c40d3801a034c83f431986ce2892178ca71208a294a172d2f114550b7e0d68c32853b27d42b489f084b71b0c3668a7084b3291412c8a6680a70ebc02942599526300454f42578abe3ef2128c4690901093e1a4832c849742ac82942398b6a3ed20fec09b226502ee05d955883f70d243e841ed8692172207dc6a901f507762d48318823316dc992410188724402062c691067d02c60da8cc0809f013c5c9405180563bda027c6290c4d00de3288036805b00b44bf400d809e040400681470c6e146485b8cee809f040400685b9018900360068d2d00a202c4080804f09aa3a4a027c2390092377c022804f008e00e400681fb005e34046ae8ddb1c0204b40fb83950be241443a54051801a) (ReplayFast.packedGroup 6 0x1e4c5328349185109c679381dd1e55000679382ed013e35f4736802b01d20234083877b0f021e4c79580011e5a23842c68e3f1e42010c06a8409012211bc78e80cf1c2a01f43f38153085e155c16b92dd00f204f474240cf888a2cda000c1991cda03a4046877b0ede1e1c3c98f2b0f0200ac79382811e422fdc23c800100fa020470a8e3f019e010c5b5818b0eba2f9476081ef029209c403c840d1e5d11e679382ed013e054c28d8bf51c7e160423c8f1d077e0c444858e8509f622ac9508932862307bc16c831106023c425fbcf2709aa13a496e8e8497eb3c9c04f941b015e3c7422b94b885033c9c04f8d7d08120c8c1408e3e978f38443ca8bc6979706647604bc781862c8a03fc07f1d4d2f0e8778e3e97130b84485c12d254d1de6204840507fe1de230dc09f0a310b5e02081ef05ae40c479783ef1e4e3c6c30d959289f358ec78d432388e20242056c0ad1d0a03bc0738bc31d4d02b60568b891d4d02b609c809f1fd602b469e807126463c841918bc71cda494494e8f11026602e471f92a50ee61dfca0443239c7e115c22f8eaf1e5a522427c8c56815b027c7f58e3f1e322f1c7368139013e069405c80d71c2a01ec5c48ea701d202b478a81831e5502b619181510f321dd405648cd89c60aca424c40b1bc5027e795809f17963aea09bc20305ad027e2c582ed026e3a9c0ba8e15109204dc75381990a8e027c742935b119a49a484f48cd808a04f49348064826f0bb42a785470a9a162c6be8137277a38540c38e6d119a242c71f92d10442126c85e8ad092170bb42c58137277a38540c38e6d017a1ed2466ce1513e627dc50089ef257e45348f98e3f110e233440095d8826f052c2a7809f1d0a0114119890b1cda06d40c480f3026e2eec5428f1520520a7c5a288fc92171534119890b17af162c3da490b818602f470a92bf1c7d2336098890a813f3cac04f8f210b523c9a04fcbf51e56061c70a8bf517ae3aec065812d1e56162c0cf879d1c222feca21809f1e3610bca248f1d18123cb44668bf698133cac2ca8f2697f73cac03e8bf782e23a9a5facbd71d76032c096858b1cda2fc60cf879d0efa24125f3c1751d4d2f5e7958bcb8b5a3c9a5e3c17d1e552f0e0b28e6c971305ac7954849909238fa5c3cf490f352dd60a4859529a509c60fb82711de12dae1f883f51e4e3c7478d847909ca46b2499c2711dcd0bb66be8135025a04c47938f111d0a39b45dd8a8505f20bb449984e30d3d2cde892889d257d2cce32d8b889663085c4e546eb845611aa04ecf950dd63e5404e48f991f238c2157c2af02b2460a596c60922a12cae3288c40851732ac145868880a7295c0298a9291d722cc45f88cb11d6234a591d10318512c86529815b148d2c7e54a815b14c12afe71e82e11c651ad635a902c9557126c2ba85c28c1701942e043c5878a182c94c4963881243324aec0650b7d256e2d5963a8f8319448b587c10481219e9ae870490b3011488c4749a14e21642aa919c8a43062416941d583aa0c845558a370d9a37242a7854b178a157c39288931122225c41090570ea216442c7819d0e922f0c5e384b9212214841f892b28e93075451b8aab1b92153c5e2855f0d9a1c9444b87510b2206742c7889120ae224c410854b064212cc9058ffd07e228e4290c55f0a424c4c42280ef091a1064885880883ab28744f3895b155628dc36686571da21d045e2855f0e4a224c44b87ff0ea216440ce819b03aa563c5ed41d58abe1b3439288970ea2163c44890571126208438d84b90a424c4c8488845157e13640a7814d082e0fc4246880d0fca1e2c1e6810f10ce07546e089630e91256e5558a370c0e28d44f38b2325da48542a786cd2046157c8f087251126225c58f87ff0ea22f9c5eb895d12b62c842c74b238966181c0da86cd0cae3b443a090230abe478439288931122225c58f87f310421ffc7f1875124162afc2c78b23190e08741d38abd09a644149c54b238d9a2f9c5eb895b16434c4c4794b1f912620842af86cd241612cc3f988910dde172c431829321b52aae1b38369143a56dc50341278dae56ea07cc12701f22c7a3c7c4b50eef156c6f4463f8d864d4c93646278aae12e4905938b099918361b38bdc8bc70a8c5c345d98eee41ca23fc36913d5089e36687cf0aca12e46474223844e088a154c62714b500ce019924d05510cfe6178d8318950aa615485970aaa151c2a680330dfa49a4817833f11fa1c0c12d887f1fa61c941b38a1d144a1e3c51143e79cb209d2154c2a90a8e171424d88710a9a00cc37e9269067e096c306863f1fb61722154c03324d20aa2155d38b1cfd0aa62a3854d0b52165401986fd205e1764154887111fa3d9a154d02f16460f9c28a82ab0552050c526847f257e4d240c645d98dfa0d1414f870310fe3f4c1f38871067e096c2ec860c87cf35e45908aab164631bcacb83e704d6178a591c40d226e319a555c2c715552c8609e938f0a2a11ec206913695571a2c8588dd9289e565a2f1c2692a710f6e87c8a928067178c5908547201a16542d4908f058e471455587370dfa2ebc3138c01205e09ac47e8b2307b600ca590c5e3058e0c042a38b21177a2c960b8923696432ebc84a8dbb2142189a323c6470c0e4d7a555d0b11bb121ce52b8a81221a299a438d4a117e25284439856514910d5e11283572306)))) (q (q (ReplayFast.packedGroup 6 0x12402188cb126e230c2ae84f88a2314442ac8cfa8a23012402184f99a0a3eb2105c6af0d6a082c27c856309aa017c024804300c614447d644f98416017c03184f90c3626ba27cc20b0d5e13e4290899e89f319c4105c4f90d6a1c34357804900861c3c39e88590b56082a39ec049008626bc82d8a370a9a082a387c4f90d6a1c3428390a1117d1c3635789e90ace265c25a870f0e1a162c0218049008a159c47c841509aa21642dc89e111ea363472d90df10511c3e4f4852113851c3602f80490086018c28a8fac8d6b22fc35786b50b16017c031861b0e1a15842ae89ae8e1b018c02f858b0a2201240218fac8d6b408c35788cb0092010c2a3820a8d5f010c0248481117519c602f80630c37146442c44f989f21cec29d45578e1a048229dc05f00ba0184031942c89f313e40218049090214ec4ba805f0092011c02280630a3225f428086c312de157c7808f9f26fa246c241897b214e17c49a9453b99f61486024805f00c6146402185611f59141e0d6899a89f3153c0218049090222ec0248043041513be2c290650b05120e024804729a911563368aae888b44a438044438ab24312105cb851f4d079e10595f70982419436e95e7088611ec0f38a4c88871304357925320ca1b74af386710cfe110c2418b3f1499110e136846a8417494c206906504161b74af3850d092e4a5c03c411ba4a6419410588590236125c58a438b871641d438443bf81b602aa1d9c703110a1fcc942882106474e2c9054311836a329c34f43038a420b3a176c56f0a761aa499c42d784420a1c4e984b6856315245e9427f884a31b43b2910884e31f5444a8af2847f106c4bf406f81a2037424f806f00e237641f08c7083fb29f45128dc1141d07ce150835523b10266370827f0765022e045809883532ac405b41858dea195c4d141238d6a13bc90241138c9e4082056c0f723f1028627a8506813f0ffc2ca9144813b03cc09194c7119901fe03f8e47013e390c04e82bd1c5d02760228e33013a0b649c5409d813e390c02f8061063d01fe03f8e3900c6399ca0a8e6280ff011c71e80451c66017c02e806100c60284717807f201603247118001015a38ec67c8233013a3f3a056c0131dda02762228e6680ff011471980a11c5e24143c087ef0ed21df4015812d068a027c72180491cae011c71e805f00ba00640308063272246cc73580ad1c760ac4089875725c639441ca809d0bb648e41d8807f085e39747e784311c2502760238e3d03e6000400b806103a24a341198e130cfe0272089c0491cae00641f782d6815b011471980a11c5e24143c087ab005604b40248e57008e38f402f8061272207c40d48b3903860efc8188e130bb639741f784431ca102860228e33025a027c72180491cae011c71e801900c60b0471d8113015a384c11f8b390f661ea41f787671ca2516c0504113a01602b60c38e66813f011c0228e33157e09c404f80ad1c5d027e0c28e130052012472b801905da38e40fe809f07e60fbc7358e5125c6514c71d85db0225027e1388047008a38f4719812f013e03bc1c28e3502de391a176c17d1ccd06160bc81851c720e1472342d7a5c63942138ce6309aa3232089c0471c7a06a40228e3327fa1e943d78ad4815b49fc089409f83ea0b8439e407f9cc6399c0a485a929a5000679380011d76051c04f93231e56000475d81811c2a05ac753817d1cda060c78a807f1e2253a43c087690ef61e4c05690251645033e06b95ae815f0c0c453407f80023aec0a3809f28464022000c07f1e42027c000858d19f5000603f80011e563c9c7968b750d15000679581991d8200040bb8ea680ff01fc3ae8e8480ff02bc79380011d4e3cac0b88e6d0812033c70a80c305da066404f807f1d8205245c3819f04e23cb44d984d509ae157478e94e7178509c67938409013e02bc0678e151afa0c8c8368e3e80ff000403f40af9e4e00047538f2b02e239b420480cf1c2a030c01482ed033210bc0578e3f0086023c06a94c528b23cb478e875d1d0a039c26b93b70f1a0b5c03c8149206502be0678e1500023a9c793809f015e3a14a10941701ee04f422a8f2d09aa3c7423094370ee61f941e584f8815f033c70a807b085e3c9c0008ea71e5605c473680c305da027c073827109aa04443c68775015e115ca128dce84e310240cc91892065033e7958be70003052c79382ed013e000406781490eba3a14077850f0a3258ec9e284d508123c6c78e877902223c841ca92d10f1a115c3fc943c819f0004795818b179500066be8f27000211bc74280ef1c2a3cac04f81891e2a09c477793b68003155c70a814b1e4e0bb473680e90eba3a1400080cf07da10247908fd128c61d9c3c58311021d033e79381490c35000673680e90aae385403e8f2b019e00040a582ed0332027c6be8f1106fe3c640c684791fa25104790842f20021e7c3b9879702a6146c0cf8ce10aa64a94387826f1c7d1d76793813d013e33ec28c945d08124bd22abcf27013e155c4df8e848aaf3c9c202809f27ae143c73684d5136511e68008766819f35f406740019afa0004067c0cb018602f47908e151c7e033c795446f82862a145dd80f3050340a42718aca84e32f1c3c4400180023c9c04f82711e423cac52e858d1e5a1f3474280ef030e38540c48f15050210c44588f1a8503208c51a87630aa2) (ReplayFast.packedGroup 6 0x18c2b785171ef508d6867842f0e6e1554a5880490086190c23e832512dd001e01c80090092010c00382b91309001e01c80090126012400c804300c601fc7b98f6f07e2001c73a8313085e0b741dc8f6a800f00240498f7300923dbc1f8804300fe03040228e9104a200e400389051f021dec3c0876f0ff64a942468ead085e193c7bf92550a5a08d2189c0c1091a2024405876f1c224a94a3c8ead02da387216ec4311efe061c70e42518072002404988790086012415c898080730024049804300fe01241288263205e1f846e9924d127e00e444f88a7115e43d446e426380be01740308063285a1f846e9897f04bb0d9c45742519ee611747b740098126002402180490aaa120473488ba825f3f5c28a4039808e010c13e83e68013002429d80391176024c46e812f249a229a097c04300fe017c024806105b20c7c1898464807300240498049008642ac76a847d084a00e429d857d07b100e6021804907763b444724009812600241b18ed500860124128860708fa109401c812e846b26f44b29041214e1c943608c48825f18fc4f08995137a47cc4b24039808601241dd8ed08013024c43c8093008601fc1b18047008a018403182dd20ee2254449889110a21ffc13184a70a0e00244e6803908ba3a7477f82e1126a120c30e852113b500e60248047008a401478b89350906276a004c6c30e9e211c0498363046a464c3a78049008e01147d4860111aa27248888009068a00e474e8eff05c224bc5ea836d04b900e6021807f0092011c01c80450182117474c8efd200a04bc807423590a21bbc049804300fe01240238039008a018403185ef078a45a430e8e83025e148444d85110aae3e6c06084591dca1d643b987ad0afe08d48ad457f8126010c03f8049008e3bf4345801704662d046ad928d20e6388211ac049008e005c0308bef03a227ecad882351ab5155e22e85f11dfd144628892988a43182478b851188ba3eda283c50713c1129e1b1907711221d3c44987ff0cda237402480470d86129c86e86070c0214448c288d28a2347544e444a78092011c4e686e5230a181c30089da84c70d8c83b889510a2024c25389e10a22024c99f89db0caa011c022830f062624d414f91bb04c62d844d644a781264cfc1b1907711221d3c25389d70a220c3c1898705125e385c48345118caa19b484990dc894f129c283c36320ee22443a78093205e1c1448444a786c641dc44987ff01261b2c32a919304c70124023868b1ace44dc13144659e7e117479e42dd86c625f44c0926d11221d3c382902f11ed04864b885211301024e23281210dfa024c3a1420b8456433a049c20b05ba0124021896701251246543894728aa249a16ec20b0922024e37b872f0e560b7404988dc85bb017c030831f0ffa2b2a049c8bb008e0114057831305ba14441b28093115d1246090820b0aaa15f476a83d991860c964599149119509767e389068243237447284650416097409042b98fc211f2090d0cf0e760124021864308fa048212ec25d06b2195c02f806106160a841b6831f164a0b4212ec46504161cec32b80150032018c248959506160ee42a5825d098e15fc15c8049008e005c02180611a4e0a1c35142b98dea0dd40da82eb0009097632b830b0a9656540da836319f6017c03185190dea155400c8061094e040c0c3825d0d7e0ae4187831f05d6120c2588325099a204c40b8fd310ee49b49f3918513bd0c964cd8957132625044c48413001e19a4551832517f10ae6024804526521adc181425d8032018c1dc8363008e005c022806105820ae48dd825d1202533430383d91336255c4c9894111f62e0c4c444a78cae0c2c2a5959506ea0a7c16a805f00ba012402380130086018403181a50b0a094c6938eed0319124639d855687b318fc4a9815b1271026600980190ffa0262090c3d902411196232874111c9119610584a709f21554853889108ca1244283896f0ad6232c290d16312d9141e2b68571133a3b5482089588923082c25384f90aaa429c448874f229a119410584a709f2155485388910e9e12442b6895525fa1c1447b449189aa082c27c871b0b123b544594465894e082c2aa84f9214e224482b8895100e19a42c5850720b610542908d3b07924cd4293846507f2030424888090ede4fda290c4f90416129c2838555214e22448b189950416129c27c85070aaa429c44891630416129c27c8555214e22443a78047008a1c14290830f0626261c31e891e8a43429c44987ff0cd2461486e8607131e485447d45078aaa429c448874f0a0e232c2b5870511fe4bf48a689588a0f23741e48555214e224c41083df117d13e639f8506894f082c253873f0a0e1d042aa8049008e13e424186010c26181c290897d123614dc94894da8a4315542b68ed511d513e64bd89db0ada15c476a89b9134e4a244b044a78416148427c89d713be15546c688951122211c3a7861b0e82276c3828907242a0d6c4e48649229a129c4b0461b8aaa363444987ff0ab31b0c8c945218416155402480471922237429086070e82120c30986050d56156436085070cda363486e889311220c4c3a7892b222219241a28dc48ab327a449a866d06264372288c04900861442290c049008e1802288cf3508ba390227cc71b192206b44c9420b84161cfc0218049090222ec105851119f6)) (q (ReplayFast.packedGroup 6 0xc57043e780063a1a1ecc00320290f160018f90877f000c24b43bd80062f421ddc0030a550ed60018d8086d7000c3584337800626da19ac00313890c9600189108627000c468430980063492176c00319ed0b86001842a85bb000c67842bd8006337215cc00315f10ade0018afc84f3000c4d1426380060ed212fc00327d509760018cd084a7000c57742518006316211cc003199d08d60018cca8163000c058420b800632da0dfc0030941058e0018cb2825f000c0df4121800632aa057c003195102ae0018ca68133000c12f40938006306a03fc003176d01e60018b5480c7000c84b406180062d1202fc00320c101760018b028093000c575404780062a0a022c00314d5010e0018a4c804f000c4e340198006009a00bc00300f100561a68f4d13f5004e1c38fdf1e3d00260cd8590800f20d42c74003802a230c00b80130012001c02380030aaa16742cb85710ad622fc46588bb11ca10546018e0700b9000e02180070026011c03f80150b16000c02480450a0216dc2d48eb31dc23e8475040178026001c00c8017008f16d42d188588033005446140178cae004c2a7800700920114388812111dd0056003801300be002400a85690026001c00b8fbd0b523f0a00bc009002a004c82288910e9e001c3a084a511ca453445940159176004c24d80068027011c00a8009012615442a58013002e0b0c4ca801706420024023871b134a00240238015012615442a58013002e0dac1618a4116b626f200bc0150006005c0f98940802f00240238015012615442a5801306d2005c4a3893b16b6250a00bc015000e024c2a886570032018c1dc80470006005c03083591da20a848a08aa10cf65332009c71b124e247c48b892500262d6a049c0930029011e67d8015000e011c00480990d9619a424288cb0ab600e204cc54b0125011e24188d880733fdc390401591ca002400a809900721b0c366894b150e26a40f687c7137900e600a829f0156011c0228309061e00e400488dd18b61b9a055c0390012005400384850dc2230c67d855f1fee1c9201cc0090132097200ac0150132002438d804700864a8a00ac2210132002400a8039129d005604c8009002a02ac48988ed21a224ba055c2190132002421c88911fc602bc4788349206d005604c80090e36012402389010c0a18047c586a90d82181c3a184910156005447882c31211005600483690c860124021834d002a02bc44887250aaa157c2b0855b29822bc45fe40af8e9e1c12055c8ed10ce24c204cc003246d024e00387150cea0c2a01cc9e1058624d2001c007000600e402fc59d0b2e168c7dd405d80920114477836306d202644534039800615540a580090e36017c02e804700c2018c01c82531196160c27788d9214e224441e905711ca148c1ac87c30826198c45940398aaa052c0048161115e0d9c0fd88e5007242cc44c926d11b900e68f3872d113d000e003805f00ba000c0b58119034a16ec7dd400380121c6c001801386c6098a001c14b00121c6c02f805d0092011c021804500c2018c00988cb02c222bc049803906ea0b647e5833711b207ec7828e9f1cca3e8c76f85f111ca04b40018fc11e5219cc1854093800e017403185470a9214c45ef84ae8073012402180451efa3a3c7b68e4909ae11844618fe91175004e0a5800900be0174021806100c6146c1298013068a05dc0b78173066a3b147398f7d1c3639242b3855b17d5004e004801319f63b5c45f40138012001c01c88c310b223742da85a900261b0c7b288e51dc2316c90c40398012001c36684b92b46126c45d4013824208e2004c01309f2002400980070072277c02480470cf6180201cc00913ca004c00387430cf6266c00c8063007227548ac9595077100e630482c92b2a25aa004c00900261cec0038681008e010c13c8373015d004e01c80130a75005602380451d163be41708f328027024c05580132b76058409740138156001c252849b0dee00540098019085a058c5f9804700860dc413c40aba4f202aa0c7c54705d902ae04980ab0e6604be36d80af91ca237410588a681570ba400384a50126324437b805d0026006403185a50b2e15bc897812f0dee017400a8013003206d41ad80ab031e0af415b84c70d3e1cc405788e511ba082ea2a88ae825f001c2528013003201840318193077e091c8b895770c39048602f80630b3a04ba049c54f0a8a2b7c64886f7000e004c00c806100c6126c2528657077a10b4322861d169a426a01cc53b00ba001c0318093095e00e42a8854923a63244242805f19f61464090820b046a261c413896c846b01740038063095e10bc021807f090a3384a738e28841701244dc899d0bd625c2090c05f00c6146402480450db2421428285550962232c9b181210415024e648806100c65044049861d1d2601240238f0311b1024e00384950092010c4b380390caa3b442a9403980721c54472403999f6001c01c8485126e1b6439985551196024c105c8370b1d024e8b188be80733a4c7dd400986e21f846e9893e800f024c0248043001200e41288007046a1cd436d820b0fc211f44be891b28aa24f211ac04900860ae44c287e11ba625fc1b3893c800f024c004803904a2001ca58873705ba08d40248043008a01fc7488f731ede03041f88313091a39d440680e702561dfc08242dd80be) (q (ReplayFast.packedGroup 6 0x1ec6bf8d370e8a0b040738ce283eb04646cd81470fe21edc07987e90fea00bc01f8cf503e23664a458d571b4d07c63ee87f1007e33d401e804b0b960ffc5d581ef00b603346b58fef041a35443ad8d36825316dc28c40f3807e33d42e683f507ee0fbc6cf8d9b1b5636640a380df109212346328d511afe40ec69b403f807e03cc01f81f503e236542e6928309aa04a43fb90591b3213b46cf4129807e07d40568d0d01d207c46ca802f0ba2173c6cf84ed1b32010409441f59a3e07c46ca803f009617345dd81f51b3e4ffc90284fb09da13546d38d9907de175c67d87f503221e6c2d4804d1b3507d66cf81f51b36162c82341f5807e16346cf84fb1b4d07c66cf813d1b5e256c6d141c3871235fa079cbbb19c502063408dae807f00fc6cf40638ba2172c0e14055842a018a01fc055007e354417a90f6807f00fc65281f503e202046bf8d370dc2138c4e7408183ea07dc6bf944f1b5500fe103808105b217442e680f31aa2076c3d787b1007e0154671802b0b9e505c68680e90e8e01f465c94171a3e338c015813d0096551c011819125be36541408d9b01960fd43a5428188124baa103c08105b217442e680f31aa2076c3dc87db00aa173c26a84e909da369c6cc947307a2366c22b846119a64b445e4818c81030b642e885cd01e635440ed87b90fb632942e7820709aa13a427680811b4e36646d5947307a210346cd845708c216dc0488cd2840f0b642e885cd01e635440ed87b1007e0154671802b0b9e326c68680e902531d1c03e8cb9024706046d140f385ea0bf46bf8d9101e6347c0918c9b1a1a04f42e785cd06fa35ac6d780dd040e16e45d583371fd636646cd8e3719a5048e0798d1f05fa364417a8d7f00aa338c015804b0b9e173426a84ed1b3201040918d9507de0f3c3fa874b0172368c2d695ae8247101408e837d1ad50476103804481e70bf46c882f506fe35fa072c0cb0192366c6b58207066d02062e785cd09aa13b46cc83f3079d0156652846e809b032c82a404b8ba2173402a804b1a3e04c409a812d19c635fc67a808105b20bd46a892db009902060258d1f025a33d40988ce3026a35fc6cf8129194a0272025c08119c604ac67a8d9f009632940da8122809b17442e5804c8097012c6cf404d85820132025c04b19ea04ac671808182fa368a02bc179197101360e18d3680970b64026804b00aa17442e785cd00ae334c08e80e501ee03cc6868ce3010204cc3a38d7f0f620bd40ed8d50823b04a4652811c80af04a465280d100ae0476140936880af015c02a81290ba2173c2e680230036047407980b719c6115c0998d7f05ea0be46a881d90f721f6c1e68d9907fe2cc44ec44c5898a0062351c36704360d1c4fc467d8cb208fa033c6f100cd1496939949b02960d14193436d93ba25e4115927306da10840ac8c17003103b607680e90a4919962b8850526a90d761aa81b51736299c6e38a5d06aa296c1ae882f243e1ca21aeca5b1b8e1814aca835d029607ca30dc36316c91866530827b141518162ad8cfa8a7714ec517873b0c3514ee29d86fd229a22143ff86050aaa15e43324605945a3f2430c453b8a76288a0afc4bd02be000a29dc6a30a761bf48a688850ffe1abc5028fc90aaa199433e86048d5f578451646a399f619f639f861a8ce3166c3384673965203f40c846718b2a0192332ca25145e195e8f98a208c7f121c43588050b1d186e30d8879145d18162bd860516f918f62b18a1e8c3728b4926914d110a1ffc30cd5e11409181650f853b8aba46aa1d9c55f26fa1b1c8df853b076517ae1b38a2c8a4741e453b407f803e006c051807e86c30bbc002435da47e148c2098a348027004c1b0871719f50cd602e85448027004c9cd85eb00261cec2c586f5163a0cd41438c3521a90cd6b39873b06c21bd414390d5166e55a435e82ef0c1647a205dc0bb1cc10c2e96190fd21a9004e2f5858b06c2004c4af94d280270d7433e85eb06c2199437a895f239e004c12a8545023a12fc02e80a30669095614f81b5150a2b2417c82d0802719f4332830b053e0d848e7855712be1cb40da867b0e761bd4305825505aa12dc2c580a70146060412489cb00260bac02e86048027162c86194011eaa14040094255830e0952305d0f7030e12da302c5831eaa162c009ca7700263b6a2f5c6050e3617ac1b084b7014e0a1c92092ef0442162c33286f506ea09cc61a92452032401c0d8868725a2500435e91c30c2a06142fc91e9185a25240c0814918aa3d5453b8cd700263b32302ce4f1b7617ae33288e9061516965ae83af18864ae45b1457f98862d8a2abc31b039a00122a8cc431b2e07222a5c6f51596553c87b45458dc22b2a29dc2cd0b210c1e255830685872a941618ad28a57541402e45219cb2123484d4517854206d4a4d822b0df6196c5548287096e53ec8e78043008e4b4434f8f8304e9144626d86e7021a0c3c8f845078abe563c94890a682370f842b8850502361402282c57103cd13e63618c5b0dc5079e1f081e68623157c67d400380060c42277c00312b9129e001860a830b000c0c2428b80060a2a111c003044512860018920892f000c8c8406580060192019c0030065123e001848e8923000c65640e38006038a246c0031ca5120e00186188903000c5a7446580064302146c003051911660018f988857) (ReplayFast.packedGroup 6 0x18c00f80290b8a36cc23740639ec216a47b24057827a00a47648db3026a04c4799809d1ce1012e7b0805700c601ec0258457003e3d9c27685a91ea6118472392d11792065203dc04b08ae00a400f8f670102551c03d80231eb650cc22d8f528103129c2e0854710e21b6c9a5407b80ae00a402594170b520642031c0290096007c7b38f5b0b8a116c9c78f528097012c02b845700523b2400f8f6719f616347ad8f651ec210248e994170319012e7b08457003e3d9c6d984ed1ea6116c2308f5b1c8e1024048403f9b66032406180bd1e2a3864723803f0095016e2c68f5b1eca07747b040579b6611bc7b040299ec200a4028c5ad1ec900a6067805700523aac70c807d00a213b47a984d5003e3d9c22d805b1e9e0f2c3b6944280b704e4b1d405782323d6a028c1391b660954902401f80ae018c799805b1d563d842d084e90f9a39c4099913f1ea60104a0f8f5b003e01440678e18803f3ccc0ff82031e2a007c7b4405180a23cec7a740639b6606d408f405b8052015e7b080570b16517202bcf6128423aac02d8e711d92015c3da405b950a13a47b040578196030c05e8f5b1c324ec4723403d81de00f406592e68097012c32d92be80974afc1108db30e2500fe21e84470ec900ee0be8f64805305ac7b2401f864a3d82005cd9f0052016c671800b00f6347c00f8cb90186018c6cc803f19ea012c2c5859d033e369c3cd84d71f3900a602d800b00f6015c0148cd3003e00ec6ca8441177101ee02b802919a600ec6ca800b080632942db809080af002c0148cd300c6366401f8cf500b6338c2e785cd08ae11c46d384d707a21f6c3c8885a8053173c2e8803f19ea016c67180e7005200f400f8cb900f6015a031c03b1b2a002c9708da2803f016c671803f19ea007c3ed879110b6002c01d8d95297a366401f8cf509aa135c8098da6803f00ec6ca800b297a3664a32801f00c636ac1f9803f19ea173c2e683cf079a135c22b8da70b3a387a031c00b00763654a3f823301b6016c671803f19ea4b0469b8afb0ba2172c5a094d11aa227446bf405b9b3e050c05c800b801600a6015802900b6338a02cc6dd0a29002e6cd80811a3e032c01d8d95007e33d402585cf00c6369c2c6800b19c6039c0cf879b0f3a1e843fa87870f4e1fec72593b71b32135402c400b81ae002a031cd9f00c616546d140638016367c6d1817119c6143c6cf8d9b007e33d426a84e501aa366202cc399235a512422b842f261e122c02c8dab25c6018a005cd0d001601f465c80d90efa1e540408d1f007e33d46cd803b1b2a367c202862f0d26368c22481872892338c6cc808d07e2035426580bf09ae204c6d3907b1ff6165428f918902aa35fc1bf869481b3020468f803f19ea03bc6cd80cb1b3e012c3ce8789276e135497f400b8102347c01f8cf501de00f42e885cf0e8e002c3ce87890f32242c0408d1f007e33d40778d9b009618bc3498631009a05440a990ad0fb2147a040c03b1b2a367c2028d9b007e33d401e804b0ba2173c0a380d91a1a03bc0918cb90052031c03e87470e8a1d8c0408cd301a2005c0f7875707e25104a5f8d98810300fc67a80ef0101036601d8d951b3e101401f8cf501b2135497b85ad0b42369c26b8d9907f651248d6865f02ce55ca06cc03f19ea00ec6ca816519c6039c0158d9b007a17442e7885b0f121d1c0b580d51b320feca24865f02ce32e4ab9807b2932334a06ac5cf0b9a417a040c0c10076365401f8cf5007a012c2e885cf0e8e02043c4845708ba04446cc84d5235902062e885cf180d00ee01d8d9e80af1d1c3b8403b8076366c20480571a3e051c094406380c634da02bc03b1b36015c2d48da280af00ec6cd840900ae461c6bf40578076366c1c480811ad500ee01d85cf0b960fd41d88da3086232e402b81751a19015e01d85cf0b960fd41d8805719c6368c2188cb90302347c06580bf17ae143a05fc03f19ea032c2e785cd09aa1f1486f8d990b1a13946d340578076173c2e5814300ae36ac1fb83b1017202fa02bc0571b3607746d140b992c636ba02bc5cb0b9e00ec02b80b9076102fe6cd80b98862016e65c81871b45015e0a185d10b9601641fa83ef1b3636640498d6b00b6347c07980df0f6231943d38d37038208ec02b405b8286024c6b5805b19a637cc0e1405b8286024c6b5840d007e33d402d83091bc635fc05f8d5080b717442e680db1972016c6a885d903b1016e06d8cb9007e33d4025849f0bf652bc1f4802509aa504c16c8af7022900ee3f887e90fba1edc3b7878500760fb402c83f507ee367c6cd8dab04d2338c02d80d501b6334c8398cb880b700fc67a85d10b9a050c1848de31afe2efc6a8403b8172347c3f48787007e33d46cf82f919c6050c01d80c9019603940fa8d6b1b36354468680e3171235fa01dc2f919c600bc3ee803f19ea00f4025805b007635ac0ff81f91afe0b0469b403b807e33d401e804b0fba00bc02d81ef1b3e0be467181430f760cdc6cd803b19a62a2c2068dab1946081a01dcd9f05f2338c0a187ed0ece1fa43fa802f05fa36640f880d9007632e217ec5cf0b9a11741e642f98fba1e14134c03f120a33d2103c2691aa107d6061816d1971035e0b88da28173367c3f887b701e61f743f4802f007e33d401e804b0ba2173c0fa80b901ba034406b805b1ad6334c65c81ff03f2))))) (q (q (q (ReplayFast.packedGroup 6 0x72038c17123b1007686b8743029201b443d86750d020a840da86fb06ae279c331861714ee0074aaf8fbf095e115c3758f251c4e3d7c11e80ba803b435c036874313ce05141508681029221ec1ab86fb036a198c30b818d14ee0b5410786750cf601d4038849f003a53348e3809d1e4a3ddc1c08eda80eb0c7410786750cf6435c15086fb00ea070411784032999051633a867b21ae0a840da85bb0e861c640be830b05a104ee2c1849b0b1103f60e88aa0812b030c9a5406d854245d40364077854206d4167885f027501b604a80fd012a01dc150822b068201b40a2895101ea145a0a2d3a7063d025603b865b054208ac1a0806d0df61a0457f94fd239e2f8c0e6804701b605b400b85451f7e0b4203bc2a104560d04815806d029206d437d8077095a127c25480950cea2bfc3a187190a6216141cf885d0a0212fc17d909e812b05241158077095a12a49ba82a10682023e0b0814480ef01b4150807701fa025404782cf1542554410b9562811f01dc07e809502920a84115834100da427c047937505420d040a481b5020232c413a81d902c2061207ed375054208ac1a0806d029206d437d8545129a05040c281c501f906162328121028b154c7dd41418df61514150834120560d8409dc1b901fb057402e40958df608ac35c82a1068201b40a4909f0c8a023c7c681ef01fa2a8203bc6fb045619d434082a1068240ac036826f00ea04840f7827480eb19d404a8aff0cf606d43a1871916ae01dc24c801703de01d421581c5030901de29884af10ba0e6c03b8171004a533416a40b780ca41c2039c16500e6260a03ac0f5054a01ce10782d080db08ac1508341016e01cc0a486fb29362a8407e810b028201b403a82d1028a04ec04782750d72119c1438501281621a40cb408fa98a023ca2c8500828341949098bc90cfe09d207ed49b05420d0481581b50df6099c0d89007192a1b740e880fd0a2d02de0368075054206d437d86810cea07c40a081c105aa07dc1158341012a02dc13a81b1200e017491241f7854207c40a082d500da01d40e086750cf61a04929900704561bec235827483eb1bec13c8231003107c6085895083bb47640b882d4836704d48ec401d804a00740d9842d15fd052615081dd05a2052416a820f05d907760a182ed054207bc0a181dd081208ac13a91d91792126c28c41ef8412081416741dd866e076610987d683870b4416a820f0601070618d831d002d067e90a83b523ed061e7fa85c319f506065ad85d282eb06ec16a415f851a54b20aac5cd0cd21b2c194881082a74d1c2b68089884a1be42a1865f270243cc84c91550926114404480ff076e1acc114826282a308b441f8276827b42941ba41398866296a09ac17110f504c60888a44825b307418f412b8cb21014206913882531bdc322412387422a7a08ac54f0e821c52088ca370aca28e2029ca6700a6291207cc1610b121cd45c9912d067103ce2e380c30b89006e00d80210dc2177202cc059200e4ca2073c25501f1039650189f70aca27d2071c6cd097230e443f87010c3e188c8cf40d98dc2018206bc5431821033e39f908a81931cfc5d040c38ce2309c06480c30a9e2a7a064c0d5018616642cd80cf0192151c2a6855501ae28d48a6887f20f621ca06bd1f317822eb45e7910d0d0a2fa44178889147a360c5bb40d58b3616642b88032819f0ba401940c98a8e030c2cd859900660ba454040c38a8e15342cd85990aaa030c06480330ae2033c448874f0dfe453451e833f16dd033e53e8d8d1495032641280c3818615c42cd85990066153c53980c9018615c42cd85990066153c2cb86710aaa12e487d8831105e42cc44b9269205e55bc5a88a2e8193030c2b8859b0b3200cc2a7854d1485030e2a7860f0a9a155405fc0bf146628d431b8a40817f47cca7c40bd953a2f8453e40b985862ab204fd337073a1a2a04ec1b505d643da049c4c30749024606d8312811b1b3c4b9408b8df2057a043c52311ad020637c827e80ff0d245a8402f89d600ba03dc35b00fd018e04a808a80b71cfc5554057855e17d2028c1e726a901363788e968097137c7154041864a024c2de403fab8a0cd201dc12d007900a6043844c803f3d8400f8e8b005239c4095803b0b160104764803f17e10106028803b8a1e135400f8e8b005226cc738402980763d8401480410b2a3d92020ccfb1eca143c764801f1d1605c475580ef0052050c04f8f530aaa04b426a904b0f121e340c38e110f2a1fe470c807d10464f6c96a8151085e194c28d821b0aa6400cac98f4f07964164481903d107500a67648f6700b600a2017c3ff00b2524a014cf61005213547b3801f1d16135c7a98143271900a600f8e8b1d9200fc86f8eab02e23d9200fc04d00523b2400f8f67005e16347ad8f651ec204f4140402f9ec24e3c0148ec9007e3d840258f5300f63d6c1f8802f00ae1e8a017cf5307e201040148ec9007e04f4026804b0a2a51442068f4f1ed200bc1ca806328c204d479982f51df217c48e04063840607dc031407b9ec204f402694ce80c73ccc17a8ef8807f032c01f8f5a809b3d8409e804d00523b2400f8f6700c616349ea8f5a80c733ec026c0291d9201ec7388131003e018c2e284ed1ea63d6c2c584d507e2012c0148ec9003e3d9c026930f0f3610bc3fa9475287a3d3c1c9957e80f7) (ReplayFast.packedGroup 6 0x12e40268777187204dc26c84db009e2e2c4c6819b033a21b408741b39fca0caa0c2cee316b60dfc3bb4137903e208482b8893108a18ac01a410f8536563c373810f026e1e320c0cb050f8e2de20b9c52f05c105be52989ff14821a8c516416d8a7628720b4c7c719ad055e0b98238812715e40494149912e3ba2033c5cd0cd6019a0a2c5cd0cd235c209dc6070c120b9209ac6ef1fa648043af412d822a33ea090c2c523f6187207eca1f1642282207cc60726d901062e185bd217a44dc0a3804081ef004c50140f5a0ce27f206fc1ad0e7e299a05ed49b13d90046008835c81430a7c73b8fcb03d6028407d401b80361664000401b81be006c07a80bd0b56000205ec0010a8e153c2d98065017a151c2a680f7146a2b0c52c8fcd229103de2a780f70b92313207bc4b50b5e153407b8a3705be453444287f324d2288c1b380fd187658c453640f79fb62b0a07ac01b0a8e153c2a680df14b600042d785ab017a29a4792813114fa28ec8d78607080229e205ec1231e49006e00080bd0936153c06f8547223615342d985ab00ca046c00d8f2501ea2b0c07b80f901fa29048378a9481fb1b0c93480fd2b22042e50e906f145503f6361862d0c3e19a437f8a61147e28ac44284b50c420d243f9829107160c3cb188303151a06ec09787c113fa41bc4f740f98e3a0d9c38f80f90b9a318207cc36706c649a44568a211152287425a914d0c9e104ca478887110a20448718219035e020c078827304ee421c0f280b50726006207bca9b152e03dc1b39269145d03de5328a4303562a4432a86870c0e3fcc94c8423078611ec213825e81eb16cc2d580650236151c2a7854d187a29fc4468a3914f6193c33480f6817b037c00085ab1e4a16cc2d580650b5e153c2a3911b0a9a038407a8c3d017a292c51c86c30cda193c07bd3cf24d2289207acac30ace291c51984b5291e104c8a688850fe6221c0a5864f24e6287c0aa8a51187658c452740e194fe2e9454f40df8e7e000205bc7c9291d02b62b18bad14c5025e3e380448117104c25a83270e02052c443888510021fcc21a8b73099901662348852808b0164022856b097a151cae588411fba082ca4a934f2a160dd431c864301be03e4285850d0b6e12b4090808b2ac6200c46d84830589022e33f8fef041a17fc35581b880b301142dd85b5016e44942d78fe90ad6542c07a8681097a4d3c07b82510e7e572c1ba81de808b15ac0228059011613bc9ff85ab02ad022e2b580ad0b66055a02cc0450ad6037c0704045808a0ba4ae58374808b0164a53854701fa4d3c2b5950b20e2025c0b2808b0c8612f413b953f051201142859553036d0116022850281fb15ac02c84bd191602ae06894990a81022e8fe820f02d20f6202cc0590ad613bc18082170a1a5544045956b20e1022e2b584ef0b561a2a02cc5470ad613bc286850b20e23fa49a7950b0c86025c055816f01160164a9f40ab812e190ca858fe901560b4c5cb953e81f315aca858fe9097a537c28094a30b7903d62b584bd29be1404a5184ee81c3151c0ab40df815a4ffc25340bb81520d6cab0812c81271b64a85808a811f0a8ca8281c7059e0824550407986a6059403ac2a1103901ce34394c3203e3e32038c08714f50136361855b009a12d4771829118720c3c16888132b7101b685a8bda800f1b0c2ad84b5182a3b8c61c878f000e0dfc0c04053829607ea025c34302e60cf2017c66f0c8900761a082ad0c7607d200bc01d002e42c4150800d1cb20d0434581b50df600bc1688c9d00e900be0a194d3028605c428a84df0b85007600680170d1219641508e5906824dd4079808e802f007415080710096003415081b50df6005c01784df0dd100be00b850f0095005e91a815d0542012c37d81b5001a170c26f801d246a03d400b8025005e01e4263402f803a012c15086fb036a00342e184df246a005c012822b205609ac0a1869f0672014c01782dd08fa1622029c143289a44da00bc2a1045640ac37d81b509be03d400c80170852011c02183390b11005e150800d03b208ac815826b0df606d426f88b702862d646438d79002e2eac15b911708fa024c354858910c203e432d80fc80973eec00e82a100e10076150917505424764a909375001a1bec19d804b01e600747dd852d0b0a206c779401d801a0074025c2a105a20764180806d0df606d415081d905a201cc25e800d04d6012c26f948705b2014c46b82ab1d45014e15082d105de01b437d81b503b201cc25e84bf09821aa4006826b0096138426f833b06c60c3c285800d0542076437d815d057210b41dc825f16b2180c734805314a629449498a4e80db0a8416881d900da01d6a4d830080e70bac180406d801a03cc74d801d9baa03cc67d400d85421bec0a4806d21ae00749ba807300ea19e407081d904562fcc1a080bb05a2037c25581c1094e003409d40df90f614c421d8552817704d4085812080eb01cc00e8149003e00041c38edc80e70074150807509560f140ec80730682426c290821080eb037c991900903e1007686b806d003a168c3a180110b0500760a286810292007403a80bb1d7a0e1c79840bb82921a040a2801d00ea3c247858eb480eb01d478983851d6d01d61c183891d8500760a2801d0b5e435c24d814926f601b443886811e523d741c38ede803b435c0a482a10366)) (q (ReplayFast.packedGroup 6 0xdc402540579eae0b2c32c84a50896018c20e8ba10512540c9a2805701e605fc0bc91fd07cd015e5d08659094a112c02b8f570596018c14482b913c6540c9b6934502560264145814300ce099c39889ab27660dc422586410c0e06d42aa86730bda0ad425880fd1d2a01ae5158b1f1429019e39a90bb2a7e1a6c2fc85ed2765015e7ab82cb00ad018e5d08289057249342c4405797420a242c482b8807b151caef401d800a29fc5408a251576283a009c15d2305004624d873f205d003e54f8005980a00140098115001e004456c89e715ae007456e835f009a2b32008c11519f60044190803d003a003c00986f506ce1ca441780572b2a28d405c961d0962151202bc03d003a00441b38b5b2b2a0d7c0874011807a0074007801300222acc1af804d1559004600e803d00220d6400780132b2a013455e925b16b500f6007801313ce27da00ec0f7001f00740078c0514cd003e00e9595146a279c00e835d007a296c510821b068e0d9c0078b0f0d2e06ca01ec01d022a297200ed595022a408c00e800513ce019c53489e7144a00f41af90030e76302c03689e70dea056c02b8bdd0c1a2c5c5ec888d20ce151444984b10665015e01e835f20061cec605806d0cba279c37a805700d61b842a284bf033a01d4640866b00c6304a03ac9e70dea1a8c3348063181901ae4f384ff0cd22d2202bc21b007a0d7c801873b181601b432e81b513ce015c27f863516922d7c3919067102621b4448821d1fc61a5c19540578ca60d1c10d835f0cba06d437a86e10a8a12fc35f819d037601ac12087bd0fe6015a035c6e10ca60d7c1a3800b04361bcc37a827d045a0544558864505de103c035854a80db19744f386f517b62e7c6418c7d068e1a8c3348c0f256a2d2c3708545097e06da01ecc0513ce1bd403a821b068e00f4258868f0d2e151427f8635168e01b4351934306562c9c3f590b320c62264303906724a62d2463e4075973e2dbc5ce8ba30a7e310c164846d16f500f61af89e704360d1c005803d09fe18d45a3806d0d462c9c4518b4b03560b244868b48807b00f44f38a3913ce29e48a88c432af1019e002801d022a408c4f38a7d13ce29a41af81b52bfa413c15089e72b6e49ec91b836302b205740b8848112520c3c0e18a8113ce21d48db8555131619a428083e114f5007603395b70039019e0968c05003a01d4002807714ea01d400e812d00ee0a7c602835f0162086c1a380671b2e12d4209851f10561fcc41687bf0ca6527c86c90a30862040c0ba8244826f1b143734067868e0d7c00f81b5209e1c2c10d865300ce1bd42a284c1097e295c54e80630aa2097c54940b180ea00740968c05146201de0da84b50dea2d6c2ad961d06c60d9c41780a10291015e43e854a803b301403a812d026e12d400289e7022a00740c2886f20ae29dc87d401d80ea04b409b819b00ee1aac36080b106aa37240dc8057037a00742bf8a12803b53bc25a95e1257221bc1d383af20ae3084aad8423029600720decc9919e606ec0ee41b9953a0d5425a83331056324caad40b180ea04b409b8dba80ef01d40968137033612d437880b1192e2a4c67981bb00ee06e42d28bb516ce1b4c1498fff220901de0da835505421f44024807700c102c603a812d026e02c46dd41b98baa327a0dbc063033b000c2608252833701d40968137033630146dd419b800a48dcafe8dc9029605c4aad86c9105606ec3ff8cf3030a1b740588c631931061663595e1168504de38d8b5b24b6335a058c65d016103661b38a1c80eb01d408a8bc506be0364087c04d148103661af81b501b22e6c5bb40d986be0d1c00f873b148901d60f98115178a537425a814b06b208ac815836316ca291202fc2a1036a05f40b580d900e9013e030805f0296186a002c1b506be2e6c02780051539013eaca812d000a013c0da835f021e454c41587f310421ffc03e8b9b14cd01f6363807c821f00146028a4480fb5784313404fab2a21e402789e70e762f7463d8c8306be1b1c0c28a5b17461bcc087404f8d7613544f38115009e449c8cc9003281e143c0c4818b03063ac473d8e29231e01f4873404f8e76279c540403d93ce29f2002c0050d76197409686cd0abe1c6c26a89e7022a0d7caca81d50a1e00f40278aa71072164416685831ebd013e2af89e706ba296c25c90fb082604dc417919f2566225c3948669078614dc1b38b07145500f600284d52b2a07541af86bb025a279c01e8a7d09661b342af8c39026e2d6c513881321220d9c1b4938b0cd2134c6df83a7186100f600989e7009d001609684d50026279caca81d5000a066c01e804f86ba296c5698b8d0972013a01ec115036a0d7c82784d50a1e56540ea86cd0abe1bbc00989e7096607248b091510ec2335457489bb10261fcc14881bb037a3f4c407883905aa14dc392920b1ffa00242c8858f02e20fcc1bd803d1d51066e547800586be1354aca81d50026066c00289fa83371b342af86ef13ce043c52d84b921f61ddc61c882f10da4dbc394410f896645843b08cd5102e0a44087418586be004415084b322c2335440b810f837621dc8f182ce800b1b3426a959503aa279c00280110966061453c404f868e003a002c4d52b2a0754329835f0abe279c9be8a13009e2e741b3821b15da0d1c43a8271061e0e243df95ed0009013e2af937d0d9a) (q (ReplayFast.packedGroup 6 0x2e0200dd14d110a1ffc3f9864f003641ac3618fd905c9006e540801b171d02763279255150247cc5c740918aae068c16b929d05de0bcc048858910e237fc143809d0cb606a2048d50512be155c1e280a30b4e0242051c50b166a028c25b417982f20d240ba92bd143a042c000830f031606d41a286ed229a22143f987ff1442070c5408bb5096a47ccaa48555173206945159185249645ec5d841c38692042c0de8175257a2874327914d144222143ff817900020c3c8358a2b03862e7caa48283121a2e420e1c30f02ea06d41a28727214215540d28a710506181c24d9652834b41941f0811b03ce139c42f4179869205d495e8a1d0376073c8a68887108e02de51092771451006e25a80b68003000400d8175068a196c0bc8ec10b621a220bcc28702e9000600d800102f2064e79b8ee0800300041c18f4082f3062c00d81bd069a3dfc1ba826b0326069200dc345031605d40e1838300360e140de81c506ea0a1c25b90f702f23ae20e2cecb0b723dd200dc2870035070e1a281bd02ea062c0e180c30b5616bc2d9860b09dd070e1a28f3906ea0a1c25b90f71e1a05e475f41a5834a399a0dec34906ee0d8c0ba818b068a335c11081bd050e48ec83e9545143a28ac82e81bb183e28a20dec5eb176906963c18e2c821705d40c5834502160dec1bc81bd025a00040968cd7050a257c3e381a5231d06f61b1817503160d1466b952907760b5a085c10b069228b20c0c6491715042e1a4810b1441058e14f86c3110a04ec6e2410b8316042c0ba8349068a058c5d891d5110a1fcc3ff884f16220a7c3e380ab1731058e90a80af0c0e184c50e8a2b0c9e1b149af410b82ea0d240b19215015e184c0854163830205d432d8349037a11cc04b8a1d172a4a1c0b18b7e837b1b0c1a490230766316c5ca86e70f8e2c320c0c6c302ea0d241a28649037a408c37f83b3109e495462d88850ac21b9c0c08af5056228720dec64908e6287410f81ab24aa181c2aa820b05ca023a0c6d14d235e22140f489fa83170d341a489ed069236940b64189832e2b1c0c641779dba3ebc7dd81770312062c7588e7b1c5206f423c8822837b10bca248ece832705e40bf90f681c71594071418f8c12141a02bc49b00ad047e14f86f7036a1ce47bc811f0619059e888918b1cbd02ae9428db52a91026639f818e80df1bdc39f806f249a1cdc2aa856f29ba30fc04c82a901fa06748958b2b175d026639f924d0e6e19c47bf408b86a6005a037c73f1cf101063618885112646f43804029808200a45408547008200a45409347148a15ac25e8a570116142c9a790712a9a2b0c2e180ab02ce026455a40418116299c286857103ce2a640c98ac3153a3fa454084b50ae2170c020806f056e12845228b2d1525064e54e857103ce2a64362808b001e143428585ab02be280c43386070c120f6a014c02914ce12d4007854d148a453444287f309960ebc549850d0a16195424b402994ae299c26a80290aaa13a42cf90af13663a82014ca570116142c0c98ac30b863ecc7e1845f1cce00a458c419394ae299c25a800f148a47cc8a688850fe6132c1d38ac31f663b4c22f92d11ccd022e2ce808b012e2a02045c5b70b5216d40078a672a36291432785b70b521214045914d291e0d14443814b0326200404d95d8837304b400f40e981d2223ca0441b786a60972070c2bb2a55000e37c84c50005001600280e08247001409141b3800a447a0cec005057d066e002860e832b001412c4185800a3bd20bac00511f905c600288c682a300148634149800a44720a1c00511c504fe00288de825b00143a1412b800a29ca090c00514a904560028a18821f001454d40fb800a29fa07bc00514c903ce0028a2e81b7001454b40d7800a154a068c005148502e60028a0081630014548409d844209d41778374808f00141ad80b1038e196c14f80b90df608948ef800d06821a9c3a18047217a005c09f809c817300141ad80b1039e196c14f87430172034487b8a8503c20a1c9cd902f01ae102c09040d78d4a09bc17f40d1800a02c43a1835b063a024625b939b012240ba05cc00501621d0c1ad865b0dbe02e418e80d1051a18541fe868281a3001405c87430cb61a248b681c101b612da05cc29f21ee2a14acb40b186b61ab41b980fb0db61ce41b786f7036a257c5649027058202c412680a70492500446740b18cb606d40588197031a14a44e040b1839e4c8c85b81a501a2530c69a908d08fa14d42c08529032902666228e6680eb1b6cadd406d81ae13da031c0050e7e018c03680750e661b6c15f406381920ba4058806314b228d40798099017103ce2aa856f2292296a05cca210e7e1ccc36d94551415018e05880b90132018a05cc0c905d21cfc2aa856f018602e451b91f314d102e63638fbb0b3a1a2c323868880c702c406482e90e7e1ccc34d86db212a01dc03140b181920ba439f8a7114c629048a68885016247143998099152a1b6c51695870526285a058c5550ade452453e40998e7e423a03bd14d110a1ffc3f98a3b235e457caee8607074e321c50940758e7e423c036c00505d229cc53280c914861cfc2aa856f018629fc7dd91a5058e42c42ce91f51521019e39f8575211d018e6008a3480af199483283e10ae231ca025c0571eae0b2c252806317420a2415c89e3268a162484a865906d6) (ReplayFast.packedGroup 6 0x186202fc2d90d86419c81f834f0c32187c3158524809b222c381404b8e7e4db430382e900023e1c1d3804a802727cc02689f50036280c009800100c2017c4f78c690e123d1c67d888513e21cfc3ff868d13fe57744f540618036280c009804d13ea12e40008bef13f61c04443888510fe211c3f988210ffe41ecb0389ff0d8e0eb48af92852bba55244918167075627ac09980eb2b8e031202fc65f13fe01344fa80010e060176442804f836a2a9a026c01b1406004c000804d0c4627fc381888510fe1ffc83d95e113d627ccae38fd4809b006c501801300020ba467d8701110a1ffc4ff89f315ca57844f8952f13d500c683d910c80370004018804d13de193c027801b13ee416c20989f10e02017c030887f13fa3f4c36590672b2211fc4f6852513e5006e018871b003601e2027c04d13de00c402e89f120b6013c4fb8079812e33ea02ec0310e3601744fb801b097a3f7467d405d80ba27ec018860500f2015c4fe407980024444443804d13de193c365866919ce05149e78363043248cc4f6404d8062000402689f129fe27dc03c85550c0a488c8aa89fd078602244fd9111110e214478b89fe811300c402689f129fe27dc03c8605244627f433486cb0cbe564411f89ec80f300c402689f129fe27dc02e806113fa1b2c8e689f280c3596c018405f8cd2596c4fe405d806200045f789fb2222017443f86691fa627f429b907913d501360188001009e33ec9a3804c80bb0004a7689fe809f1c6c000801b009b1f8c4fb403193ea013401889f6809b01344f7871b0036152467d82bd13da013c2aa829d2c1a02240a5903913f5013e38d801b19f60af44f68367009a27bc2a4841f13ea00040fd9083029622443a7915b0cbe08e2026c9f513e61b3438d800121421c244fb928710fe006c4f88ffb19f62ffc2b6854713da58341b3959102960cba018d0a113e5006e501801b13d61c1c01889ec8037280c00d89ef009a525c2aa857713e200048be89fe809b280c00089f50abe01344fe9581214d013650189f50abe000436f89ff00822e9c4f9401b940627fc00d87c713e9006e36180010c9e1c04444875110fe3f4c44287ff0abe57cc9b79082802700044fb8013003627d400b86a1096227cc38188850fe6132c1d389ff009a06344f7404d883e15242c5850f1eba19640ab8e80802f1ab400b401b9c8a005e00d89eb29ba00044f68017097a32244f7870910fe3fecad2814b12ed006e2bc801793d653744f689f52c9227ca009ccfb210215bc39f80991f92052c59789eb21e6004c55e8015a8aa2872009cfc913d60004327853b0eaa5692000c34d0036004c4fb8001002a004c1a694dd14050056009834d002a005c8dc804e802f1b0c4ff40158002005c0ac871b0026005400d834d06920d14026805d017a0a84a9089eb08fe24a429b80f50aaa03941f085050a01017600b814b11222f34027c013069a27ca026c013069a27c200bd2370001004e009809d00020abc11286fb068a023c02640138026005c00096232282052c05f85671466523c52340138002027415782250df60d140478013009b010c5684013800247441b1801b0542004c1a2809d011e588c19f8017009a01743e886dd20d629ea026c00123a20d8c00d9623067e027400b871b110621c4914401780020d14a4d8091002e05445334017809e000200ac001068a0d3400d80150122017c026812d0df60a848a091d10026018406b90bf00f2005a026cab715722af4560804d1469017e048812d002a006c000805f00c248da02fc34d0036017c000809124f60c3c1b1808b19f62644501408b8c9e2a045718ae90d86199c92a906f18b62b1424e964315cd017e02f800100360054048812d2282018415080131b06474437d834d01ae296c85f80791f7e0f048b3832c80f306d417582ef0a55017e000801b002a0244096914100c2052c8e881b50df6017c17584b11b7101865de80d702ca064a02fc001012204b4027d141002f01e404540158002588c00094dd002a04b400d8001068a005c02f920314ee160c7de401599f6000437d801b025a42fc051854509621b8415081b5069a0d1400a8ae9009e2c0200ac12d00020a840da801b0df60d341a290bf09aa028c16c86e10a8a08d40a08061097e13040dd815d0032069c0e581b113f600547838c470c2218240ed87b90fb641647d284f11f86206c46b40a3868a48dc03c8016813b0d14a4d800081235374000401b8e0e00060c583491462000467d83490216006c2ad8a248037000467d81bd02ea0d24048801b13221c9c50e8b8d015e060492a40918692062c518401b800233ec1a481bd02162e7c43a8385239100060de810b02ea062c1a4800102f2006c05d8a1d229a027443f81a91fa602445408f0f089e2c22048c091226a2c12048c5671461006e1a28349031605d408581bd000205e414f895f0036153450e914d110e211c04e8091034605f40cf82d5037602da04ec64f013a028a048c10b0692062c1a28175037a00040bc801b0a9a28748a6887f1fa606a40488a8116f61b0c628409190fe41ec44287f3110e2004327829f012241ac0b18567145659045bf4091971e12d4aad87df02962b6c5d8401b861e02440708a1d003606940d4cb9f176a159c5c040e18aae257c05481bf01c235820d2c64f0036028e5cf8b8d175a)))) (q (q (ReplayFast.packedGroup 6 0x196c10c8287205e30fc1379107027a2a5202ec66d021e572c538825b22f10126000810e807f043c0008075142e5374516806f06c65474538810f2bde298a01bc03719f600fc07d80490aaa0174095858100c20b6408786c706e601f4217849501ee01fc14b9549061e0dfc03c407d806e01740958cfb021e00fc07d80d122a620ac3f988210ffe01f407b407f806e0184024805d025633ec08786c705b200fc2c084570aaa03ec09f814301ee143c14b95491ee20c3c4798079a3e204349304061a9ba067202ec10f29ba067401b804919f615f4003803f01f61bdc1b980f712d220ac3ff81b509e60284187813701b50126a6e805c807f11d401f84f7033a1b6c35684c3000708a41168002807f012401f812a80930124003857b00bb3f240ce4049806e33ec08780d1090e157407b819d0b1e18fc36d8839174e036a01fce45033900de037803706e203ca01bc321007e0672003c049000e537452b4007806e0484003803719f6292402e8a570b0e143c096825680bb5374024c1210002291c381888510421fcc0248a570dee06d407e82d906e63f24050855514a2017452492850da20c8a02ec6f7036a0dcc0508a511f9215540908e4509e6292c529830f0d8a45fa024ca1f06ce04840008037000e1c0c5248c1910fe1b343b5403f8e7e493201bca4714a6048401b84a5146600fc0308a48807f0484174802d14ad00de0908001148e294c01f8a57035a0ba452486c7009200dc519914f0c0e033a024ca5705d2292452381ad14a6048403680752b7628cc34d8076807f00fc523812114a600b45248fdb14961be4024867700ba28cc27b841f04322ecc039c27d0002026c12380130ca25634382405d824246bc8a6805d149d01265298a470d8604840168a491fb6292c02486070a1213dc5198061a35e4534527805f910a1954027403f94a6018c52b86c30092181c345806314ae0484529802d14923f6c525858b007e151c36181211fb6292c024860721da22e445a84f7146645347918fab110a080472a80cd0ffe43c418b954880930484000914e807f018c52b812114a600b45248fdb14961b0c2d5859f007e181c51d8867146647b44f8403f824200b45298a491fb6292ca8594331af20004ab5853d0a72455c35086a90bfa29440b38a4f0caa01cc2f4403789aa048452591490aaa21c439994dd0db603f2016c007005a011401b803f009202445234049800e00b40228037007e000438187e310fe282483d8fd3122a0da4367903f143e18ac92b9540807f00046198a0f14961b3c336808d157646c44fb807f144900de003802d008a000401f80372b02021a01bc03f005a000401b80491416560469f40498d961734000871b0dde12d4381888510fe438c7e9829120ce34fc1b18cd704560d0c0a5948f0cfa281a01fc057000d00de0168001142a298455d8a2b0cfa15cc51f402d807e001c08d8049000200dc38188870f7e115c016849b152a1b0c030805f06ce5644316861f036a37c400d96030c0e13e2030c11b0cfa018201fc037000200fc03c87e314a101e601b80912c8200b202fca2b0236287a024c007006e000437785cd0d9602240248a21096a1c0c443888510fe21448718fd30522419c1b1805f143a288425a86cb0b9a1bbc0008703110a438ca4780f1110e193c0a28083035e1fcc45488ad210e0ea4265405f8ae21b849bf915501660f0c1ea85f703a6070418240498002022c33485cd006e0004377836300921c24209864f10fe215410c923280930a9c92e801b0e0a21fc83d95d508ae00b401b86550cfa25fc36a8a34807f000401b87e30bde146c0479273029601e2016c007007e00b40448098805b00fc1b3800119ce00b201fc05f0092287a016c007005a046c02f809d14c100b60009111110e211c324803705b2001c5238a510092287c127814f029a07ac97886071086178483183ab037628cc016854d1abe00fc05284212319027601b80010e0621fc7e9836720ce001c08d8ffb16a2155444287f3096a2ea4b188a3e8133293c08d8a8c812300043f1408f80021f8c50f8a5101131b2c3144049800200dc044911110fe3f4c13d8048811300043f18a4e80bf001c000811b011228a402f87028113001c08d800122221924443887f108e21447e980891456126c516813b0bbe1d2420d8a888113001c08d80012222017e43f8fd30093017c1b182a70dc206d4024923280bf00dc28d805f20ce2a5201bc0892c2a289418c80070002023c525811b14f619a4673803714f237c44fb408f811258545128a7d0cda1b0cac84089812e001a03fc64f003b588c51c40078e36007403f805110fe3f4c00382d90112023c038925b20cd023e853834e811333ec00e805110fe41ec003855b2baa4122003ccfb00fe007402888850ffe001c50795e114f9001e028887f1fa6156c85385370c3222844528007142d021e53d8d3f141d01fe00e923702c20072028c0010e05007600e808f1121007667d80010e360144044801d010e41e4381887f1ff601fc51287e3143d007638d8cd7161e0072028ccfb0e3605a400090672c7e014450f8abb0f8e2822028c4bd0aee014421c87c71429023e0008d5481130224000831914f6022e8348702811300042ad8d5503da224477440798e0621fc83d8a4714965504089840f13ba28ca030c2d9232e) (q (ReplayFast.packedGroup 6 0x63c0588079801e00141b391e700260d6c14f9611025e257c147819e80ef00dc03b82bd02c204b42878eb080ef04ac01f80771122415c00280fb0a4e104c02280d080ef04ac01b800f0246157c15e8cfa807f003c002802f01e601dc853803e80ef003c0959045000e00dc091855f17fe33ea017c02f001e2d4c087402f801e04ac8228007000a00dc2b281230abe1be42128cfb06ce419c00a806901b60f7436f92f1000600ba022c659047e0db2002c00f022a1b3c01b8369033a03dc022812b000a034403b80fb0246380a03bc077057a067203bc115033a03dc022812b000a01fc06840058cb2001444987ff2bba043a022c19d022a011432c800511261ffcaf0810e808b03dc03c80b1022a003c1b480d10102011408780fb035601dc0cd408181a2067407b811500ff003c1b48cfb16b61c1c07d40798caa01e203ec8c1000d01e608a810f033a578c002c00f06d2469c419866d000e25fc2128149006e003c1b4883320ce048c002807780ae036a037c6f711390106000804080db06d405040618002339a02fc161036d017600081b88097012c0874059a2d640d4422400f806e003a009c01301710126025802b002a146c8a6887f1fa60164003804900aa2c4a02cc015229a21fc83d802b1dc2162c24d85c31f6615542b880cb211247cc8a490fb21be12ec7508107150a39f202ac555030e170424d802910e100ae7dd802b0b6e1a2c30390bd0b4242c40a380550002007c0bf918d14820164433815f0025016636086c32696291202ac02b085e01647dd81470b6e1a2c0bf8ed30346120c04f402b8332005413e8001003e05ec02a805d0e12104c73e887f111641ec3a980ed072204cc7dd817b1cfa00ac192811902fe3f147d98ed31c5a0fe420280c7020a04743be8ca31e0d0156000801f094a03740d0817f231a4d1402a913680bb000400f800104fa0664028888b0ea60e3c1b1806f06a60364522404f830600ca025c04b153a0004538851314fa013c17888910e9e45348b58a4108e627fa027ca710a2629f42a386f917fe1094ae18a2d0bd6052c508903913fe1984547404b805a2a72024c5671b1900fe13d80da803b0054000873f150200fc003866d003a53b40168870803b1944327801d13ed00fe01f86510c9e27dc4cc8a38807f005439f8a81007e00b4534403f802a1cfc54080010e0222143ff95e1069e1f2c53c8655009e296a00bc34b06610056024803f002a00f402e800700be296452d804b14ce56ec03a80630d525374505827d050e005c87a8a208097193c33685690095017e030805d000e012400a803f007a453443f8fd300be29a4036807714ea19b46c6903f0aaa0d8c1de9591144501de03a94dd212901b636086c32b7629d202fc05f22990186030805d000e012401e803f002a06d45368a7914be4a1c549807500ed018600a805d000e1044024803f0c9e172c030914d235e087c56783af110e29a43038801136210dc24286830cb627d411b891d057a29d4926909480c301740038049002a00fc01e8a5914b64534443887f10a23f4c4a2904514c2049c533405d809200f401f80152ada296c5348a3b235e181c87c8a7880b3000400f404b800253b2024c03f012e0ba4024403f802a00f407d956d012e04ac01b800f000e06cc3369045112a224c44888210ffe00fc025865b0caa02e405885cb236a03cc13d811501ee1b0c3778058809700fc0958037001e001c8228895100e2244336841103661be43778307009602c42e5864b10ae0864322842907c600dc00786ef0b96411444888930ffe208436185590bfa1b7c08a80f700b312cc7a8954905b6218a025c037001e19b437c933f192a184c2428463078617f4300869b04c2179c0808644807f04ac01b800f000e41144498821036600fa00dc3c907be03da00ac03d002a00dc00780d101f61964252841f268e179440c86f9010204ac1d38007036641144498821003602c499f803f81ee30ac06d401b806e003c8228895108e4db45d082470c0e56d405c4015807a005451c801b007e01260168a80807f2a042528659007a00fc024800710e216248d68e0d1cd2034c5d0404994d200f4361901b0c0e101c024804b2a3615543718a5b10da12cc7e9880f026a136c39290a707be0b8c53d83c31f96283a025d0a9203608541e2404981aa00cc2d68dfb11cd00fe01f854d1ead00fe5348a81000e411444987ff01f2563a00dca39094a162ca8e806f0192422c13586071f62000400d803f00921b5c99f8095009629e2024c00714d21b1c30388c5119229ec97d83c90cd617cc72b8f9b062a0c5c06083f521a500fe06484a500de19641358fb1000e000484586072a3a3e3c7288f8708be117453c8f971f124cfc06183ea8037001c53483a7235a3e1c7348a790aaa4cfc53d82e714b60f2402c4015802a19642528543083e17940008157003d005600d8a4500ea537400a8a06803755b400d8007007e21fc7e99045005a28da01fc01b0002007c8b5835b13dd006e003866d0d86129432c85e525a24d1c40c91ad1cd2155439088910e9e1c14054801a807b043c53e803d1482196403684a5268e020454e804914e2001c178856911262244410874f22222a3c99f8a950992298a01eca7d007e012400f8a9d021e193c21786f9007a001c208866d00ba28b42f5816f259a) (ReplayFast.packedGroup 6 0x9c67d85551ba2375c4d086f9084a123c35480030c8a00140008703110a1fcca6b8a4522c219545494037804e33ec00280171422052c8f286910ca2000422a81ed21a248a400380710aaa157c37c8425091e58344d08a6f0d523f2c9788003037204b42878b69030605da017c00514ce29641b3855f2191005e002821b0ca2005c3828df7110e221450588210ffe1ab42588a630dee0dcc7e4806d0aaa2984362802f0a222962017d43f18be001c81e8a5a802f00dc00280271bee00bc50b800519f637dc45280010e0622143f984d10ffe221c3df821b0ca2132c2668103002e0a4434886e30dce080c1878c230071005e00280010e0622143f984cd09960c84376924b002e1b5c03540398d220a6c37186e707ee0c5c89d402f846600dc0028001004e33ec38188850ffe1fcc0da86db005e132c26683a70206005c34886e30dce181c1878c8706e6373200bc0010e0622243a888870f7e086c328801723ca0d8c39c8555088a16441c08de104861e043b48902805f08cc37b802f06e601b201bc0051bee12c434b84b509661ab48f28a0f0a662832014c69705221a446db4027804e1cfc002865104660004174801500c6007c027827d0056016c0038037238a15545d68a6321ea4934505402784360014328800100961c146e088870f7e00ec01c800708aa286c0f18a6701be005428d8bad036a15544388f4525e200a43038027032900e601d8057000a012c38288851b82000401f8a1b007229d453380df0dbe078c1eb851b174e007c1e2804f00a900fe01d8057000a012c382887f1ff63f4c44287ff110e211c190800106ce2d44425814b17da00fc0fe95eb14d100fe02b8fcd0aaa001402590a1094659049788ba914da181c8318110807b3f34002854d0b6605c408880650dbe246401e90a10c6629b201ec00514f246bc534403b800a012c382887f1ff600ec1198a99006e0d9c003884b029600b45378fdb17da29ea01dc2330bde00dc003800521a2086c000849b007200ec00f8a67007a29148f980490aaa060c0278029003500f620d8ba10a9a463470380728077001486880de806f00140098df704361c14443887f0ca2115401b8a99190a00e606f8014806f1cfc00a903d249a2852017c005002619440008a95005e28b48688a9d006e1cfc174803d003e29c4027802b00b602b40034037800a004c54a802f145a434454e800119f600dc315866b000e00e450b8fc90afa15ec538805914f900e60098df7000900de0028013152a00bc51690d1153a000401b803922d621fc7fd91052be100e60028013005e28b48688a9d0dee086c2e6865100021bb40c2872b007229f40268d55216645ac4269105110e285c408903d1ae2047c20780071482074ca1f8495103629c413686d12bb611f201cc555000a434454e80010af215ec53880070da20f248b5888510423ff4531403780262a540178a2d000a434454e8001009a42cc882926e805f0014000802f006b53741a981b8805f5374025400f801e001200dc0050b8a003e01680de800b003c08786c3005e001481f836324f6003c08786c3005e001481f836701e50016002801b01e649cc0a5889120ae4454022803701f5006e00d80fb006a22447f19057001e0d9c8f380b92c8e00de068955b01ed006e00287c7003500d600d814b0072034401a800f033603dc25a80371122415c28f814d029e03dc25a851b0072034401b810f11261ffc44a88511122006c00282d9001e1bbc0a1813f0aaa052483c91550a9a036c1e18f57249617dc1f283a70532075c1cb874c807300dc08780f70296224c3f98895108e006c00780050dde00e47f080fb096a41e406d924b22e6055414880b10ca6309405c4039821e003c003853f19f6066c00d954b01f500de08780f70296225c3a888930ffe1fcc448801b09aa003c361800505b2050c09f862f010a00dc06881b50f8e0a7c07d9535029a105420b851d0532001c3a38789022e00e467d86e721b21b8c3c788bd0b1d00e62b8854d22aa3a7c6ff84f4806f006c2088413000e3f8407d4035a62a03ea017c01b000a003c3368669000e41e406d401b800a003c00d866901b64bc4303803f029649cc079812b021e563c4368fd3005d006e095800f021e001401a800703664114449801b01b61b7c5d380f68037003c0958035000e411444988210366006c0874035807e04ac007810f0d86001416c813f00ee034407b803700f233ec2af803500724c5c449848910421ffc90595492b1e080c01d4079807e052c5f6403781ee01dc068800f021e1b0c01b80fb0246289a03bc077016204ac0878005006e003c07b807901f6048c3e788930ffe444c72f80da80f303dc03b80b1007e052c095800f021e1b0c37c80791126493c3904079821e00143ff958f1cbe181c06d8b3b222615543e940778256003c087803700ee054c67d803511261ffcac78607025a406a03bc12b021e03dc25985db085e00fc00786c3000a0b6401b80fb02461f3c113889307861fcc41087ff09b65524ac780ef136a181c1f9878922961df43dd80db078e0ec448284ce807f04ac01b803f1122415c03b80fb02464eba03bc077007e224c3ff812b021e0014af580db001e03cc4488fe3021e1b0c002807f19f60d9c8f3801300f211cc058829f06b60344304864b125901fe00780f3021e))) (q (ReplayFast.packedGroup 6 0x1fcc83d800f01262894510896921b2001c1d38f5702d9003e00180011442000c000800500161bfc44287ff1446578450286ad0962563c30387f3036a132c1d38c87027628a2006c00b0002002400180050e7e0ba4015801514461bfc02d887f000e18f40188a208017000400180050c92193c3288a29143a02bc0094001a9ba00141a9801100361c1c025801d000a014444287ff0fe600240008f63003e003c00580110e0e1bb406f800d0d8612d401490e2801f003c008401b800a00041a9801f00221554383804b003a003c06f86c3239a205452c4011a9ba0d4c02e8004801300140008011006a00240018a05000a014444287ff0d5d00260048011003633ec00180050d5a1f1c2588a2500a221fc83d84432a5e001a00dc003000a00b451840118012004400bc003000a00b41748a3080230024002800106a6003c00f400d9f9a04e40338a66801300140008011002e0024061854d001a0d4c00f85ab1ebd00360018005144a195c50e4009802e00440018005000233ec0068a23144a355441b800900a22884442887f0fe641ec94293af108a1064074400d86a653742c1800d246e05ac2878f54802f06d42a48707000a014444287ff0fe6000c5118a1d144245845148655228e28b2008c003000a00042aa80170022060c0b5817d003e16cc67d801b00be1244511812521fa157427e80068037005c00880050002060c00f85b301ad005e00185490a9a33ec53b94dd052900462aa80030022017c2a38a23143a33ec2af853b146100460028011002619442aa800301ae00cc06f8fcd0e7e16bc2d5804b022213bc00b84130aca14945114017800a007451240118aaa0014000835b003e004439f80d70006001402f8a23143a28840288885235e1fcc51495d322bd00461ad85550006004402f854714460c445184011800a000400f8555000629dc09885af0b561c2427780df1f9a012c442829f0fe61ffc05583511445000e00280010006004c00b8027006e00e400880c30b5e16cc2d5801b01be1c0c025825b06ce1894443888510fe1a64ac88c5b108e1fcc7e982910cd249b47e681b506b602ac01e8a6e802300ec01c8037004e005c008800300260c840028001007e16e42da8045257a010c01081310c9e008c08180df1f9a189462e402386b6257c14f8b2905aa065c32d8b330046029c12694c319de1162010c0030026004400b803b007e0114021802106b6257c07380270072167c16c8005000200947448109271639ba022c039004e00fc2da85b90b3e00ec01c858b006e009c00b801105b2000c009800500020d6c021895f01ce21c47448ec71eb2032ca0281fb01bd00fe01b80170006004c002800106b6010c01f88710b123d8a021c039001e009a01fc00300260d6c01d8039004e005c0088005004200fc2aa85a7004a04240c8805301bd009600180130076010c44e402186b60a7c01280210bc6071ca8282d505ee131c159403f8022000c009835b0aae00e44af83bf0b7e0f140cc803b007e2ccc00c83d3049500fe001801306b600e401b8027000a00044a4830f0096037c1b3838c807700ec34e8039004e00440018013000a000400780df0112024400392bd01c629645378a371f961c0c9789449110e181c4239063186229b201dc641007200dc01380170022000c00980051502003c534803b0c0e19ec0258a3b257628e201dc367000a485453c80612ab900e601b812d004d00de00886ad0006004c32d86f7002e08841b98fc9050e2274861807b074611dcb23842c805f00b40024027800a000400f800306b6004a00bc0110006004c0028001002e196c14f87c706b6011c16a81b90a1e042436d86ad0986088c09481731eb9005e00180130a360044002807500960054028887f1fa6037c1b386c30e4a1554a94820a8023000c0098321000a00040da80171416009c37b8703110a21fc3f9882120f600bc5078037141a3fb4003865b002233eca759153250a189c0cc8a0702060d6c36080a9031100de00b8a0b005e283c25a80050002000c00980270e0621fc83d88871002211c37b832105d233ec22180070cb6088444e890f087e103c6008a1306b6450a017c0030026005c013802f141a1b64049817300dd00be00280010006004c00b8703110a1fcc505915f074e47dc509916108a6281a013c0171416000c0098005143600b450686cd2142283c32d80052b2219b4110807c802f00140008abb005e000c0098017004e2db400240278dee10fc002832102b60aa45478b1b2c8e300200bc037000a0a4c1b28865029625dc0138016806f00140008abb005f370454e4027a8aa001200bc00514c659245384003802e00140138cfb0642000c66b8b71112200bc01691e51bee1a447268a0c805f00146fb8a1a8007005c0138003000a000467d802d14ce1c0c43f907b110a1ffc3f981b50f8e2a044b484b5000e41e454c8a9d000a1b141328a930caa0872001c2d9002e00140138cfb000200bc381888511121fcc410875100060d8c1b38a7509664a1401c85551ba2375c37c80370b2612149a683c300da2a64368938b09b900de00280010e06221453a87ff006d00e6002800119f61c0c4428a750ffe220401bc37f2a922a72001c0050002009c67d8017005e1c0c44288210fe60b648f28a110d2e1a440a5803714ea4a14326801714ea) (q (ReplayFast.packedGroup 2 0x240028a2314423f6c512800f0aaa15a4a8580072c1a31b47f380ff016a006459e8b0b0caa28748d78a28801f000c0028fdb144a01049be8821140a0f7c88983c3145601a41e48006801b00140018001145a002c518802f14460ecc510400b8002000c516800d19f6002c00080090006001437f888510fe) (ReplayFast.packedGroup 0 0x800d19f6005c0068cfb00060004516800b1462)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37010 : (runProg 6 (evenMask 217) (s37010,get4 s37010 0) p37010).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 43] [48] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h44 h46 h58 h64 h78 h79 h87 h90 h96 h106 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u26 := (R u90 Z1288 90)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u120 (R u117 (R u87 Z2836 87) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37010 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3675,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z989 4),(R (R Z4919 u15 15) u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1854 68),Z5719,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2662 u119 119),(R Z6694 u46 46),(R Z2662 u119 119),(R Z2662 u119 119)⟩⟩,⟨⟨(R u1 Z186 1),Z3874,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R (R Z1205 u23 23) u56 56),(R (R Z5035 u15 15) u79 79),(R (R Z1205 u23 23) u56 56),(R (R Z1205 u23 23) u56 56)⟩,⟨(R Z2028 u119 119),Z5831,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u120 Z2905 120),Z7221,(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨Z436,Z4158,Z436,Z436⟩,⟨Z1386,(R Z5191 u124 124),Z1386,Z1386⟩,⟨Z2237,(R Z6218 u46 46),Z2237,Z2237⟩,⟨(R (R Z3180 u58 58) u64 64),(R Z7624 u44 44),(R (R Z3180 u58 58) u64 64),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z693 78),Z4548,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u32 Z1614 32),(R Z5539 u124 124),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R Z2449 u79 79),Z6494,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3417,(R Z7795 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3719,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R (R (R Z4969 u15 15) u79 79) u106 106),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u117 Z1907 117),Z5742,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2722 53),(R Z6868 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z254 u14 14),(R (R Z4061 u15 15) u79 79),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5090,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2067,Z5868,Z2067,Z2067⟩,⟨(R u121 Z2933 121),(R (R Z7289 u46 46) u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z541 u79 79),Z4334,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1447,Z5452,Z1447,Z1447⟩,⟨(R Z2318 u46 46),Z6310,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3232 u64 64),(R Z7677 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 Z797 78),Z4598,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u65 Z1700 65),Z5564,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2487,(R Z6550 u44 44),Z2487,Z2487⟩,⟨Z3472,(R (R Z7826 u44 44) u64 64),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3775,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1098,(R (R (R Z4999 u15 15) u79 79) u124 124),Z1098,Z1098⟩,⟨Z1961,(R Z5769 u106 106),Z1961,Z1961⟩,⟨(R u117 Z2749 117),Z6983,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4086 u15 15) u79 79),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u90 Z1328 90),Z5137,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u121 Z2125 121),Z6002,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2999,(R Z7443 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z586 68),(R Z4384 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1498,Z5479,Z1498,Z1498⟩,⟨Z2347,Z6378,Z2347,Z2347⟩,⟨(R u120 Z3304 120),(R (R Z7729 u46 46) u64 64),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z887,Z4648,Z887,Z887⟩,⟨(R Z1764 u106 106),Z5662,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2503,(R Z6597 u64 64),Z2503,Z2503⟩,⟨Z3534,(R Z7849 u46 46),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3833,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u87 Z1156 87),(R (R (R Z5016 u15 15) u79 79) u106 106),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z1995,(R Z5804 u124 124),Z1995,Z1995⟩,⟨(R u117 Z2786 117),(R Z7028 u44 44),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4114 u15 15) u79 79),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1349,Z5164,Z1349,Z1349⟩,⟨Z2217,Z6122,Z2217,Z2217⟩,⟨(R u121 Z3041 121),(R (R Z7485 u46 46) u64 64),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4496,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u78 Z1546 78),Z5501,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2409,Z6438,Z2409,Z2409⟩,⟨Z3359,(R (R Z7762 u44 44) u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u87 Z948 87),(R Z4724 u124 124),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1808,(R Z5690 u124 124),Z1808,Z1808⟩,⟨(R Z2582 u58 58),(R Z6650 u64 64),(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3689,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1004 68),(R (R Z4955 u15 15) u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1862 68),Z5725,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2668,Z6702,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z206 65),Z3878,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u120 (R u87 Z1215 87) 120),(R (R Z5040 u15 15) u79 79),(R u120 (R u87 Z1215 87) 120),(R u120 (R u87 Z1215 87) 120)⟩,⟨Z2041,Z5841,Z2041,Z2041⟩,⟨(R u120 (R Z2909 u119 119) 120),Z7254,(R u120 (R Z2909 u119 119) 120),(R u120 (R Z2909 u119 119) 120)⟩⟩,⟨⟨(R u90 (R u78 Z472 78) 90),(R Z4180 u124 124),(R u90 (R u78 Z472 78) 90),(R u90 (R u78 Z472 78) 90)⟩,⟨Z1391,Z5423,Z1391,Z1391⟩,⟨Z2241,Z6242,Z2241,Z2241⟩,⟨(R (R (R Z3184 u46 46) u58 58) u64 64),Z7633,(R (R (R Z3184 u46 46) u58 58) u64 64),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z697 78),(R Z4560 u106 106),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u32 Z1623 32),(R Z5544 u106 106),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R Z2453 u79 79),(R Z6518 u46 46),(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3424,(R Z7802 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3735,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R (R Z4973 u15 15) u79 79),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u117 Z1914 117),(R Z5750 u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2727 53),(R (R Z6877 u44 44) u64 64),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u78 Z274 78),(R (R Z4065 u15 15) u79 79),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u121 Z1276 121),Z5101,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u120 Z2072 120),Z5958,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2937 121),(R Z7357 u44 44),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z546,Z4346,Z546,Z546⟩,⟨Z1464,Z5457,Z1464,Z1464⟩,⟨Z2322,Z6326,Z2322,Z2322⟩,⟨Z3237,(R Z7682 u46 46),Z3237,Z3237⟩⟩,⟨⟨(R u1 Z814 1),(R Z4612 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1717,(R Z5569 u124 124),Z1717,Z1717⟩,⟨Z2491,Z6558,Z2491,Z2491⟩,⟨Z3491,(R Z7832 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3782,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1108,(R (R Z5003 u15 15) u79 79),Z1108,Z1108⟩,⟨Z1968,(R (R Z5780 u106 106) u124 124),Z1968,Z1968⟩,⟨(R u53 Z2758 53),(R Z7005 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4091 u15 15) u79 79),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u90 Z1332 90),(R Z5145 u124 124),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2145,Z6018,Z2145,Z2145⟩,⟨(R u57 Z3003 57),(R Z7452 u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4398,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1504 32),Z5483,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u78 Z2383 78),Z6394,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3321,(R Z7740 u64 64),Z3321,Z3321⟩⟩,⟨⟨Z897,Z4676,Z897,Z897⟩,⟨Z1782,(R Z5671 u106 106),Z1782,Z1782⟩,⟨Z2507,Z6606,Z2507,Z2507⟩,Z3574⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3841,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u87 Z1161 87),(R (R Z5021 u15 15) u79 79),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2005,(R Z5814 u124 124),Z2005,Z2005⟩,⟨(R u53 Z2817 53),(R Z7035 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4120 u15 15) u79 79),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1364,(R Z5169 u124 124),Z1364,Z1364⟩,⟨Z2222,(R Z6150 u44 44),Z2222,Z2222⟩,⟨(R (R Z3076 u44 44) u58 58),(R (R Z7560 u44 44) u64 64),(R (R Z3076 u44 44) u58 58),(R (R Z3076 u44 44) u58 58)⟩⟩,⟨⟨(R u78 Z681 78),Z4510,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u32 Z1560 32),Z5508,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2418,Z6450,Z2418,Z2418⟩,⟨Z3376,(R Z7768 u64 64),Z3376,Z3376⟩⟩,⟨⟨Z958,Z4732,Z958,Z958⟩,⟨Z1816,Z5697,Z1816,Z1816⟩,⟨Z2608,Z6662,Z2608,Z2608⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3696,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1012 68),(R (R Z4959 u15 15) u79 79),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1874 53),Z5730,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2681,(R Z6712 u64 64),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z213 65),Z3882,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1235,(R (R Z5045 u15 15) u79 79),Z1235,Z1235⟩,⟨(R Z2056 u56 56),Z5846,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z2922 57),(R Z7264 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z515 u15 15),Z4314,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u32 Z1399 32),Z5430,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R Z2290 u106 106),Z6258,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3205,(R Z7642 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R u78 Z701 78),(R Z4570 u106 106),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R (R u32 Z1632 32) u64 64),Z5551,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6533,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3430,(R (R Z7811 u44 44) u64 64),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3741,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1069 117),(R (R Z4978 u15 15) u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1937,(R (R Z5758 u106 106) u124 124),Z1937,Z1937⟩,⟨(R u53 Z2732 53),Z6914,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),(R (R Z4074 u15 15) u79 79),(R (R Z306 u15 15) u23 23),(R (R Z306 u15 15) u23 23)⟩,⟨(R u90 Z1316 90),Z5109,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2083,Z5974,Z2083,Z2083⟩,⟨(R u121 Z2941 121),(R (R Z7391 u44 44) u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4360 u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1472,Z5463,Z1472,Z1472⟩,⟨Z2330,(R Z6346 u64 64),Z2330,Z2330⟩,⟨Z3256,(R Z7692 u44 44),Z3256,Z3256⟩⟩,⟨⟨(R u65 Z840 65),Z4622,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1735,Z5576,Z1735,Z1735⟩,⟨Z2495,(R Z6566 u64 64),Z2495,Z2495⟩,⟨Z3500,(R Z7837 u46 46),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3789,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1118,(R (R Z5007 u15 15) u79 79),Z1118,Z1118⟩,⟨Z1974,Z5789,Z1974,Z1974⟩,⟨(R u53 Z2762 53),(R Z7015 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4098 u15 15) u79 79),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u90 Z1337 90),(R Z5150 u106 106),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6054,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3013 57),(R Z7467 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4418,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u90 Z1531 90),Z5489,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u78 Z2394 78),Z6409,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3337,(R Z7750 u46 46),Z3337,Z3337⟩⟩,⟨⟨Z913,Z4690,Z913,Z913⟩,⟨Z1791,(R Z5677 u124 124),Z1791,Z1791⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6622,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3860,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u87 Z1172 87),(R (R (R Z5026 u15 15) u79 79) u124 124),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2012,Z5821,Z2012,Z2012⟩,⟨(R u120 Z2897 120),(R Z7136 u64 64),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u1 Z404 1),Z4136,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1373,Z5173,Z1373,Z1373⟩,⟨Z2226,Z6174,Z2226,Z2226⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7577 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z685 78),Z4524,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u87 Z1594 87),Z5525,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2432,Z6462,Z2432,Z2432⟩,⟨Z3384,(R Z7782 u44 44),Z3384,Z3384⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z4910 u15 15) u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1825 4),(R Z5706 u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2623,(R Z6677 u44 44),Z2623,Z2623⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3712,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,(R (R Z4964 u15 15) u79 79),Z1023,Z1023⟩,⟨(R u53 Z1891 53),Z5737,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u120 Z2704 120),(R Z6847 u64 64),(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨Z225,Z3886,Z225,Z225⟩,⟨(R u57 Z1253 57),(R (R Z5050 u15 15) u79 79),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u120 Z2062 120),(R Z5861 u124 124),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R (R u57 Z2929 57) u58 58),(R Z7277 u64 64),(R (R u57 Z2929 57) u58 58),(R (R u57 Z2929 57) u58 58)⟩⟩,⟨⟨Z523,Z4326,Z523,Z523⟩,⟨(R Z1418 u26 26),Z5447,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R (R Z2294 u106 106) u124 124),Z6298,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3209,(R Z7659 u64 64),Z3209,Z3209⟩⟩,⟨⟨Z758,(R Z4586 u106 106),Z758,Z758⟩,⟨(R u65 Z1689 65),Z5558,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2483,Z6541,Z2483,Z2483⟩,⟨Z3446,(R Z7819 u46 46),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z88,Z3760,Z88,Z88⟩,⟨Z1087,(R (R Z4994 u15 15) u79 79),Z1087,Z1087⟩,⟨Z1951,(R (R Z5765 u106 106) u124 124),Z1951,Z1951⟩,⟨(R u117 Z2740 117),(R Z6945 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z334,(R (R Z4079 u15 15) u79 79),Z334,Z334⟩,⟨(R u90 Z1322 90),Z5131,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u57 Z2095 57),Z5989,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2945 121),(R Z7430 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4368,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1485,(R Z5472 u106 106),Z1485,Z1485⟩,⟨Z2342,Z6362,Z2342,Z2342⟩,⟨(R Z3263 u119 119),(R Z7701 u46 46),(R Z3263 u119 119),(R Z3263 u119 119)⟩⟩,⟨⟨Z859,Z4632,Z859,Z859⟩,⟨(R Z1760 u106 106),Z5655,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2499,Z6578,Z2499,Z2499⟩,⟨Z3506,(R (R Z7844 u44 44) u46 46),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3806,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1125,(R (R (R Z5012 u15 15) u79 79) u106 106),Z1125,Z1125⟩,⟨Z1981,Z5796,Z1981,Z1981⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z7023 u46 46),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4104 u15 15) u79 79),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1341,Z5158,Z1341,Z1341⟩,⟨(R Z2210 u44 44),(R Z6086 u46 46),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u121 Z3037 121),(R (R Z7479 u44 44) u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4480,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u78 Z1536 78),Z5494,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2403,Z6422,Z2403,Z2403⟩,⟨Z3352,Z7756,Z3352,Z3352⟩⟩,⟨⟨(R Z940 u23 23),Z4702,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1799,Z5682,Z1799,Z1799⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6634 u44 44),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3864,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R (R u87 Z1180 87) u119 119),(R (R Z5030 u15 15) u79 79),(R (R u87 Z1180 87) u119 119),(R (R u87 Z1180 87) u119 119)⟩,⟨Z2021,Z5826,Z2021,Z2021⟩,⟨(R u120 Z2901 120),(R Z7165 u44 44),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4150 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1377,Z5181,Z1377,Z1377⟩,⟨Z2233,Z6198,Z2233,Z2233⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7596 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z689 78),Z4534,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u32 Z1608 32),Z5533,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2439,Z6486,Z2439,Z2439⟩,⟨Z3390,(R Z7789 u44 44),Z3390,Z3390⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z4914 u15 15) u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1837 4),(R (R Z5714 u106 106) u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2648,(R (R Z6686 u44 44) u64 64),Z2648,Z2648⟩,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3677,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z990 4),(R (R Z4920 u15 15) u79 79),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1857 68),(R Z5722 u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2663,(R (R Z6697 u46 46) u64 64),Z2663,Z2663⟩⟩,⟨⟨(R u1 Z192 1),Z3875,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u87 Z1209 87),(R (R Z5036 u15 15) u79 79),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨(R Z2029 u119 119),(R Z5836 u124 124),(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R u120 (R Z2906 u119 119) 120),(R Z7226 u64 64),(R u120 (R Z2906 u119 119) 120),(R u120 (R Z2906 u119 119) 120)⟩⟩,⟨⟨Z440,Z4166,Z440,Z440⟩,⟨Z1388,Z5192,Z1388,Z1388⟩,⟨Z2238,(R Z6230 u64 64),Z2238,Z2238⟩,⟨(R (R (R Z3181 u46 46) u58 58) u64 64),(R (R Z7626 u44 44) u64 64),(R (R (R Z3181 u46 46) u58 58) u64 64),(R (R (R Z3181 u46 46) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z694 78),Z4550,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u32 Z1617 32),Z5540,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R Z2450 u79 79),Z6498,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3418,Z7797,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3721,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1056 117),(R (R Z4970 u15 15) u79 79),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1909 117),(R Z5744 u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2724 53),(R Z6873 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u78 Z262 78),(R (R Z4062 u15 15) u79 79),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5091,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u120 Z2068 120),(R Z5872 u124 124),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2934 121),(R Z7291 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z543,Z4338,Z543,Z543⟩,⟨Z1450,Z5453,Z1450,Z1450⟩,⟨(R Z2319 u46 46),Z6314,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R Z3233 u64 64),(R (R Z7678 u44 44) u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 Z799 78),Z4600,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u65 Z1703 65),Z5565,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2488,(R Z6553 u46 46),Z2488,Z2488⟩,⟨Z3475,(R Z7827 u46 46),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3776,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1100,(R (R Z5000 u15 15) u79 79),Z1100,Z1100⟩,⟨Z1963,(R (R Z5771 u106 106) u124 124),Z1963,Z1963⟩,⟨(R u117 Z2751 117),(R Z6991 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4088 u15 15) u79 79),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u90 Z1329 90),(R Z5138 u106 106),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u121 Z2126 121),Z6006,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3000 57),(R Z7448 u44 44),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4392,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1499,Z5480,Z1499,Z1499⟩,⟨Z2376,(R Z6382 u44 44),Z2376,Z2376⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z7736 u44 44),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨(R Z888 u26 26),Z4668,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1765,(R Z5664 u106 106),Z1765,Z1765⟩,⟨Z2504,(R Z6598 u64 64),Z2504,Z2504⟩,⟨Z3550,(R (R Z7850 u46 46) u64 64),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3835,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u87 Z1157 87),(R (R (R (R Z5018 u15 15) u79 79) u106 106) u124 124),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z1998,Z5806,Z1998,Z1998⟩,⟨(R u117 Z2787 117),(R (R Z7030 u44 44) u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z384,(R (R Z4115 u15 15) u79 79),Z384,Z384⟩,⟨Z1353,Z5165,Z1353,Z1353⟩,⟨Z2219,Z6129,Z2219,Z2219⟩,⟨(R (R (R Z3073 u44 44) u58 58) u64 64),(R Z7500 u64 64),(R (R (R Z3073 u44 44) u58 58) u64 64),(R (R (R Z3073 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4501 u124 124),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1553,Z5502,Z1553,Z1553⟩,⟨Z2412,Z6442,Z2412,Z2412⟩,⟨Z3372,(R Z7763 u46 46),Z3372,Z3372⟩⟩,⟨⟨Z952,(R Z4726 u124 124),Z952,Z952⟩,⟨Z1813,Z5691,Z1813,Z1813⟩,⟨(R Z2585 u58 58),(R Z6652 u64 64),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3690,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1006 68),(R (R (R Z4956 u15 15) u79 79) u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1863 68),Z5726,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2674,(R Z6706 u64 64),Z2674,Z2674⟩⟩,⟨⟨(R u65 Z207 65),Z3879,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u120 (R u87 Z1218 87) 120),(R (R Z5041 u15 15) u79 79),(R u120 (R u87 Z1218 87) 120),(R u120 (R u87 Z1218 87) 120)⟩,⟨Z2052,Z5842,Z2052,Z2052⟩,⟨(R u120 (R Z2910 u119 119) 120),(R Z7256 u64 64),(R u120 (R Z2910 u119 119) 120),(R u120 (R Z2910 u119 119) 120)⟩⟩,⟨⟨(R u90 (R u78 Z478 78) 90),Z4182,(R u90 (R u78 Z478 78) 90),(R u90 (R u78 Z478 78) 90)⟩,⟨Z1392,Z5424,Z1392,Z1392⟩,⟨Z2273,Z6246,Z2273,Z2273⟩,⟨Z3198,(R Z7638 u44 44),Z3198,Z3198⟩⟩,⟨⟨(R u78 Z698 78),(R Z4562 u106 106),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5545 u106 106),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2454,Z6526,Z2454,Z2454⟩,⟨Z3425,(R Z7804 u46 46),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3737,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R (R Z4974 u15 15) u79 79),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u117 Z1917 117),(R Z5751 u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2728 53),(R Z6878 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z277,(R (R Z4066 u15 15) u79 79),Z277,Z277⟩,⟨(R u121 Z1277 121),Z5103,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u120 Z2073 120),Z5962,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z2938 121),(R Z7361 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4348,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1469,Z5458,Z1469,Z1469⟩,⟨Z2323,(R Z6330 u44 44),Z2323,Z2323⟩,⟨Z3243,(R (R Z7684 u46 46) u64 64),Z3243,Z3243⟩⟩,⟨⟨(R u1 Z817 1),Z4614,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1720,Z5570,Z1720,Z1720⟩,⟨Z2492,Z6561,Z2492,Z2492⟩,⟨Z3493,(R (R Z7833 u44 44) u46 46),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3784,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1113,(R (R Z5004 u15 15) u79 79),Z1113,Z1113⟩,⟨Z1971,(R Z5782 u106 106),Z1971,Z1971⟩,⟨(R u53 Z2759 53),Z7009,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4092 u15 15) u79 79),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u90 Z1333 90),Z5146,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6022,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u57 Z3010 57),(R Z7457 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z599,(R Z4412 u124 124),Z599,Z599⟩,⟨Z1509,(R Z5485 u124 124),Z1509,Z1509⟩,⟨(R u78 Z2384 78),(R Z6398 u64 64),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3323,(R Z7743 u44 44),Z3323,Z3323⟩⟩,⟨⟨(R u90 Z899 90),Z4686,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1787,Z5672,Z1787,Z1787⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6610 u44 44),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3575⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3854,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u87 Z1163 87),(R (R Z5022 u15 15) u79 79),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2007,(R Z5815 u124 124),Z2007,Z2007⟩,⟨(R u53 Z2818 53),(R Z7036 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z395 1),Z4130,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1368,Z5170,Z1368,Z1368⟩,⟨Z2223,(R Z6154 u46 46),Z2223,Z2223⟩,⟨(R (R (R Z3078 u44 44) u58 58) u64 64),(R Z7566 u64 64),(R (R (R Z3078 u44 44) u58 58) u64 64),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z682 78),Z4512,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1566,Z5521,Z1566,Z1566⟩,⟨Z2428,Z6453,Z2428,Z2428⟩,⟨Z3378,(R Z7775 u64 64),Z3378,Z3378⟩⟩,⟨⟨(R u87 Z961 87),(R (R Z4906 u15 15) u79 79),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1817,Z5700,Z1817,Z1817⟩,⟨Z2609,Z6666,Z2609,Z2609⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3707,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1013 68),(R (R Z4960 u15 15) u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1879 53),Z5731,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 Z2693 120),(R Z6730 u64 64),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u65 Z214 65),Z3883,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u57 Z1248 57),(R (R Z5046 u15 15) u79 79),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2058,(R Z5851 u124 124),Z2058,Z2058⟩,⟨(R u57 Z2926 57),(R Z7271 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z517,Z4316,Z517,Z517⟩,⟨(R u32 Z1401 32),Z5443,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R (R Z2291 u106 106) u124 124),Z6262,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3206,(R Z7647 u44 44),Z3206,Z3206⟩⟩,⟨⟨(R u78 Z702 78),(R Z4572 u106 106),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1659,Z5552,Z1659,Z1659⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6534,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3441,(R Z7812 u46 46),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3756,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1076,(R (R Z4991 u15 15) u79 79),Z1076,Z1076⟩,⟨(R Z1945 u46 46),(R Z5760 u106 106),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2735 53),(R Z6916 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u87 Z317 87),(R (R Z4076 u15 15) u79 79),(R u87 Z317 87),(R u87 Z317 87)⟩,⟨(R u90 Z1317 90),(R Z5112 u124 124),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u57 Z2086 57),Z5978,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2942 121),(R (R Z7394 u46 46) u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4362,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1473,(R Z5465 u106 106),Z1473,Z1473⟩,⟨Z2332,Z6350,Z2332,Z2332⟩,⟨(R Z3258 u119 119),(R Z7696 u64 64),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R u65 Z843 65),Z4624,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1741,Z5580,Z1741,Z1741⟩,⟨Z2496,(R Z6568 u64 64),Z2496,Z2496⟩,⟨Z3501,(R (R Z7839 u46 46) u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3791,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1121,(R (R (R Z5009 u15 15) u79 79) u124 124),Z1121,Z1121⟩,⟨Z1975,Z5790,Z1975,Z1975⟩,⟨(R u53 Z2763 53),(R Z7017 u44 44),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4100 u15 15) u79 79),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u90 Z1338 90),(R (R Z5154 u106 106) u124 124),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6061,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u57 Z3014 57),Z7471,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4420,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u90 (R u78 Z1532 78) 90),(R Z5491 u124 124),(R u90 (R u78 Z1532 78) 90),(R u90 (R u78 Z1532 78) 90)⟩,⟨(R Z2395 u106 106),Z6410,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3339,(R Z7753 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z917,Z4691,Z917,Z917⟩,⟨Z1792,Z5679,Z1792,Z1792⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6626 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3593⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3861,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R (R u87 Z1177 87) u119 119),(R (R Z5027 u15 15) u79 79),(R (R u87 Z1177 87) u119 119),(R (R u87 Z1177 87) u119 119)⟩,⟨Z2014,Z5822,Z2014,Z2014⟩,⟨(R u120 Z2898 120),(R Z7141 u46 46),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u65 Z415 65),Z4142,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1374,(R Z5175 u124 124),Z1374,Z1374⟩,⟨Z2228,Z6186,Z2228,Z2228⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7582,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z686 78),Z4526,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u87 Z1597 87),Z5526,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2433,Z6470,Z2433,Z2433⟩,⟨Z3385,(R Z7786 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u4 Z976 4),(R (R (R Z4911 u15 15) u79 79) u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1828 4),Z5707,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2634,(R Z6678 u44 44),Z2634,Z2634⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3713,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u53 Z1032 53),(R (R Z4965 u15 15) u79 79),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1900 117),Z5738,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 Z2705 120),(R Z6852 u46 46),(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨Z228,Z3950,Z228,Z228⟩,⟨(R u57 Z1254 57),(R (R (R Z5054 u15 15) u79 79) u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u120 Z2064 120),Z5862,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 Z2930 121),Z7280,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z529,Z4328,Z529,Z529⟩,⟨(R u90 Z1422 90),Z5448,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2295,Z6302,Z2295,Z2295⟩,⟨Z3211,(R Z7666 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u32 Z777 32),(R Z4588 u106 106),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u65 Z1692 65),Z5559,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2484,Z6545,Z2484,Z2484⟩,⟨Z3469,(R Z7822 u64 64),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3761,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1088,(R (R Z4995 u15 15) u79 79),Z1088,Z1088⟩,⟨Z1952,(R Z5766 u106 106),Z1952,Z1952⟩,⟨(R u117 Z2741 117),(R Z6958 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4080 u15 15) u79 79),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u90 Z1325 90),Z5132,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R u57 Z2102 57),Z5990,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2977 121),(R Z7433 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4376,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1487,Z5474,Z1487,Z1487⟩,⟨Z2344,Z6366,Z2344,Z2344⟩,⟨(R u120 Z3292 120),(R Z7704 u64 64),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z864,(R Z4637 u124 124),Z864,Z864⟩,⟨Z1761,Z5658,Z1761,Z1761⟩,⟨Z2500,(R Z6581 u44 44),Z2500,Z2500⟩,⟨Z3521,(R (R (R Z7845 u44 44) u46 46) u64 64),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3808,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1126,(R (R (R Z5013 u15 15) u79 79) u106 106),Z1126,Z1126⟩,⟨Z1982,Z5797,Z1982,Z1982⟩,⟨(R u120 (R u117 Z2783 117) 120),Z7024,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4110 u15 15) u79 79) u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1344,Z5159,Z1344,Z1344⟩,⟨(R Z2212 u44 44),(R Z6098 u64 64),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u121 Z3038 121),(R Z7480 u44 44),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4489,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u90 (R u78 Z1543 78) 90),(R Z5496 u124 124),(R u90 (R u78 Z1543 78) 90),(R u90 (R u78 Z1543 78) 90)⟩,⟨Z2404,(R Z6430 u44 44),Z2404,Z2404⟩,⟨Z3353,(R Z7758 u64 64),Z3353,Z3353⟩⟩,⟨⟨Z941,Z4704,Z941,Z941⟩,⟨Z1802,(R Z5684 u124 124),Z1802,Z1802⟩,⟨Z2560,(R Z6638 u46 46),Z2560,Z2560⟩,Z3603⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3866,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R (R u87 Z1181 87) u119 119),(R (R Z5031 u15 15) u79 79),(R (R u87 Z1181 87) u119 119),(R (R u87 Z1181 87) u119 119)⟩,⟨(R Z2024 u119 119),Z5827,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u120 Z2902 120),(R (R Z7166 u44 44) u64 64),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4152 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1379,Z5182,Z1379,Z1379⟩,⟨Z2234,Z6202,Z2234,Z2234⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7599,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z690 78),Z4536,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u32 Z1609 32),Z5534,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2441,(R Z6490 u64 64),Z2441,Z2441⟩,⟨Z3412,(R (R Z7790 u44 44) u64 64),Z3412,Z3412⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z4915 u15 15) u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1848 68),(R Z5716 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2649,(R (R Z6688 u44 44) u64 64),Z2649,Z2649⟩,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3680,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z999 68),(R (R Z4952 u15 15) u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1859 68),Z5723,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2665 u119 119),(R (R Z6698 u46 46) u64 64),(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨(R u1 Z193 1),Z3876,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u87 Z1211 87),(R (R Z5037 u15 15) u79 79),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2030,Z5837,Z2030,Z2030⟩,⟨(R u120 (R Z2907 u119 119) 120),(R Z7237 u64 64),(R u120 (R Z2907 u119 119) 120),(R u120 (R Z2907 u119 119) 120)⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),Z4170,(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨Z1389,Z5420,Z1389,Z1389⟩,⟨Z2239,Z6234,Z2239,Z2239⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7627 u46 46),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z695 78),Z4552,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u32 Z1618 32),Z5541,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R Z2451 u79 79),Z6502,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3420,(R Z7798 u44 44),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3722,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1058 117),(R (R Z4971 u15 15) u79 79),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1911 117),Z5745,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2725 53),(R (R Z6874 u44 44) u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u78 Z263 78),(R (R Z4063 u15 15) u79 79),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5092 u106 106),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u120 Z2070 120),Z5914,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u121 Z2935 121),(R Z7292 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z544 u79 79),Z4340,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1453,Z5455,Z1453,Z1453⟩,⟨(R Z2320 u46 46),Z6318,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R Z3234 u64 64),(R Z7679 u44 44),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4602,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1706,Z5566,Z1706,Z1706⟩,⟨Z2489,(R Z6554 u46 46),Z2489,Z2489⟩,⟨Z3488,(R (R Z7829 u46 46) u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3778,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1101,(R (R Z5001 u15 15) u79 79),Z1101,Z1101⟩,⟨Z1965,(R Z5773 u106 106),Z1965,Z1965⟩,⟨(R (R u117 Z2752 117) u119 119),(R Z6997 u46 46),(R (R u117 Z2752 117) u119 119),(R (R u117 Z2752 117) u119 119)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4089 u15 15) u79 79),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u90 Z1330 90),Z5140,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u121 Z2128 121),(R Z6010 u44 44),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3001 57),(R Z7449 u46 46),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4394,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1500,Z5481,Z1500,Z1500⟩,⟨Z2377,(R Z6386 u46 46),Z2377,Z2377⟩,⟨Z3317,(R Z7737 u46 46),Z3317,Z3317⟩⟩,⟨⟨(R u90 Z892 90),Z4672,(R u90 Z892 90),(R u90 Z892 90)⟩,⟨Z1771,(R Z5665 u106 106),Z1771,Z1771⟩,⟨Z2505,(R Z6600 u64 64),Z2505,Z2505⟩,⟨Z3559,(R (R Z7851 u46 46) u64 64),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3837,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u87 Z1158 87),(R (R (R Z5019 u15 15) u79 79) u106 106),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2003,Z5809,Z2003,Z2003⟩,⟨(R u117 Z2788 117),(R Z7031 u46 46),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z387,(R (R Z4116 u15 15) u79 79),Z387,Z387⟩,⟨Z1358,Z5166,Z1358,Z1358⟩,⟨Z2220,Z6130,Z2220,Z2220⟩,⟨(R (R Z3074 u58 58) u64 64),(R Z7547 u44 44),(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4504 u124 124),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u32 Z1554 32),(R Z5506 u124 124),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2413,(R Z6446 u64 64),Z2413,Z2413⟩,⟨Z3373,(R (R Z7765 u46 46) u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u87 Z954 87),(R Z4728 u124 124),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨Z1814,Z5692,Z1814,Z1814⟩,⟨Z2602,(R Z6654 u44 44),Z2602,Z2602⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3691,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1008 68),(R (R Z4957 u15 15) u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1864 68),Z5727,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2675,(R Z6708 u64 64),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z208 65),Z3880,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u120 Z1221 120),(R (R Z5042 u15 15) u79 79),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R Z2053 u56 56),(R Z5844 u124 124),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2920 57),Z7259,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z493,Z4186,Z493,Z493⟩,⟨Z1393,Z5425,Z1393,Z1393⟩,⟨Z2275,Z6253,Z2275,Z2275⟩,⟨Z3200,(R Z7639 u46 46),Z3200,Z3200⟩⟩,⟨⟨(R u78 Z699 78),(R Z4565 u106 106),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R (R u32 Z1629 32) u64 64),(R (R Z5548 u106 106) u124 124),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2463,(R Z6529 u64 64),Z2463,Z2463⟩,⟨Z3427,Z7805,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3738,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R (R (R Z4976 u15 15) u79 79) u124 124),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1919,(R Z5753 u106 106),Z1919,Z1919⟩,⟨(R u53 Z2729 53),(R (R Z6880 u46 46) u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),(R (R Z4067 u15 15) u79 79),(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨(R u121 Z1279 121),(R Z5105 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u120 Z2076 120),Z5966,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z2939 121),(R Z7369 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4350,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1470,Z5459,Z1470,Z1470⟩,⟨Z2325,(R Z6334 u46 46),Z2325,Z2325⟩,⟨Z3244,(R Z7686 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R u1 Z825 1),Z4616,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1726,Z5571,Z1726,Z1726⟩,⟨Z2493,Z6562,Z2493,Z2493⟩,⟨Z3495,(R Z7834 u44 44),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3786,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1114,(R (R Z5005 u15 15) u79 79),Z1114,Z1114⟩,⟨Z1972,(R (R Z5787 u106 106) u124 124),Z1972,Z1972⟩,⟨(R u53 Z2760 53),Z7010,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4094 u15 15) u79 79),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u90 Z1335 90),(R Z5148 u106 106),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6026 u64 64),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u57 Z3011 57),Z7458,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z618,Z4414,Z618,Z618⟩,⟨(R u32 Z1515 32),Z5487,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u78 Z2389 78),Z6402,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3325,(R Z7744 u46 46),Z3325,Z3325⟩⟩,⟨⟨(R u90 Z901 90),Z4688,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨Z1788,Z5673,Z1788,Z1788⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6614 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3581⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3858,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u87 Z1167 87),(R (R Z5023 u15 15) u79 79),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2008,Z5816,Z2008,Z2008⟩,⟨(R u53 Z2820 53),(R Z7117 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z396 1),Z4132,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1370,Z5171,Z1370,Z1370⟩,⟨Z2224,(R Z6166 u64 64),Z2224,Z2224⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7567,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4516 u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u87 Z1590 87),(R Z5522 u106 106),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2429,Z6454,Z2429,Z2429⟩,⟨Z3380,(R Z7778 u46 46),Z3380,Z3380⟩⟩,⟨⟨Z967,(R (R Z4907 u15 15) u79 79),Z967,Z967⟩,⟨Z1818,Z5701,Z1818,Z1818⟩,⟨Z2611,(R Z6670 u64 64),Z2611,Z2611⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3708,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1015 68),(R (R Z4961 u15 15) u79 79),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1885 53),Z5732,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u120 Z2698 120),(R Z6828 u64 64),(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u65 Z218 65),Z3884,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u57 Z1250 57),(R (R (R Z5048 u15 15) u79 79) u124 124),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u120 Z2059 120),Z5852,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z2927 57),(R Z7273 u44 44),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z518 u15 15),Z4322,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u32 Z1412 32),(R Z5444 u106 106),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6274 u44 44),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3207,(R Z7651 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4580 u106 106) u124 124),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u1 Z1663 1),Z5553,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2481,Z6537,Z2481,Z2481⟩,⟨Z3443,(R (R Z7814 u46 46) u64 64),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3758,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1081,(R (R (R Z4992 u15 15) u79 79) u106 106),Z1081,Z1081⟩,⟨(R Z1948 u46 46),(R Z5761 u106 106),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2736 53),(R Z6931 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u87 Z323 87),(R (R Z4077 u15 15) u79 79),(R u87 Z323 87),(R u87 Z323 87)⟩,⟨(R u90 Z1319 90),Z5114,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u57 Z2089 57),Z5982,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2943 121),Z7423,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4364,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1476,(R Z5466 u106 106),Z1476,Z1476⟩,⟨Z2334,Z6354,Z2334,Z2334⟩,⟨(R Z3259 u119 119),Z7698,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R u65 Z849 65),Z4626,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1744,(R Z5585 u124 124),Z1744,Z1744⟩,⟨Z2497,Z6570,Z2497,Z2497⟩,⟨Z3503,(R Z7841 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3801,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1123,(R (R Z5010 u15 15) u79 79),Z1123,Z1123⟩,⟨Z1976,Z5794,Z1976,Z1976⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z7018 u46 46),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4101 u15 15) u79 79),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u90 Z1339 90),(R Z5156 u106 106),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2189,Z6070,Z2189,Z2189⟩,⟨(R u57 Z3015 57),(R Z7475 u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4472,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u90 Z1533 90),Z5492,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2401,Z6414,Z2401,Z2401⟩,⟨Z3341,(R Z7754 u44 44),Z3341,Z3341⟩⟩,⟨⟨Z932,Z4692,Z932,Z932⟩,⟨Z1796,Z5680,Z1796,Z1796⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6630,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3862,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R (R u87 Z1178 87) u119 119),(R (R Z5028 u15 15) u79 79),(R (R u87 Z1178 87) u119 119),(R (R u87 Z1178 87) u119 119)⟩,⟨Z2016,Z5823,Z2016,Z2016⟩,⟨(R u120 Z2899 120),(R Z7144 u64 64),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u65 Z418 65),Z4146,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1375,Z5176,Z1375,Z1375⟩,⟨Z2230,Z6193,Z2230,Z2230⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7586,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z687 78),Z4528,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5530,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2435,(R Z6474 u44 44),Z2435,Z2435⟩,⟨Z3386,(R (R Z7787 u44 44) u46 46),Z3386,Z3386⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z4912 u15 15) u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1831 4),(R Z5709 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2635,(R Z6682 u44 44),Z2635,Z2635⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3716,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 Z1043 53),(R (R Z4967 u15 15) u79 79),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1903 117),(R Z5740 u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2716 u124 124),(R Z6855 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z4050 u15 15) u79 79),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R Z1256 u26 26),(R (R (R Z5055 u15 15) u79 79) u124 124),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2065,(R Z5866 u124 124),Z2065,Z2065⟩,⟨(R u121 Z2931 121),(R Z7282 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z535,(R Z4330 u106 106),Z535,Z535⟩,⟨(R u90 Z1423 90),Z5449,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2310,Z6306,Z2310,Z2310⟩,⟨Z3230,(R Z7672 u64 64),Z3230,Z3230⟩⟩,⟨⟨(R u32 Z778 32),Z4592,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u65 Z1694 65),Z5560,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2485,Z6546,Z2485,Z2485⟩,⟨Z3470,(R (R Z7823 u44 44) u46 46),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3762,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1090,(R (R Z4996 u15 15) u79 79),Z1090,Z1090⟩,⟨Z1954,(R Z5767 u106 106),Z1954,Z1954⟩,⟨(R u117 Z2747 117),(R Z6970 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z339 4),(R (R (R Z4082 u15 15) u79 79) u106 106),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u90 Z1326 90),(R Z5135 u124 124),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u121 Z2121 121),Z5994,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 (R u90 Z2979 90) 121),(R Z7439 u44 44),(R u121 (R u90 Z2979 90) 121),(R u121 (R u90 Z2979 90) 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4380,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1495,Z5475,Z1495,Z1495⟩,⟨Z2345,Z6370,Z2345,Z2345⟩,⟨Z3293,(R Z7717 u64 64),Z3293,Z3293⟩⟩,⟨⟨Z877,(R Z4640 u124 124),Z877,Z877⟩,⟨(R Z1762 u106 106),(R Z5660 u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2501,(R Z6582 u44 44),Z2501,Z2501⟩,⟨Z3530,(R (R Z7847 u44 44) u64 64),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3823,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1127,(R (R (R Z5014 u15 15) u79 79) u106 106),Z1127,Z1127⟩,⟨Z1984,Z5800,Z1984,Z1984⟩,⟨(R u117 Z2784 117),(R Z7026 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4112 u15 15) u79 79) u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1346,(R Z5162 u124 124),Z1346,Z1346⟩,⟨(R Z2213 u44 44),Z6110,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u121 Z3039 121),(R (R Z7482 u44 44) u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z633 78),Z4491,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u90 Z1544 90),Z5498,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨Z2406,(R Z6434 u46 46),Z2406,Z2406⟩,⟨Z3355,(R (R Z7759 u44 44) u46 46),Z3355,Z3355⟩⟩,⟨⟨(R Z942 u23 23),Z4706,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1803,Z5686,Z1803,Z1803⟩,⟨Z2576,Z6642,Z2576,Z2576⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3868,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1182,(R (R (R Z5033 u15 15) u79 79) u124 124),Z1182,Z1182⟩,⟨(R Z2026 u119 119),(R Z5829 u124 124),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u120 Z2903 120),(R (R Z7169 u46 46) u64 64),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u65 Z430 65),Z4154,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1384,Z5185,Z1384,Z1384⟩,⟨Z2235,Z6206,Z2235,Z2235⟩,⟨Z3158,(R Z7617 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u78 Z691 78),(R Z4544 u124 124),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u32 Z1611 32),Z5535,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2444,(R Z6492 u64 64),Z2444,Z2444⟩,⟨Z3413,(R Z7791 u46 46),Z3413,Z3413⟩⟩,⟨⟨(R u4 Z986 4),(R (R Z4916 u15 15) u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1851 68),Z5717,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2660 u119 119),(R Z6690 u46 46),(R Z2660 u119 119),(R Z2660 u119 119)⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3684,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1002 68),(R (R Z4954 u15 15) u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1860 68),Z5724,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2666,(R (R Z6700 u46 46) u64 64),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z202 65),Z3877,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u120 (R u87 Z1212 87) 120),(R (R (R Z5039 u15 15) u79 79) u124 124),(R u120 (R u87 Z1212 87) 120),(R u120 (R u87 Z1212 87) 120)⟩,⟨Z2032,Z5838,Z2032,Z2032⟩,⟨(R u120 (R Z2908 u119 119) 120),Z7242,(R u120 (R Z2908 u119 119) 120),(R u120 (R Z2908 u119 119) 120)⟩⟩,⟨⟨(R Z462 u14 14),Z4172,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1390,(R Z5421 u106 106),Z1390,Z1390⟩,⟨Z2240,Z6238,Z2240,Z2240⟩,⟨(R (R Z3183 u46 46) u58 58),(R (R Z7629 u46 46) u64 64),(R (R Z3183 u46 46) u58 58),(R (R Z3183 u46 46) u58 58)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4556 u106 106),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u32 Z1620 32),(R Z5543 u106 106),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R Z2452 u79 79),(R Z6514 u44 44),(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3422,Z7800,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1059 117),(R (R Z4972 u15 15) u79 79),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1913 117),Z5746,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2726 53),(R Z6875 u44 44),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u78 Z268 78),(R (R Z4064 u15 15) u79 79),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u121 Z1274 121),Z5095,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2071,Z5954,Z2071,Z2071⟩,⟨(R u121 Z2936 121),(R Z7342 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z545 u79 79),Z4344,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1459,Z5456,Z1459,Z1459⟩,⟨Z2321,Z6322,Z2321,Z2321⟩,⟨(R Z3235 u64 64),(R (R Z7681 u44 44) u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z811,Z4604,Z811,Z811⟩,⟨Z1712,Z5567,Z1712,Z1712⟩,⟨Z2490,Z6557,Z2490,Z2490⟩,⟨Z3489,(R Z7831 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3780,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1105,(R (R (R Z5002 u15 15) u79 79) u106 106),Z1105,Z1105⟩,⟨Z1966,(R Z5778 u106 106),Z1966,Z1966⟩,⟨Z2753,(R Z7000 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4090 u15 15) u79 79),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u90 Z1331 90),Z5141,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R Z2131 u106 106),(R Z6014 u46 46),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z3002 57),Z7450,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4396,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1502 32),Z5482,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u78 Z2378 78),Z6390,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3319,Z7739,Z3319,Z3319⟩⟩,⟨⟨(R u90 Z895 90),Z4674,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1779,(R (R Z5669 u106 106) u124 124),Z1779,Z1779⟩,⟨Z2506,Z6602,Z2506,Z2506⟩,Z3572⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3840,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u87 Z1160 87),(R (R (R Z5020 u15 15) u79 79) u106 106),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2004,Z5810,Z2004,Z2004⟩,⟨(R u117 Z2789 117),(R (R Z7033 u46 46) u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4118 u15 15) u79 79),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1363,Z5167,Z1363,Z1363⟩,⟨Z2221,Z6138,Z2221,Z2221⟩,⟨(R (R (R Z3075 u44 44) u58 58) u64 64),(R Z7551 u64 64),(R (R (R Z3075 u44 44) u58 58) u64 64),(R (R (R Z3075 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z680 78),Z4506,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 Z1557 32),(R Z5507 u124 124),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2415,(R Z6448 u64 64),Z2415,Z2415⟩,⟨Z3375,(R Z7767 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u87 Z956 87),Z4730,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1815,(R Z5695 u124 124),Z1815,Z1815⟩,⟨Z2607,(R Z6658 u46 46),Z2607,Z2607⟩,Z3623⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3692,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1010 68),(R (R Z4958 u15 15) u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1871,(R Z5729 u124 124),Z1871,Z1871⟩,⟨Z2680,(R Z6710 u64 64),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z212 65),Z3881,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u120 Z1224 120),(R (R (R Z5044 u15 15) u79 79) u124 124),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2055 u56 56),Z5845,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2921 57),(R Z7261 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z514 u15 15),Z4188,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1394,(R Z5428 u124 124),Z1394,Z1394⟩,⟨(R (R Z2289 u106 106) u124 124),Z6254,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3204,Z7641,Z3204,Z3204⟩⟩,⟨⟨(R u78 Z700 78),(R Z4568 u106 106),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5550 u106 106),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6530 u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3428,(R Z7807 u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3739,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1067 117),(R (R Z4977 u15 15) u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1924,(R Z5754 u106 106),Z1924,Z1924⟩,⟨(R u53 Z2731 53),(R Z6900 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4068 u15 15) u79 79),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u121 Z1280 121),Z5108,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2078,Z5970,Z2078,Z2078⟩,⟨(R u121 Z2940 121),(R Z7390 u44 44),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4352,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1471,Z5462,Z1471,Z1471⟩,⟨Z2326,Z6342,Z2326,Z2326⟩,⟨Z3247,(R Z7687 u64 64),Z3247,Z3247⟩⟩,⟨⟨(R u1 Z828 1),Z4620,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1729,(R Z5574 u124 124),Z1729,Z1729⟩,⟨Z2494,(R Z6565 u64 64),Z2494,Z2494⟩,⟨Z3498,(R (R Z7836 u44 44) u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3787,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1116,(R (R Z5006 u15 15) u79 79),Z1116,Z1116⟩,⟨Z1973,(R Z5788 u106 106),Z1973,Z1973⟩,⟨(R u53 Z2761 53),Z7013,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4096 u15 15) u79 79),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u90 Z1336 90),(R Z5149 u106 106),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R (R Z2160 u44 44) u58 58),Z6042,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u57 Z3012 57),(R Z7460 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z619,Z4416,Z619,Z619⟩,⟨(R (R Z1525 u14 14) u26 26),Z5488,(R (R Z1525 u14 14) u26 26),(R (R Z1525 u14 14) u26 26)⟩,⟨(R u78 Z2390 78),Z6406,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3331,(R Z7747 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u90 Z908 90),Z4689,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1789,Z5674,Z1789,Z1789⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6618,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3859,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u87 Z1169 87),(R (R Z5024 u15 15) u79 79),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2010,Z5817,Z2010,Z2010⟩,⟨(R u120 Z2896 120),Z7134,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u1 Z398 1),Z4134,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1372,Z5172,Z1372,Z1372⟩,⟨Z2225,Z6170,Z2225,Z2225⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7576,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z684 78),Z4520,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1592,Z5524,Z1592,Z1592⟩,⟨Z2430,Z6458,Z2430,Z2430⟩,⟨Z3382,(R Z7781 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z970,(R (R Z4909 u15 15) u79 79),Z970,Z970⟩,⟨(R u4 Z1822 4),(R Z5705 u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2613,(R (R Z6674 u44 44) u46 46),Z2613,Z2613⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3710,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1016 68),(R (R (R Z4963 u15 15) u79 79) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1888 53),Z5736,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u120 Z2699 120),(R Z6844 u46 46),(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u65 Z219 65),Z3885,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u57 Z1251 57),(R (R Z5049 u15 15) u79 79),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2061,Z5856,Z2061,Z2061⟩,⟨(R u57 Z2928 57),Z7275,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z519 u15 15),Z4324,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u32 Z1413 32),Z5446,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R Z2293 u124 124),Z6294,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3208,(R Z7655 u44 44),Z3208,Z3208⟩⟩,⟨⟨(R u78 Z704 78),(R Z4584 u106 106),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1680,(R Z5556 u124 124),Z1680,Z1680⟩,⟨Z2482,Z6538,Z2482,Z2482⟩,⟨Z3445,(R Z7816 u64 64),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3759,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1082,(R (R Z4993 u15 15) u79 79),Z1082,Z1082⟩,⟨(R Z1949 u46 46),(R Z5763 u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2738 117),Z6943,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z329 u79 79),(R (R Z4078 u15 15) u79 79),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u90 Z1320 90),Z5130,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u57 Z2093 57),Z5986,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2944 121),(R Z7429 u44 44),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4366,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1479,(R (R Z5470 u106 106) u124 124),Z1479,Z1479⟩,⟨Z2336,Z6361,Z2336,Z2336⟩,⟨(R Z3261 u119 119),Z7699,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R u65 Z851 65),Z4630,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1750,Z5586,Z1750,Z1750⟩,⟨Z2498,Z6574,Z2498,Z2498⟩,⟨Z3505,(R Z7842 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3803,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1124,(R (R Z5011 u15 15) u79 79),Z1124,Z1124⟩,⟨Z1977,Z5795,Z1977,Z1977⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z7021 u64 64),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4102 u15 15) u79 79),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u90 Z1340 90),Z5157,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2207,Z6078,Z2207,Z2207⟩,⟨(R u121 Z3036 121),Z7476,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z4476 u106 106),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u78 Z1534 78),Z5493,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2402,Z6418,Z2402,Z2402⟩,⟨Z3351,(R Z7755 u46 46),Z3351,Z3351⟩⟩,⟨⟨(R Z938 u23 23),(R Z4700 u124 124),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1797,Z5681,Z1797,Z1797⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6633 u44 44),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3595⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3863,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R (R u87 Z1179 87) u119 119),(R (R Z5029 u15 15) u79 79),(R (R u87 Z1179 87) u119 119),(R (R u87 Z1179 87) u119 119)⟩,⟨Z2018,(R Z5825 u124 124),Z2018,Z2018⟩,⟨(R u120 Z2900 120),(R Z7153 u44 44),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u65 Z424 65),Z4148,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1376,Z5177,Z1376,Z1376⟩,⟨Z2232,Z6194,Z2232,Z2232⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7587 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z688 78),Z4530,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u32 Z1607 32),Z5531,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2438,(R Z6478 u46 46),Z2438,Z2438⟩,⟨Z3388,(R Z7788 u44 44),Z3388,Z3388⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z4913 u15 15) u79 79),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1834 4),(R Z5710 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2639,(R (R Z6685 u44 44) u64 64),Z2639,Z2639⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3718,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1044 u23 23),(R (R Z4968 u15 15) u79 79),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u117 Z1905 117),Z5741,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2721 53),(R Z6864 u44 44),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4052 u15 15) u79 79),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5056 u15 15) u79 79),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u120 Z2066 120),(R Z5867 u124 124),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u121 Z2932 121),(R Z7287 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4332 u106 106),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z5451 u124 124),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R Z2316 u46 46),Z6309,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3231,(R Z7673 u44 44),Z3231,Z3231⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4596,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u65 Z1698 65),(R Z5563 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2486,(R Z6549 u44 44),Z2486,Z2486⟩,⟨Z3471,(R Z7824 u44 44),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3763,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1093,(R (R Z4997 u15 15) u79 79),Z1093,Z1093⟩,⟨Z1957,(R Z5768 u106 106),Z1957,Z1957⟩,⟨(R u117 Z2748 117),(R Z6981 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R Z4084 u15 15) u79 79) u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u90 Z1327 90),Z5136,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u121 Z2123 121),Z5998,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 (R u90 Z2981 90) 121),(R Z7440 u46 46),(R u121 (R u90 Z2981 90) 121),(R u121 (R u90 Z2981 90) 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4382 u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1496,(R Z5478 u124 124),Z1496,Z1496⟩,⟨Z2346,Z6374,Z2346,Z2346⟩,⟨(R u120 Z3298 120),(R Z7722 u64 64),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R Z885 u26 26),Z4647,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1763 u106 106),Z5661,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2502,Z6594,Z2502,Z2502⟩,⟨Z3531,(R (R Z7848 u44 44) u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3830,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1128,(R (R (R Z5015 u15 15) u79 79) u106 106),Z1128,Z1128⟩,⟨Z1986,Z5801,Z1986,Z1986⟩,⟨(R u117 Z2785 117),(R (R Z7027 u44 44) u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4113 u15 15) u79 79),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1347,Z5163,Z1347,Z1347⟩,⟨Z2216,Z6118,Z2216,Z2216⟩,⟨(R u121 Z3040 121),(R Z7483 u46 46),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u78 Z634 78),Z4494,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u90 (R u78 Z1545 78) 90),(R Z5500 u124 124),(R u90 (R u78 Z1545 78) 90),(R u90 (R u78 Z1545 78) 90)⟩,⟨Z2407,(R Z6436 u46 46),Z2407,Z2407⟩,⟨Z3357,(R Z7760 u44 44),Z3357,Z3357⟩⟩,⟨⟨(R u87 Z944 87),Z4708,(R u87 Z944 87),(R u87 Z944 87)⟩,⟨Z1805,Z5687,Z1805,Z1805⟩,⟨(R Z2581 u58 58),Z6646,(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3873,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u32 Z1196 32),(R (R Z5034 u15 15) u79 79),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R Z2027 u119 119),Z5830,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u120 Z2904 120),(R Z7171 u64 64),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u65 Z431 65),Z4156,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1385,Z5186,Z1385,Z1385⟩,⟨Z2236,(R Z6214 u44 44),Z2236,Z2236⟩,⟨(R (R (R Z3179 u46 46) u58 58) u64 64),(R Z7622 u64 64),(R (R (R Z3179 u46 46) u58 58) u64 64),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z692 78),Z4546,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u32 Z1612 32),Z5536,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2448,Z6493,Z2448,Z2448⟩,⟨Z3415,(R (R Z7793 u46 46) u64 64),Z3415,Z3415⟩⟩,⟨⟨(R u4 Z987 4),(R (R (R Z4918 u15 15) u79 79) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1853 68),Z5718,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2661 u119 119),(R Z6692 u46 46),(R Z2661 u119 119),(R Z2661 u119 119)⟩,Z3651⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37010 ok37010)
