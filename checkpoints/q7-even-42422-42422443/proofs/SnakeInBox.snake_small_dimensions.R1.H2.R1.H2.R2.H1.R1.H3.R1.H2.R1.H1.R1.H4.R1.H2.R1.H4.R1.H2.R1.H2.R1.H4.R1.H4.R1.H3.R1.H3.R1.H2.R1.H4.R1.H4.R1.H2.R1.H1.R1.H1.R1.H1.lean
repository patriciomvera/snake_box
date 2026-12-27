import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s34476 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178813) (lf 7305739403486046912544) (lf 90117)) (node (lf 3288670247) (lf 1117019160351539302) (lf 3288670247) (lf 3288670247)) (node (lf 7047028807) (lf 1044959917515800588) (lf 7047028807) (lf 7047028807)) (node (lf 2056429) (lf 999881590177972238) (lf 2056429) (lf 2056429))) (node (node (lf 1646725) (lf 3457393) (lf 8560145024297365651492) (lf 1646725)) (node (lf 91277957943850287122169870) (lf 8855274920576303972398) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62128917192777) (lf 1022418281220735008) (lf 62128917192777) (lf 62128917192777)) (node (lf 9445818464107210014896) (lf 6789077440436839301140) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12013707411) (lf 1080959577006932014) (lf 1044931877553176624) (lf 12013707411)) (node (lf 1098979476296319124) (lf 1135026964945403994) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12691900407449987383320) (lf 17181925436) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 136905775456473) (lf 999883789738131478) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10738679948) (lf 112159112331340) (lf 999906882167013438) (lf 10738679948)) (node (lf 4228341807) (lf 1117004865827799116) (lf 4228341807) (lf 4228341807)) (node (lf 140752589668512) (lf 7969732107153134878732) (lf 140752589668512) (lf 140752589668512)) (node (lf 17249018081) (lf 1044957169407819798) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1138823) (lf 3342663) (lf 8560145022098342395936) (lf 1138823)) (node (lf 12416589993) (lf 8855220876281263800364) (lf 12416589993) (lf 12416589993)) (node (lf 6107521091) (lf 124804099964942) (lf 6107521091) (lf 6107521091)) (node (lf 7584194637) (lf 720654011879129102) (lf 7584194637) (lf 7584194637))) (node (node (lf 11476787339) (lf 3416479) (lf 8560118003799113007142) (lf 11476787339)) (node (lf 7010555477762724118670) (lf 9298140893534214635566) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14430134467) (lf 1022424878559035428) (lf 14430134467) (lf 14430134467)) (node (lf 2023669) (lf 1153009475469443092) (lf 2023669) (lf 2023669))) (node (node (lf 12147957909) (lf 123157382692869) (lf 855785090444673080) (lf 12147957909)) (node (lf 12819161239) (lf 1144040761269928038) (lf 12819161239) (lf 12819161239)) (node (lf 9150593986187843141784) (lf 140754334302278) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 9445854496202495295672) (lf 999889287296352278) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1288063580033433614) (lf 117656804687958) (lf 140752388079678) (lf 1288063580033433614)) (node (lf 17248542905) (lf 9371981935014948159574) (lf 17248542905) (lf 17248542905)) (node (lf 108203214782563297027211302) (lf 7231952416195958210572) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3195149) (lf 999895884634652698) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1351813) (lf 3277145) (lf 140748226428960) (lf 1351813)) (node (lf 12550758539) (lf 9371783753541599313964) (lf 12550758539) (lf 12550758539)) (node (lf 51132727140421) (lf 1044959918052671508) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584211047) (lf 8560117990604973473806) (lf 7584211047) (lf 7584211047))) (node (node (lf 7527046280383705464964) (lf 98967590314028) (lf 122056931508262) (lf 7527046280383705464964)) (node (lf 11216124826914795094032) (lf 9372062977818008420398) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 134154915709076) (lf 1044959919260631078) (lf 134154915709076) (lf 134154915709076)) (node (lf 8121131109) (lf 972858889278554132) (lf 8121131109) (lf 8121131109))) (node (node (lf 2214797333) (lf 138550545711111) (lf 140749837140024) (lf 2214797333)) (node (lf 1405189058262794264) (lf 9150548933142830039098) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 68725987057755) (lf 17181728860) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852565098911132447113276) (lf 8560117995003019984918) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12013887651) (lf 1080983766262743130) (lf 1044943972181180486) (lf 12013887651)) (node (lf 13356277955) (lf 1035951066443448416) (lf 13356277955) (lf 13356277955)) (node (lf 62129454243881) (lf 8560172032700990390284) (lf 62129454243881) (lf 62129454243881)) (node (lf 3359007) (lf 8560145018799807512602) (lf 3359007) (lf 3359007)))) (node (node (node (lf 335877) (lf 3375461) (lf 999895885305741348) (lf 335877)) (node (lf 130303739076749) (lf 9371954890327439704108) (lf 130303739076749) (lf 130303739076749)) (node (lf 13624729743) (lf 1022405086678351898) (lf 13624729743) (lf 13624729743)) (node (lf 1974385) (lf 8560172033800502018062) (lf 1974385) (lf 1974385))) (node (node (lf 3288604689) (lf 1116987274514333740) (lf 140749300006960) (lf 3288604689)) (node (lf 1482931) (lf 1035940076561678412) (lf 1482931) (lf 1482931)) (node (lf 118211661586583) (lf 124806918438968) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130791) (lf 1044916484390387732) (lf 16712130791) (lf 16712130791))) (node (node (lf 7969822190145161576596) (lf 102263641899066) (lf 118753162035260) (lf 7969822190145161576596)) (node (lf 33539064487963) (lf 8855473085556978401338) (lf 33539064487963) (lf 33539064487963)) (node (lf 1843297) (lf 999881590043754508) (lf 1843297) (lf 1843297)) (node (lf 9445881521099734106334) (lf 7305793441184017317910) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10846892702916925472774) (lf 1144037459110920199) (lf 140752388292696) (lf 10846892702916925472774)) (node (lf 12027736542807803314182) (lf 9298276032309361573990) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1117024664621465768) (lf 5534689832924518449166) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3440943) (lf 8560027928508030550048) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 155655) (lf 3547567) (lf 1153022670414479392) (lf 155655)) (node (lf 3825541157) (lf 1144040758250029158) (lf 3825541157) (lf 3825541157)) (node (lf 5973352521) (lf 1022399588314824718) (lf 5973352521) (lf 5973352521)) (node (lf 2056431) (lf 6493947546356924235790) (lf 2056431) (lf 2056431))) (node (node (lf 1384601) (lf 3424627) (lf 999907979933827108) (lf 1384601)) (node (lf 105015240155307) (lf 8265060175009817395246) (lf 105015240155307) (lf 105015240155307)) (node (lf 12396716465226405969936) (lf 124805307826208) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1153054011597586608) (lf 7969669061156398088212) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 14161207443) (lf 1135002772669693998) (lf 1153040263674527792) (lf 14161207443)) (node (lf 12819308723) (lf 1080987067951743072) (lf 12819308723) (lf 12819308723)) (node (lf 14564384921) (lf 1022425980218163268) (lf 14564384921) (lf 14564384921)) (node (lf 136905641238745) (lf 6125039690877872898070) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 2214813711) (lf 1035940073541779532) (lf 104459779309630) (lf 2214813711)) (node (lf 1564859) (lf 9371981929517390020684) (lf 1564859) (lf 1564859)) (node (lf 1892579) (lf 747674510131773452) (lf 1892579) (lf 1892579)) (node (lf 3326211) (lf 7010483408616565243930) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335435) (lf 3490125) (lf 882793494069411872) (lf 1335435)) (node (lf 1400875) (lf 918833291573428268) (lf 1400875) (lf 1400875)) (node (lf 13758980291) (lf 140754333843470) (lf 13758980291) (lf 13758980291)) (node (lf 7315693613) (lf 8560027918612425900046) (lf 7315693613) (lf 7315693613))) (node (node (lf 7453250302387237781643) (lf 3539325) (lf 1044926379994873894) (lf 7453250302387237781643)) (node (lf 8781505959783715618958) (lf 1035923578652753966) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14564352197) (lf 124805576359972) (lf 14564352197) (lf 14564352197)) (node (lf 2056439) (lf 1153011674492731412) (lf 2056439) (lf 2056439))) (node (node (lf 1237015) (lf 12080414725) (lf 882806687403638840) (lf 1237015)) (node (lf 855785096216887446) (lf 1135043457619820664) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 12765696388745191374874) (lf 15235530832) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1007675) (lf 999890386807996438) (lf 1007675) (lf 1007675))) (node (node (lf 1297089471455625232) (lf 1080981565829988359) (lf 122058944675908) (lf 1297089471455625232)) (node (lf 12416589985) (lf 1008926170010091610) (lf 12416589985) (lf 12416589985)) (node (lf 131407143297191) (lf 1153022669072302092) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326221) (lf 999900282681229338) (lf 3326221) (lf 3326221)))) (node (node (node (lf 188423) (lf 3391835) (lf 1153040262600785952) (lf 188423)) (node (lf 33538393350181) (lf 8855355984270085161004) (lf 33538393350181) (lf 33538393350181)) (node (lf 100344237589254090412032012) (lf 1022405086409916438) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449927727) (lf 972855590743670798) (lf 7449927727) (lf 7449927727))) (node (node (lf 9961448974183116652550) (lf 963864887183458348) (lf 828759092486406192) (lf 9961448974183116652550)) (node (lf 11879702697) (lf 981886985428484154) (lf 11879702697) (lf 11879702697)) (node (lf 12618104419557713788950) (lf 124806381404208) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16712114357) (lf 140747420958740) (lf 16712114357) (lf 16712114357))) (node (node (lf 5972959257) (lf 139650057355271) (lf 882809985133166652) (lf 5972959257)) (node (lf 16711622837) (lf 8855419042361449857082) (lf 16711622837) (lf 16711622837)) (node (lf 1567320846489067610) (lf 17181925598) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 140754468946164) (lf 972859988790181910) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 10773096719422698307588) (lf 1135026961925505114) (lf 1153049061244076102) (lf 10773096719422698307588)) (node (lf 8338874188302428700867) (lf 8855473106447699329120) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66528037642313) (lf 76971988615180) (lf 66528037642313) (lf 66528037642313)) (node (lf 3244321) (lf 1044919782925271066) (lf 3244321) (lf 3244321)))) (node (node (node (lf 335897) (lf 3359079) (lf 828752497564123172) (lf 335897)) (node (lf 1062946280693907596) (lf 9371981911925203976236) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040648847) (lf 1022424877887946778) (lf 16040648847) (lf 16040648847)) (node (lf 13577312605488510992464) (lf 972855590743834638) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10805715087) (lf 1144008871808172039) (lf 999903582692556848) (lf 10805715087)) (node (lf 1532083) (lf 1144026467618766924) (lf 1532083) (lf 1532083)) (node (lf 9076798002144061571270) (lf 1044959920468590648) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114783959) (lf 1044916484390486036) (lf 17114783959) (lf 17114783959))) (node (node (lf 14698111123) (lf 1116994971229945914) (lf 17180524604) (lf 14698111123)) (node (lf 94905178115550791936065562) (lf 9372062984415078187066) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332287299617) (lf 6051252709085342334988) (lf 53332287299617) (lf 53332287299617)) (node (lf 9408965512754617893054) (lf 891795194960723990) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 11342766243) (lf 131950321729636) (lf 140753059430504) (lf 11342766243)) (node (lf 14430052551) (lf 1022395190134030348) (lf 14430052551) (lf 14430052551)) (node (lf 1117024664621220008) (lf 1153002877996924942) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3260721) (lf 1153012774809681952) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 286731) (lf 3260741) (lf 972865486348320800) (lf 286731)) (node (lf 7046897705) (lf 1144046255808168048) (lf 7046897705) (lf 7046897705)) (node (lf 14564270279) (lf 1022408384407977998) (lf 14564270279) (lf 14564270279)) (node (lf 1859755) (lf 999883789201260558) (lf 1859755) (lf 1859755))) (node (node (lf 1138699) (lf 3424633) (lf 140748494962724) (lf 1138699)) (node (lf 131403519221927) (lf 9371864819434403758126) (lf 131403519221927) (lf 131403519221927)) (node (lf 1728595) (lf 138003608764448) (lf 1728595) (lf 1728595)) (node (lf 958515) (lf 999883789603913748) (lf 958515) (lf 958515))) (node (node (lf 1220629) (lf 112162266718284) (lf 140752387964976) (lf 1220629)) (node (lf 12819308695) (lf 126455917625444) (lf 12819308695) (lf 12819308695)) (node (lf 136903762043033) (lf 1044959921273897028) (lf 136903762043033) (lf 136903762043033)) (node (lf 141303956185273) (lf 7010483406417541988374) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 4228128783) (lf 1117004866834595916) (lf 972881979291402302) (lf 4228128783)) (node (lf 2089151) (lf 8855419057754612645974) (lf 2089151) (lf 2089151)) (node (lf 59930162274341) (lf 7010555458514021908492) (lf 59930162274341) (lf 59930162274341)) (node (lf 3383707) (lf 999887088541499418) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597603) (lf 3293521) (lf 891800692518862880) (lf 1597603)) (node (lf 11745468587) (lf 98967590043692) (lf 11745468587) (lf 11745468587)) (node (lf 1794251) (lf 1022407285298987028) (lf 1794251) (lf 1794251)) (node (lf 16980517101) (lf 792711603769704462) (lf 16980517101) (lf 16980517101))) (node (node (lf 9887797121270128132100) (lf 3441023) (lf 1153025969352065062) (lf 9887797121270128132100)) (node (lf 26941189365777) (lf 1144009971320258606) (lf 26941189365777) (lf 26941189365777)) (node (lf 14564237461) (lf 140754334023716) (lf 14564237461) (lf 14564237461)) (node (lf 2056403) (lf 792714904452071444) (lf 2056403) (lf 2056403))) (node (node (lf 14429659287) (lf 126455917895782) (lf 999907981276004408) (lf 14429659287)) (node (lf 1107989974287171734) (lf 8265060181606887161914) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 122610245066907) (lf 124809066020952) (lf 122610245066907) (lf 122610245066907)) (node (lf 2056379) (lf 7010555464011580047382) (lf 2056379) (lf 2056379))) (node (node (lf 1843361) (lf 1135024762902249558) (lf 140750642446404) (lf 1843361)) (node (lf 104465954111648) (lf 1080983764853358682) (lf 104465954111648) (lf 104465954111648)) (node (lf 8781695141208057757862) (lf 76971988451340) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3227925) (lf 972862187813437466) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1237127) (lf 3539291) (lf 1044957170078908448) (lf 1237127)) (node (lf 90673421184014633310388236) (lf 9371909854331165917228) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 130305886822541) (lf 1022425977131155478) (lf 130305886822541) (lf 130305886822541)) (node (lf 1974511) (lf 140747018305550) (lf 1974511) (lf 1974511))) (node (node (lf 1187857) (lf 94566926286892) (lf 855780690384879664) (lf 1187857)) (node (lf 11879686289) (lf 1080966177230815290) (lf 11879686289) (lf 11879686289)) (node (lf 119311441748119) (lf 124806381568048) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023543) (lf 1153025968144105492) (lf 2023543) (lf 2023543))) (node (node (lf 12416393367) (lf 963872583764852794) (lf 104459779162172) (lf 12416393367)) (node (lf 12416622761) (lf 1008908577824047162) (lf 12416622761) (lf 12416622761)) (node (lf 140202833862875) (lf 1152999579327774732) (lf 140202833862875) (lf 140202833862875)) (node (lf 14093884496544902529086) (lf 140747555176470) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6641602578041397330052) (lf 123154228609120) (lf 14898921552) (lf 6641602578041397330052)) (node (lf 13490495683) (lf 1135033558256894052) (lf 13490495683) (lf 13490495683)) (node (lf 136905372803303) (lf 972854491500707852) (lf 136905372803303) (lf 136905372803303)) (node (lf 3195173) (lf 122056126201882) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1106053) (lf 3359083) (lf 90165322678308) (lf 1106053)) (node (lf 26941189349415) (lf 837768498414829614) (lf 26941189349415) (lf 26941189349415)) (node (lf 130855441318030) (lf 138003608715290) (lf 130855441318030) (lf 130855441318030)) (node (lf 13577312604388730732592) (lf 8560262105793049591822) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 11879587985) (lf 918829990555516974) (lf 882802290162434096) (lf 11879587985)) (node (lf 12550824083) (lf 1117010367412633686) (lf 12550824083) (lf 12550824083)) (node (lf 1777753) (lf 124807857881148) (lf 1777753) (lf 1777753)) (node (lf 2023639) (lf 1153049057888632852) (lf 2023639) (lf 2023639))) (node (node (lf 981886983751221386) (lf 1144016568389681157) (lf 140751984590908) (lf 981886983751221386)) (node (lf 1126004372998078634) (lf 9150566957436944203852) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1585320401054597152) (lf 7969714092754625363980) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 17249067249) (lf 122055857668118) (lf 17249067249) (lf 17249067249))) (node (node (lf 15503532199) (lf 136347495727111) (lf 15503532199) (lf 15503532199)) (node (lf 15503777987) (lf 1022407284762116108) (lf 15503777987) (lf 15503777987)) (node (lf 909387) (lf 6493929531958414721038) (lf 909387) (lf 909387)) (node (lf 3227961) (lf 7231916398394055458848) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 548899) (lf 3211591) (lf 855771895499833376) (lf 548899)) (node (lf 15637749927) (lf 1144052852743716988) (lf 15637749927) (lf 15637749927)) (node (lf 15638143177) (lf 1022424877082640398) (lf 15638143177) (lf 15638143177)) (node (lf 9224444023323630321834) (lf 720654009731645454) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10403029131) (lf 3187075) (lf 792724797909237798) (lf 10403029131)) (node (lf 96218744414351) (lf 9371909855430677545006) (lf 96218744414351) (lf 96218744414351)) (node (lf 1794259) (lf 1022408385884373028) (lf 1794259) (lf 1794259)) (node (lf 811091) (lf 720657309608706068) (lf 811091) (lf 811091))) (node (node (lf 10268876947) (lf 117659824857174) (lf 101161244262456) (lf 10268876947)) (node (lf 16577405079) (lf 139650057355364) (lf 16577405079) (lf 16577405079)) (node (lf 16711885001) (lf 124807858061382) (lf 16711885001) (lf 16711885001)) (node (lf 9445854497302812360888) (lf 720658409925640214) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 4228046863) (lf 981902375571374166) (lf 122058542121022) (lf 4228046863)) (node (lf 140200551866543) (lf 9371954913417183887446) (lf 140200551866543) (lf 140200551866543)) (node (lf 1892455) (lf 792710506405560332) (lf 1892455) (lf 1892455)) (node (lf 3260681) (lf 999890387076431898) (lf 3260681) (lf 3260681)))) (node (node (node (lf 303109) (lf 3490135) (lf 972865486348484640) (lf 303109)) (node (lf 11745452195) (lf 1135006073687605292) (lf 11745452195) (lf 11745452195)) (node (lf 1679437) (lf 1022425976996937748) (lf 1679437) (lf 1679437)) (node (lf 16980484269) (lf 999895883829346318) (lf 16980484269) (lf 16980484269))) (node (node (lf 13758472331) (lf 117656804573189) (lf 91265639776294) (lf 13758472331)) (node (lf 62125695672361) (lf 9371981913024715604014) (lf 62125695672361) (lf 62125695672361)) (node (lf 118761350267028) (lf 1022424878693253158) (lf 118761350267028) (lf 118761350267028)) (node (lf 1728691) (lf 999900282278576148) (lf 1728691) (lf 1728691))) (node (node (lf 1677910037) (lf 136351522422791) (lf 140749837041720) (lf 1677910037)) (node (lf 171531867463720) (lf 9371864826031473524794) (lf 171531867463720) (lf 171531867463720)) (node (lf 1126021967331803290) (lf 140754334449752) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 14020088513050675347548) (lf 828744798835245078) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 11476967587) (lf 119855693725786) (lf 140750776565830) (lf 11476967587)) (node (lf 1153025970560958624) (lf 9298194960918998990938) (lf 1153025970560958624) (lf 1153025970560958624)) (node (lf 62129454243941) (lf 999903580276637708) (lf 62129454243941) (lf 62129454243941)) (node (lf 3162391) (lf 855768596964950042) (lf 3162391) (lf 3162391)))) (node (node (node (lf 139271) (lf 3375457) (lf 6789194542823244169252) (lf 139271)) (node (lf 95119232770189) (lf 9298140892434703007788) (lf 95119232770189) (lf 95119232770189)) (node (lf 129756131049612) (lf 124809469149206) (lf 129756131049612) (lf 129756131049612)) (node (lf 16040911023) (lf 999903580410855438) (lf 16040911023) (lf 16040911023))) (node (node (lf 5435957263) (lf 1035922481355735084) (lf 972874282441343024) (lf 5435957263)) (node (lf 8855234388183685070992) (lf 963882482523619404) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 135804250415303) (lf 1044959919931719728) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523800679) (lf 999907978860085268) (lf 8523800679) (lf 8523800679))) (node (node (lf 14563877013) (lf 981886979388424199) (lf 122058944577596) (lf 14563877013)) (node (lf 1531963) (lf 1080966172667314234) (lf 1531963) (lf 1531963)) (node (lf 140202699612375) (lf 6051207673089068548108) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304358953183) (lf 855766398747000854) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 810742502202318980) (lf 1080987064797626464) (lf 140753058463824) (lf 810742502202318980)) (node (lf 1630279) (lf 1144052852273938532) (lf 1630279) (lf 1630279)) (node (lf 136904835915945) (lf 1044912086343974924) (lf 136904835915945) (lf 136904835915945)) (node (lf 3162407) (lf 6493992592248802672672) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1646727) (lf 3285391) (lf 1044925280483246116) (lf 1646727)) (node (lf 25841409253391) (lf 1080962878293278766) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750395977) (lf 1022408385615937568) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057856689) (lf 140747018567694) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1812111379) (lf 1008901980485435399) (lf 1153030368069730352) (lf 1812111379)) (node (lf 134702591025317) (lf 119858847842394) (lf 134702591025317) (lf 134702591025317)) (node (lf 66526963769417) (lf 15235530812) (lf 66526963769417) (lf 66526963769417)) (node (lf 13872496543863466164280) (lf 7010456384819777716246) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10805747853) (lf 963882479503720524) (lf 127558247841852) (lf 10805747853)) (node (lf 68723570860077) (lf 8855446073854818779212) (lf 68723570860077) (lf 68723570860077)) (node (lf 141302345441441) (lf 7010501415318493364236) (lf 141302345441441) (lf 141302345441441)) (node (lf 17249050865) (lf 8560262110191096102934) (lf 17249050865) (lf 17249050865))) (node (node (lf 15503581351) (lf 139647037456484) (lf 15503581351) (lf 15503581351)) (node (lf 1646665) (lf 124803965648908) (lf 1646665) (lf 1646665)) (node (lf 614443) (lf 7305586271203111387150) (lf 614443) (lf 614443)) (node (lf 3359035) (lf 999895885037305888) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155653) (lf 3195197) (lf 828750297735561248) (lf 155653)) (node (lf 3825541159) (lf 1117019160485757030) (lf 3825541159) (lf 3825541159)) (node (lf 5436416069) (lf 140752723214348) (lf 5436416069) (lf 5436416069)) (node (lf 1941707) (lf 8559964868217642598414) (lf 1941707) (lf 1941707))) (node (node (lf 1253521) (lf 3482023) (lf 1153025969217847332) (lf 1253521)) (node (lf 91277957943850287122137102) (lf 9150422825756193669166) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 62128917192721) (lf 124805307662368) (lf 62128917192721) (lf 62128917192721)) (node (lf 1085498367919587504) (lf 675621311992741908) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14161191059) (lf 1080959575597105159) (lf 140749300170800) (lf 14161191059)) (node (lf 9002839869819446395028) (lf 1144034164200161370) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101272279) (lf 122058542178366) (lf 15101272279) (lf 15101272279)) (node (lf 136905775325369) (lf 8559982887014198624278) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10335977612) (lf 112156897542151) (lf 999907981678657598) (lf 10335977612)) (node (lf 69823216705583) (lf 1135019264605716556) (lf 69823216705583) (lf 69823216705583)) (node (lf 140752589619360) (lf 999889286625263628) (lf 140752589619360) (lf 140752589619360)) (node (lf 17248952545) (lf 140752387751958) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1204359) (lf 3195211) (lf 1153025968949411872) (lf 1204359)) (node (lf 15637815465) (lf 9297942734051098345516) (lf 15637815465) (lf 15637815465)) (node (lf 6107521035) (lf 138003608616974) (lf 6107521035) (lf 6107521035)) (node (lf 7584194605) (lf 999887087736193038) (lf 7584194605) (lf 7584194605))) (node (node (lf 13624270987) (lf 3441021) (lf 1153022670817132582) (lf 13624270987)) (node (lf 8781505959783715651750) (lf 9371927869829187059758) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134419) (lf 1022425978070679588) (lf 14430134419) (lf 14430134419)) (node (lf 2007267) (lf 6789140490831622602772) (lf 2007267) (lf 2007267))) (node (node (lf 1253525) (lf 123157382996064) (lf 999903583229427768) (lf 1253525)) (node (lf 16577454247) (lf 1117024661063794800) (lf 16577454247) (lf 16577454247)) (node (lf 1794139) (lf 124809065988176) (lf 1794139) (lf 1794139)) (node (lf 1024123) (lf 8560027923010472411158) (lf 1024123) (lf 1024123))) (node (node (lf 1318945) (lf 1035945570965700694) (lf 1153049060707205182) (lf 1318945)) (node (lf 12819243169) (lf 9298239994716249522262) (lf 12819243169) (lf 12819243169)) (node (lf 131407277777063) (lf 828739302619283468) (lf 131407277777063) (lf 131407277777063)) (node (lf 3244301) (lf 8560081968405024210970) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1613957) (lf 3293529) (lf 972865486616985632) (lf 1613957)) (node (lf 6862972516324592599178) (lf 8043699245025388494892) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388872717) (lf 140752723279892) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523751535) (lf 1153022669206519822) (lf 8523751535) (lf 8523751535))) (node (node (lf 1171471) (lf 98967589584903) (lf 1044926379995136038) (lf 1171471)) (node (lf 11216124826914660876304) (lf 9372080992216517935150) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1761367) (lf 140752723427366) (lf 1761367) (lf 1761367)) (node (lf 8389566565) (lf 81370034962452) (lf 8389566565) (lf 8389566565))) (node (node (lf 3825410069) (lf 138550545801340) (lf 1044957171689521208) (lf 3825410069)) (node (lf 1515701) (lf 9298122885732774887482) (lf 1515701) (lf 1515701)) (node (lf 68725718605901) (lf 17181925468) (lf 68725718605901) (lf 68725718605901)) (node (lf 141304224719085) (lf 1153022669743390742) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8338730055520019054755) (lf 1080983766396960858) (lf 140750776664134) (lf 8338730055520019054755)) (node (lf 13624713411) (lf 1080987063388242016) (lf 13624713411) (lf 13624713411)) (node (lf 66528037642341) (lf 1153029266142167052) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490079) (lf 1153025968546758682) (lf 3490079) (lf 3490079)))) (node (node (node (lf 204817) (lf 3391845) (lf 8560081973902582349860) (lf 204817)) (node (lf 792728653582860428) (lf 1080958476085919788) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966939791) (lf 1022407285701640218) (lf 14966939791) (lf 14966939791)) (node (lf 62129856716849) (lf 1153029266276384782) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5436088337) (lf 1135001673023848492) (lf 855780691592855600) (lf 5436088337)) (node (lf 12550840499) (lf 1080976072835465292) (lf 12550840499) (lf 12550840499)) (node (lf 122609976533143) (lf 1022435875017654328) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712130775) (lf 140747421122580) (lf 16712130775) (lf 16712130775))) (node (node (lf 1269787) (lf 1080966174076698682) (lf 6174670908) (lf 1269787)) (node (lf 94905178124558541550665770) (lf 9298239979323086733370) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332555800657) (lf 1153003977374351372) (lf 53332555800657) (lf 53332555800657)) (node (lf 9445881521099734106302) (lf 882787995705966614) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10847144904496058220550) (lf 1144037459715145824) (lf 127558247841884) (lf 10847144904496058220550)) (node (lf 98531217821732469624815622) (lf 9372063008604333998182) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1080992019110232232) (lf 7010429358823966933006) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3457327) (lf 1153011675298037792) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 286727) (lf 3178821) (lf 855771894291857440) (lf 286727)) (node (lf 7046766629) (lf 1135039056419192944) (lf 7046766629) (lf 7046766629)) (node (lf 7047094345) (lf 1022401787338113038) (lf 7047094345) (lf 7047094345)) (node (lf 1958091) (lf 693632411967373326) (lf 1958091) (lf 1958091))) (node (node (lf 1646745) (lf 3252619) (lf 1044925280483409956) (lf 1646745)) (node (lf 97318524510351) (lf 918829988206706734) (lf 97318524510351) (lf 97318524510351)) (node (lf 12396716473473078755344) (lf 1022435873407041568) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 974965) (lf 999881590580625428) (lf 974965) (lf 974965))) (node (node (lf 12013756563) (lf 1144009971924451374) (lf 122057602596912) (lf 12013756563)) (node (lf 12416606375) (lf 1117015864970772576) (lf 12416606375) (lf 12416606375)) (node (lf 123709622509769) (lf 124807723745348) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905641238713) (lf 6493974572352735019030) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 4228128795) (lf 1080976068271767559) (lf 122058542022718) (lf 4228128795)) (node (lf 12819325103) (lf 9298239989218691383372) (lf 12819325103) (lf 12819325103)) (node (lf 1859779) (lf 8560036924712169029644) (lf 1859779) (lf 1859779)) (node (lf 3416479) (lf 720660608143589402) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597579) (lf 3211601) (lf 999906880153747488) (lf 1597579)) (node (lf 3154485291) (lf 963869287847215148) (lf 3154485291) (lf 3154485291)) (node (lf 14698520779) (lf 1022399588717477908) (lf 14698520779) (lf 14698520779)) (node (lf 8389501005) (lf 1153011674090078222) (lf 8389501005) (lf 8389501005))) (node (node (lf 1155085) (lf 3359103) (lf 140748628918310) (lf 1155085)) (node (lf 8781505959233624260750) (lf 1080959575597547566) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14564352149) (lf 124809469263908) (lf 14564352149) (lf 14564352149)) (node (lf 2023651) (lf 1153012774004375572) (lf 2023651) (lf 2023651))) (node (node (lf 5838675991) (lf 12080685156) (lf 882806688208945208) (lf 5838675991)) (node (lf 1107989974287270054) (lf 1144050656874578040) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 12765696388745191309338) (lf 16846143568) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2072827) (lf 1153012774138593302) (lf 2072827) (lf 2072827))) (node (node (lf 1319065) (lf 1080981567373705302) (lf 140750642348100) (lf 1319065)) (node (lf 17248493745) (lf 8855446081551400173658) (lf 17248493745) (lf 17248493745)) (node (lf 135805189808295) (lf 855760899175579660) (lf 135805189808295) (lf 135805189808295)) (node (lf 3162383) (lf 1153022670011826202) (lf 3162383) (lf 3162383)))) (node (node (node (lf 319495) (lf 3440987) (lf 122056528855072) (lf 319495)) (node (lf 26941055082509) (lf 9150503889449974857772) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114947084) (lf 1022413882503069718) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8523735087) (lf 78071500079118) (lf 8523735087) (lf 8523735087))) (node (node (lf 11745239183) (lf 981879285692973100) (lf 999900284157624368) (lf 11745239183)) (node (lf 11879702673) (lf 1008908583192756282) (lf 11879702673) (lf 11879702673)) (node (lf 12618104419557713690646) (lf 138000520937520) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 2072821) (lf 855765298430066708) (lf 2072821) (lf 2072821))) (node (node (lf 5973155865) (lf 139650057429118) (lf 891817184522125372) (lf 5973155865)) (node (lf 1515689) (lf 9150566947541339553850) (lf 1515689) (lf 1515689)) (node (lf 1567320846489067596) (lf 140753059471464) (lf 1567320846489067596) (lf 1567320846489067596)) (node (lf 139105000128748) (lf 82469546590230) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 10773348921001831055364) (lf 1144034160575987717) (lf 122060286918736) (lf 10773348921001831055364)) (node (lf 1613893) (lf 9372081019704308629600) (lf 1613893) (lf 1613893)) (node (lf 66528037642281) (lf 122055186579468) (lf 66528037642281) (lf 66528037642281)) (node (lf 3277089) (lf 140747823775770) (lf 3277089) (lf 3277089)))) (node (node (node (lf 598041) (lf 3424615) (lf 8560118002699601379364) (lf 598041)) (node (lf 1062944631225090188) (lf 9298239971626505338924) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040845455) (lf 124804905173018) (lf 16040845455) (lf 16040845455)) (node (lf 13577312605488510992432) (lf 78071500242958) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11879456911) (lf 1144008872412823596) (lf 8560145030894435418160) (lf 11879456911)) (node (lf 1466531) (lf 981902378591273046) (lf 1466531) (lf 1466531)) (node (lf 9076798002144061571222) (lf 140752723574840) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2089207) (lf 140747421220884) (lf 2089207) (lf 2089207))) (node (node (lf 12550627467) (lf 1135009369000722437) (lf 118753430536252) (lf 12550627467)) (node (lf 94905178124557991190806554) (lf 9372080998813587701818) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1585320401323098192) (lf 6493974566855176880140) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 17249067261) (lf 891795195766030358) (lf 17249067261) (lf 17249067261))) (node (node (lf 127004935774371) (lf 131948912345095) (lf 127004935774371) (lf 127004935774371)) (node (lf 15503794375) (lf 1022399588180606988) (lf 15503794375) (lf 15503794375)) (node (lf 909421) (lf 5682272792713718054926) (lf 909421) (lf 909421)) (node (lf 3309873) (lf 6789194540624220913696) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548875) (lf 3293509) (lf 87967104729120) (lf 548875)) (node (lf 11342766245) (lf 1135043454465704056) (lf 11342766245) (lf 11342766245)) (node (lf 15638012103) (lf 1022413881966198798) (lf 15638012103) (lf 15638012103)) (node (lf 2056395) (lf 8559982882616152113166) (lf 2056395) (lf 2056395))) (node (node (lf 1006739467) (lf 3449251) (lf 140752387866660) (lf 1006739467)) (node (lf 105015240155279) (lf 8265105211006091182126) (lf 105015240155279) (lf 105015240155279)) (node (lf 6107619411) (lf 1044959918857977888) (lf 6107619411) (lf 6107619411)) (node (lf 974947) (lf 6493974571253223391252) (lf 974947) (lf 974947))) (node (node (lf 1243006692703223812) (lf 112162266251271) (lf 1153049059767681072) (lf 1243006692703223812)) (node (lf 16577454265) (lf 131953475846244) (lf 16577454265) (lf 16577454265)) (node (lf 15101272265) (lf 140752723673156) (lf 15101272265) (lf 15101272265)) (node (lf 141303956054201) (lf 7305631311597431685142) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1812127759) (lf 1135019265344110668) (lf 999917877283455038) (lf 1812127759)) (node (lf 17114325167) (lf 9298140915524447191126) (lf 17114325167) (lf 17114325167)) (node (lf 107598678076773038304280644) (lf 7231916387398939181068) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178761) (lf 1153009475872096282) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7158066364012550996100) (lf 3342673) (lf 999907979665391648) (lf 7158066364012550996100)) (node (lf 11611234467) (lf 1035926881885274156) (lf 11611234467) (lf 11611234467)) (node (lf 1663115) (lf 1022413882368851988) (lf 1663115) (lf 1663115)) (node (lf 16175177933) (lf 7010555459613533536270) (lf 16175177933) (lf 16175177933))) (node (node (lf 9887797121270329483268) (lf 3473791) (lf 999906880556400678) (lf 9887797121270329483268)) (node (lf 62125695688749) (lf 8855473078959908634670) (lf 62125695688749) (lf 62125695688749)) (node (lf 16443449493) (lf 1022413883576811558) (lf 16443449493) (lf 16443449493)) (node (lf 2056371) (lf 999895884231999508) (lf 2056371) (lf 2056371))) (node (node (lf 14429642899) (lf 131953476018288) (lf 101161244426296) (lf 14429642899)) (node (lf 1107989973884518550) (lf 918836585276473402) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 122610245001371) (lf 138003609223256) (lf 122610245001371) (lf 122610245001371)) (node (lf 2072701) (lf 792716003963699222) (lf 2072701) (lf 2072701))) (node (node (lf 1335331) (lf 1144031962157006934) (lf 140752388128836) (lf 1335331)) (node (lf 140750240546992) (lf 1135026961187111002) (lf 140750240546992) (lf 140750240546992)) (node (lf 9076843046387410583718) (lf 122055186415628) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3277077) (lf 122056125939738) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1368199) (lf 3195229) (lf 140752387833888) (lf 1368199)) (node (lf 90673421238059478307651596) (lf 8265123224305089069100) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 129756131049668) (lf 124804636737558) (lf 129756131049668) (lf 129756131049668)) (node (lf 16175194287) (lf 855761999895183374) (lf 16175194287) (lf 16175194287))) (node (node (lf 1140973581) (lf 94567060504620) (lf 882802288551755824) (lf 1140973581)) (node (lf 16174686381) (lf 1116994974249844794) (lf 16174686381) (lf 16174686381)) (node (lf 122610110881991) (lf 124806381666352) (lf 122610110881991) (lf 122610110881991)) (node (lf 8523817079) (lf 999906879348441108) (lf 8523817079) (lf 8523817079))) (node (node (lf 14563877015) (lf 963872580610506759) (lf 122058541875260) (lf 14563877015)) (node (lf 16711622837) (lf 8855446063959214129210) (lf 16711622837) (lf 16711622837)) (node (lf 15101321431) (lf 6051198665889813790732) (lf 15101321431) (lf 15101321431)) (node (lf 1720444884832141374) (lf 7231979443291280621590) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 774711505958748292) (lf 123154362826848) (lf 127550328897616) (lf 774711505958748292)) (node (lf 13758931139) (lf 1144040757645852772) (lf 13758931139) (lf 13758931139)) (node (lf 132506789404873) (lf 8560262104693537964044) (lf 132506789404873) (lf 132506789404873)) (node (lf 3227941) (lf 1044957169676255258) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1187975) (lf 3391851) (lf 972867685371576356) (lf 1187975)) (node (lf 34637904994343) (lf 918833291707645998) (lf 34637904994343) (lf 34637904994343)) (node (lf 130856783528078) (lf 1044959918455324698) (lf 130856783528078) (lf 130856783528078)) (node (lf 132507192074417) (lf 1153040261392826382) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 792721505079378060) (lf 963865986829303854) (lf 8560172052492199690288) (lf 792721505079378060)) (node (lf 101716973740197) (lf 1135024765922148438) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332287348809) (lf 15234367548) (lf 53332287348809) (lf 53332287348809)) (node (lf 2039929) (lf 5903651740395191353366) (lf 2039929) (lf 2039929))) (node (node (lf 10805797013) (lf 1144016568389681159) (lf 14898921532) (lf 10805797013)) (node (lf 1126004372998078618) (lf 9371927886321861476428) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 141302345490649) (lf 720652912367501324) (lf 141302345490649) (lf 141302345490649)) (node (lf 17249067233) (lf 1044917583902015510) (lf 17249067233) (lf 17249067233))) (node (node (lf 11745419427) (lf 136348502524004) (lf 11745419427) (lf 11745419427)) (node (lf 127008023044291) (lf 1022413881831981068) (lf 127008023044291) (lf 127008023044291)) (node (lf 909355) (lf 6789077437138304417806) (lf 909355) (lf 909355)) (node (lf 3277113) (lf 792721500716531744) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227975) (lf 7969849211738563002400) (lf 77978150488493595035746308)) (node (lf 11879653541) (lf 1144052852877934716) (lf 11879653541) (lf 11879653541)) (node (lf 1044953874296258756) (lf 1022425976594284558) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1941613) (lf 7010483402019495477262) (lf 1941613) (lf 1941613))) (node (node (lf 11476770955) (lf 3219847) (lf 999895885439959078) (lf 11476770955)) (node (lf 105015105904783) (lf 8265123225404600696878) (lf 105015105904783) (lf 105015105904783)) (node (lf 1728707) (lf 1022413883442593828) (lf 1728707) (lf 1728707)) (node (lf 811059) (lf 7969714097152671875092) (lf 811059) (lf 811059))) (node (node (lf 12147925139) (lf 119858847760389) (lf 122058139205688) (lf 12147925139)) (node (lf 12819259559) (lf 1080990366486626406) (lf 12819259559) (lf 12819259559)) (node (lf 16711884953) (lf 138003609075782) (lf 16711884953) (lf 16711884953)) (node (lf 9445854497302812229816) (lf 999887088273063958) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1288047087359016974) (lf 1008923973201428566) (lf 1044939574134669374) (lf 1288047087359016974)) (node (lf 17114325167) (lf 1135024762163855446) (lf 17114325167) (lf 17114325167)) (node (lf 57731273252903) (lf 999895883695128588) (lf 57731273252903) (lf 57731273252903)) (node (lf 3293449) (lf 1153012774407028762) (lf 3293449) (lf 3293449)))) (node (node (node (lf 565253) (lf 3178841) (lf 87967104892960) (lf 565253)) (node (lf 12550791339) (lf 1144013272942362668) (lf 12550791339) (lf 12550791339)) (node (lf 44535388921925) (lf 124804502519828) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906480301) (lf 1153018271159943182) (lf 15906480301) (lf 15906480301))) (node (node (lf 11611021453) (lf 139647037456389) (lf 1044926379995037734) (lf 11611021453)) (node (lf 62125695672337) (lf 9298239972726016966702) (lf 62125695672337) (lf 62125695672337)) (node (lf 134154915823764) (lf 124805710479398) (lf 134154915823764) (lf 134154915823764)) (node (lf 9224480056518695862450) (lf 8560117993903508357140) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2214797335) (lf 136351522545784) (lf 1153040264211398712) (lf 2214797335)) (node (lf 171531867463704) (lf 8043744288718243676218) (lf 171531867463704) (lf 171531867463704)) (node (lf 1126020317460381850) (lf 15235530844) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 14020088513050675347516) (lf 7010591492808599076886) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12013838499) (lf 119855827943514) (lf 999917877820325958) (lf 12013838499)) (node (lf 140749837828256) (lf 9371981937213971415130) (lf 140749837828256) (lf 140749837828256)) (node (lf 66527500755045) (lf 1153025967607234572) (lf 66527500755045) (lf 66527500755045)) (node (lf 3211543) (lf 7969849208440028119066) (lf 3211543) (lf 3211543)))) (node (node (node (lf 204807) (lf 3408225) (lf 792723698397610020) (lf 204807)) (node (lf 97318390243469) (lf 9371927868729675431980) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062962225558880396) (lf 138003608682518) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2089199) (lf 8560145012202737745934) (lf 2089199) (lf 2089199))) (node (node (lf 2214731789) (lf 1080958477495304236) (lf 96763197751344) (lf 2214731789)) (node (lf 1466419) (lf 981896881033134156) (lf 1466419) (lf 1466419)) (node (lf 119311441649815) (lf 140752723509296) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800663) (lf 8560181044298291658772) (lf 8523800663) (lf 8523800663))) (node (node (lf 12416458905) (lf 981886982408585274) (lf 140750642249788) (lf 12416458905)) (node (lf 34638710399027) (lf 1116994970223149114) (lf 34638710399027) (lf 34638710399027)) (node (lf 17114587355) (lf 7010438364923710062604) (lf 17114587355) (lf 17114587355)) (node (lf 141304358953151) (lf 999903580947726358) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1368103) (lf 1080987064931844192) (lf 122060286951512) (lf 1368103)) (node (lf 56630687899719) (lf 9150666050922397696102) (lf 56630687899719) (lf 56630687899719)) (node (lf 136905372803273) (lf 140746884349964) (lf 136905372803273) (lf 136905372803273)) (node (lf 3309863) (lf 6789140497428692369440) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1187973) (lf 3375473) (lf 140748494700580) (lf 1187973)) (node (lf 34637770711055) (lf 1116991675312308270) (lf 34637770711055) (lf 34637770711055)) (node (lf 62127843418185) (lf 792721501991600160) (lf 62127843418185) (lf 62127843418185)) (node (lf 141303419347121) (lf 140752387686414) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1812127763) (lf 1008901983103090734) (lf 972874282441506864) (lf 1812127763)) (node (lf 134702322458773) (lf 1035947773143072858) (lf 134702322458773) (lf 134702322458773)) (node (lf 66526963769369) (lf 16846143548) (lf 66526963769369) (lf 66526963769369)) (node (lf 13872496543863466033208) (lf 693636811356061718) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 87971266199692) (lf 981896877879017548) (lf 17181687868) (lf 87971266199692)) (node (lf 173726931304492) (lf 9371954907919625748556) (lf 173726931304492) (lf 173726931304492)) (node (lf 140752589668568) (lf 7231862344203410636812) (lf 140752589668568) (lf 140752589668568)) (node (lf 17249050849) (lf 122055857766422) (lf 17249050849) (lf 17249050849))) (node (node (lf 8486285992611741450374) (lf 1080990363332509798) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4899528773) (lf 124803965747212) (lf 4899528773) (lf 4899528773)) (node (lf 109412288176133264657432618) (lf 675618014800035854) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3391803) (lf 8560081971703559094304) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 548869) (lf 3244349) (lf 999900283083882528) (lf 548869)) (node (lf 7046766631) (lf 1135033558861054054) (lf 7046766631) (lf 7046766631)) (node (lf 5973286981) (lf 140754333827084) (lf 5973286981) (lf 5973286981)) (node (lf 1941675) (lf 1153003977508569102) (lf 1941675) (lf 1941675))) (node (node (lf 1384593) (lf 3359091) (lf 999906880422182948) (lf 1384593)) (node (lf 91277957943849737030778894) (lf 9297996778346138517550) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12396716473473078755400) (lf 1022424878290599968) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1153054011731837104) (lf 7010438369321756573716) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10403111059) (lf 1080959577141149742) (lf 972874282710007856) (lf 10403111059)) (node (lf 1098977826827436180) (lf 123157382725728) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14564384969) (lf 138003609010238) (lf 14564384969) (lf 14564384969)) (node (lf 141303956283625) (lf 1153006177068728342) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10738630796) (lf 112159246549068) (lf 1153030369009254462) (lf 10738630796)) (node (lf 8523341883) (lf 8855473095452583051340) (lf 8523341883) (lf 8523341883)) (node (lf 827491) (lf 8560027917512914272268) (lf 827491) (lf 827491)) (node (lf 9482770506747171700960) (lf 1153049058022850582) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 1335431) (lf 3375437) (lf 7305793446681575456800) (lf 1335431)) (node (lf 15637881001) (lf 9371729710346070769708) (lf 15637881001) (lf 15637881001)) (node (lf 12175256454401242972170) (lf 1044959917650018318) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 8389501029) (lf 8560009904213916385294) (lf 8389501029) (lf 8389501029))) (node (node (lf 11476885643) (lf 3473789) (lf 91265639612454) (lf 11476885643)) (node (lf 8781442908838841073806) (lf 9298167915131978907694) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14698569923) (lf 124805576261668) (lf 14698569923) (lf 14698569923)) (node (lf 2007251) (lf 999889287162134548) (lf 2007251) (lf 2007251))) (node (node (lf 12147957909) (lf 123157382692871) (lf 8560145035292481929272) (lf 12147957909)) (node (lf 16577454231) (lf 1135039059573309552) (lf 16577454231) (lf 16577454231)) (node (lf 51133398212635) (lf 15234465872) (lf 51133398212635) (lf 51133398212635)) (node (lf 1040507) (lf 1153011674626949142) (lf 1040507) (lf 1040507))) (node (node (lf 6509830169) (lf 1035945571099918422) (lf 8560181070686570725444) (lf 6509830169)) (node (lf 17248542897) (lf 9372026971011221946454) (lf 17248542897) (lf 17248542897)) (node (lf 135805324288199) (lf 828739303424589836) (lf 135805324288199) (lf 135805324288199)) (node (lf 3260685) (lf 1153018271965249562) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1105927) (lf 3342681) (lf 999917875270189088) (lf 1105927)) (node (lf 1417261) (lf 8265060173910305767468) (lf 1417261) (lf 1417261)) (node (lf 51132727140365) (lf 140754333892628) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584210991) (lf 855761998687207438) (lf 7584210991) (lf 7584210991))) (node (node (lf 3154255887) (lf 837764097616855084) (lf 140752387883046) (lf 3154255887)) (node (lf 11879702701) (lf 918836590645182522) (lf 11879702701) (lf 11879702701)) (node (lf 48934106488855) (lf 140754334040102) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980582645) (lf 122055723286548) (lf 16980582645) (lf 16980582645))) (node (node (lf 5972893717) (lf 139650057355269) (lf 140752388030520) (lf 5972893717)) (node (lf 12416622761) (lf 9371909862027747311674) (lf 12416622761) (lf 12416622761)) (node (lf 68725987057741) (lf 127558584352872) (lf 68725987057741) (lf 68725987057741)) (node (lf 1153060609606975724) (lf 855766396733718550) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1351717) (lf 1117012563281772634) (lf 1044957172629045318) (lf 1351717)) (node (lf 13624729795) (lf 1135030259721994336) (lf 13624729795) (lf 13624729795)) (node (lf 62129454227497) (lf 891789698207891468) (lf 62129454227497) (lf 62129454227497)) (node (lf 3178785) (lf 999907979262738458) (lf 3178785) (lf 3178785)))) (node (node (node (lf 335889) (lf 3424613) (lf 1153018272636338212) (lf 335889)) (node (lf 1062946280693907620) (lf 8855473077860397006892) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040845511) (lf 1022413882771505178) (lf 16040845511) (lf 16040845511)) (node (lf 62129722499121) (lf 8560181040999756775438) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5436219409) (lf 1135001673158066220) (lf 7969849220534656024624) (lf 5436219409)) (node (lf 12148170915) (lf 1117004869854494796) (lf 12148170915) (lf 12148170915)) (node (lf 135804653068439) (lf 124806918537272) (lf 135804653068439) (lf 135804653068439)) (node (lf 2040055) (lf 1153040261795479572) (lf 2040055) (lf 2040055))) (node (node (lf 6107389979) (lf 1080966172666970119) (lf 14898823228) (lf 6107389979)) (node (lf 94905178124558541550665754) (lf 9372026955618059157562) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555800609) (lf 999883789067042828) (lf 53332555800609) (lf 53332555800609)) (node (lf 9445881521099733975230) (lf 999906879482658838) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10847144907794660253702) (lf 126452763508836) (lf 17181687900) (lf 10847144907794660253702)) (node (lf 13490512067) (lf 9372081023002843512934) (lf 13490512067) (lf 13490512067)) (node (lf 1117020816129196200) (lf 666610815545278478) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3211569) (lf 999890387479085088) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548871) (lf 3195205) (lf 891800691847692320) (lf 548871)) (node (lf 3825606697) (lf 1135039056553410672) (lf 3825606697) (lf 3825606697)) (node (lf 7047159881) (lf 1022405085873045518) (lf 7047159881) (lf 7047159881)) (node (lf 1958059) (lf 7010456380421731205134) (lf 1958059) (lf 1958059))) (node (node (lf 1646761) (lf 3375481) (lf 1153040262869221412) (lf 1646761)) (node (lf 105015240155303) (lf 9150503890549486485550) (lf 105015240155303) (lf 105015240155303)) (node (lf 12396716473473078722576) (lf 124805307924512) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 958563) (lf 8559964871516177481748) (lf 958563) (lf 958563))) (node (node (lf 14161240211) (lf 102266662068282) (lf 1044931877553274928) (lf 14161240211)) (node (lf 12416606359) (lf 1135030263480287328) (lf 12416606359) (lf 12416606359)) (node (lf 136904298930391) (lf 124807723843652) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905641107641) (lf 6789122477532624715798) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 2214780943) (lf 1080976069815566412) (lf 1044939574134571070) (lf 2214780943)) (node (lf 17114325179) (lf 9298276018015710412876) (lf 17114325179) (lf 17114325179)) (node (lf 1859747) (lf 1153012773467504652) (lf 1859747) (lf 1859747)) (node (lf 3449251) (lf 7969714100451206758426) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335443) (lf 3244369) (lf 8560172043696106668064) (lf 1335443)) (node (lf 3959791659) (lf 981883686356729900) (lf 3959791659) (lf 3959791659)) (node (lf 13758980235) (lf 1022401787740766228) (lf 13758980235) (lf 13758980235)) (node (lf 8389500973) (lf 1153012773601722382) (lf 8389500973) (lf 8389500973))) (node (node (lf 9887652990688889487364) (lf 3383707) (lf 999903582021468198) (lf 9887652990688889487364)) (node (lf 1450033) (lf 1116988373153382446) (lf 1450033) (lf 1450033)) (node (lf 14161584277) (lf 1044959919126413348) (lf 14161584277) (lf 14161584277)) (node (lf 2023635) (lf 792714902304587796) (lf 2023635) (lf 2023635))) (node (node (lf 5838659603) (lf 12080414727) (lf 8560172056890246201400) (lf 5838659603)) (node (lf 1107989974287270038) (lf 1144052855897833596) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 104576584816600607743361050) (lf 127558583386192) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2089211) (lf 6789194535126662774806) (lf 2089211) (lf 2089211))) (node (node (lf 1319057) (lf 1117010364258517078) (lf 1153040265016705092) (lf 1319057)) (node (lf 17248493729) (lf 9371954915616207143002) (lf 17248493729) (lf 17248493729)) (node (lf 9076870068535266394310) (lf 76971183144972) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178773) (lf 855768595756974106) (lf 3178773) (lf 3178773)))) (node (node (node (lf 581639) (lf 3473755) (lf 1044923081460252704) (lf 581639)) (node (lf 33538393350157) (lf 9298077842039919706156) (lf 33538393350157) (lf 33538393350157)) (node (lf 100344827939109294114897932) (lf 1022418280549646358) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175194343) (lf 122055320633358) (lf 16175194343) (lf 16175194343))) (node (node (lf 11745222795) (lf 1008900883457245228) (lf 8560118009296671146032) (lf 11745222795)) (node (lf 16174686383) (lf 102266661797946) (lf 16174686383) (lf 16174686383)) (node (lf 12618104419007622332438) (lf 1022424879364341808) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16980549813) (lf 999903580813508628) (lf 16980549813) (lf 16980549813))) (node (node (lf 10268893333) (lf 918836587625283642) (lf 104458973855804) (lf 10268893333)) (node (lf 1515673) (lf 9298140900131284402234) (lf 1515673) (lf 1515673)) (node (lf 123710025195735) (lf 5903597691702104670220) (lf 123710025195735) (lf 123710025195735)) (node (lf 2089087) (lf 122055857504278) (lf 2089087) (lf 2089087))) (node (node (lf 99517413499043) (lf 1144034160575987719) (lf 1044953867785797712) (lf 99517413499043)) (node (lf 11953832472922519257092) (lf 1080990361923141732) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108807751488355205487591464) (lf 1044912086343876620) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3326241) (lf 999917874867535898) (lf 3326241) (lf 3326241)))) (node (node (node (lf 598057) (lf 3457383) (lf 1153022670682914852) (lf 598057)) (node (lf 1062946280693858444) (lf 9372062976718496792620) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130856783528134) (lf 1022435873004388378) (lf 130856783528134) (lf 130856783528134)) (node (lf 13577312605488510795824) (lf 140747018469390) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10805715085) (lf 98967724531758) (lf 1153025970023153712) (lf 10805715085)) (node (lf 1466515) (lf 1008923976355545174) (lf 1466515) (lf 1466515)) (node (lf 9076770979996205891734) (lf 140754334187576) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577781975) (lf 1044957169273602068) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698111115) (lf 1135009369000722439) (lf 122060286918716) (lf 14698111115)) (node (lf 105015911211163) (lf 8855401037858544992332) (lf 105015911211163) (lf 105015911211163)) (node (lf 1585320401323098144) (lf 7231844329804901122060) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 17249067257) (lf 999907978994302998) (lf 17249067257) (lf 17249067257))) (node (node (lf 11745435815) (lf 131950455947364) (lf 11745435815) (lf 11745435815)) (node (lf 127008023060679) (lf 1022401787203895308) (lf 127008023060679) (lf 127008023060679)) (node (lf 893003) (lf 5903633721598635327502) (lf 893003) (lf 893003)) (node (lf 3178809) (lf 792721499374354464) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 286739) (lf 3342661) (lf 122056528592928) (lf 286739)) (node (lf 11879653543) (lf 1135043454599921784) (lf 11879653543) (lf 11879653543)) (node (lf 14564270277) (lf 1022418280012775438) (lf 14564270277) (lf 14564270277)) (node (lf 2056363) (lf 1153006176531857422) (lf 2056363) (lf 2056363))) (node (node (lf 1812045835) (lf 3473785) (lf 1153049058962374692) (lf 1812045835)) (node (lf 131403519221903) (lf 8855401021365870575662) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107586627) (lf 140752723378208) (lf 6107586627) (lf 6107586627)) (node (lf 974931) (lf 6789122476433113088020) (lf 974931) (lf 974931))) (node (node (lf 151734014066692) (lf 112162266734668) (lf 855785088431390776) (lf 151734014066692)) (node (lf 12416508055) (lf 136351522422884) (lf 12416508055) (lf 12416508055)) (node (lf 16711950553) (lf 124807857963078) (lf 16711950553) (lf 16711950553)) (node (lf 136904835801273) (lf 720658409120333846) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 4228079639) (lf 1144026464598868044) (lf 8560262132181328658494) (lf 4228079639)) (node (lf 12819325103) (lf 9371927891819419615318) (lf 12819325103) (lf 12819325103)) (node (lf 107598678076773038304280612) (lf 792710505600253964) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211529) (lf 999889287564787738) (lf 3211529) (lf 3211529)))) (node (node (node (lf 106501) (lf 3359063) (lf 8560181050895361425440) (lf 106501)) (node (lf 12550774955) (lf 1080962878159061036) (lf 12550774955) (lf 12550774955)) (node (lf 14698504387) (lf 1022418280415428628) (lf 14698504387) (lf 14698504387)) (node (lf 16175177901) (lf 792711605111881742) (lf 16175177901) (lf 16175177901))) (node (node (lf 9731940491) (lf 3506559) (lf 999907980068044838) (lf 9731940491)) (node (lf 62125695688745) (lf 9150620984139798331438) (lf 62125695688745) (lf 62125695688745)) (node (lf 16443285653) (lf 1022418281623388198) (lf 16443285653) (lf 16443285653)) (node (lf 1859795) (lf 8560081965106489327636) (lf 1859795) (lf 1859795))) (node (node (lf 963853893275631750) (lf 131953476034672) (lf 122058139369528) (lf 963853893275631750)) (node (lf 1515577) (lf 9150503897146556252218) (lf 1515577) (lf 1515577)) (node (lf 1126021967331868874) (lf 1044959922616074328) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 68727329235005) (lf 999895884366217238) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 2617548835) (lf 1008926172224684122) (lf 1153049061109858372) (lf 2617548835)) (node (lf 140750240546976) (lf 1144034160576069722) (lf 140750240546976) (lf 140750240546976)) (node (lf 9076870067985174806694) (lf 140746884087820) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3293461) (lf 1044919782925107226) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1630343) (lf 3277149) (lf 1153049058693939232) (lf 1630343)) (node (lf 97318390292645) (lf 8486484153190006341676) (lf 97318390292645) (lf 97318390292645)) (node (lf 112713499443340) (lf 1022435872735952918) (lf 112713499443340) (lf 112713499443340)) (node (lf 17114718439) (lf 7969849201842958352398) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214731791) (lf 1035922481221517356) (lf 891809487940714544) (lf 2214731791)) (node (lf 16174686377) (lf 1135009372759359546) (lf 16174686377) (lf 16174686377)) (node (lf 135804653084887) (lf 122057602654256) (lf 135804653084887) (lf 135804653084887)) (node (lf 8121147495) (lf 8560172037099036901396) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805780629) (lf 963872583899070522) (lf 1044939574134423612) (lf 10805780629)) (node (lf 16711622825) (lf 9298167921729048674362) (lf 16711622825) (lf 16711622825)) (node (lf 17114603743) (lf 666609714691473420) (lf 17114603743) (lf 17114603743)) (node (lf 1720444884832075838) (lf 855766397941694486) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 810740302977712260) (lf 1035951068523839584) (lf 17180622928) (lf 810740302977712260)) (node (lf 13758963909) (lf 1135043453861691492) (lf 13758963909) (lf 13758963909)) (node (lf 132506789404841) (lf 1153040261258608652) (lf 132506789404841) (lf 132506789404841)) (node (lf 3260709) (lf 140752387784730) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1253511) (lf 3441003) (lf 90166127984676) (lf 1253511)) (node (lf 26941189316623) (lf 1008905284255219758) (lf 26941189316623) (lf 26941189316623)) (node (lf 130856783495310) (lf 140754333941786) (lf 130856783495310) (lf 130856783495310)) (node (lf 141303419363505) (lf 122055320895502) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1204243) (lf 981880382318559239) (lf 1153029268558086192) (lf 1204243)) (node (lf 99517816152213) (lf 1144031965176905814) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526963769431) (lf 124809065988156) (lf 66526963769431) (lf 66526963769431)) (node (lf 66527500640313) (lf 6493947550754970746902) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10805797005) (lf 1144016568994218042) (lf 127550328897596) (lf 10805797005)) (node (lf 1126004372998013082) (lf 1008918473428697164) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 123710025179297) (lf 8560009903114404757516) (lf 123710025179297) (lf 123710025179297)) (node (lf 17249050873) (lf 140747555340310) (lf 17249050873) (lf 17249050873))) (node (node (lf 127005338427555) (lf 138547391594596) (lf 127005338427555) (lf 127005338427555)) (node (lf 15503909063) (lf 124803965485068) (lf 15503909063) (lf 15503909063)) (node (lf 811083) (lf 675618013457858574) (lf 811083) (lf 811083)) (node (lf 3309881) (lf 7969786161343779700768) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1138821) (lf 3260743) (lf 855771896305139744) (lf 1138821)) (node (lf 12416524453) (lf 810743601981407276) (lf 12416524453) (lf 12416524453)) (node (lf 1663051) (lf 124804099866638) (lf 1663051) (lf 1663051)) (node (lf 7584194661) (lf 720654011073822734) (lf 7584194661) (lf 7584194661))) (node (node (lf 13624254603) (lf 3375485) (lf 8560081975002093977638) (lf 13624254603)) (node (lf 105015105872015) (lf 981880382990008366) (lf 105015105872015) (lf 105015105872015)) (node (lf 1728659) (lf 1022418281489170468) (lf 1728659) (lf 1728659)) (node (lf 679987) (lf 999887088138846228) (lf 679987) (lf 679987))) (node (node (lf 1220755) (lf 119858848112730) (lf 1044936275599523896) (lf 1220755)) (node (lf 12819259543) (lf 1117019163505655910) (lf 12819259543) (lf 12819259543)) (node (lf 136904298930377) (lf 1044959921408114758) (lf 136904298930377) (lf 136904298930377)) (node (lf 9187586568371679461560) (lf 8560009908611962896406) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1288063580436119574) (lf 1008923973335646294) (lf 140750239793214) (lf 1288063580436119574)) (node (lf 12819308721) (lf 8855473100950141190230) (lf 12819308721) (lf 12819308721)) (node (lf 108203214782563847118798918) (lf 8560081960708442816524) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3326217) (lf 792718200839471130) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1155205) (lf 3211609) (lf 122056528756768) (lf 1155205)) (node (lf 11745452171) (lf 9150422824656682041388) (lf 11745452171) (lf 11745452171)) (node (lf 51132727140427) (lf 124804502618132) (lf 51132727140427) (lf 51132727140427)) (node (lf 1135039063399170220) (lf 828740402130911246) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 13758505101) (lf 139646903238663) (lf 140748629082150) (lf 13758505101)) (node (lf 11215841098488869093392) (lf 9372026949020989390894) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1098997070428668052) (lf 1022435873809694758) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2007157) (lf 1153022669609173012) (lf 2007157) (lf 2007157))) (node (node (lf 3825410071) (lf 138550545711109) (lf 122058139467832) (lf 3825410071)) (node (lf 1405189058262794264) (lf 8265105217603160948794) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 9224371956382669815962) (lf 16846143580) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020088513050675216444) (lf 828744800177422358) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 11476983971) (lf 1035947769988956250) (lf 1153040265150922822) (lf 11476983971)) (node (lf 4765294659) (lf 9298276025712291807322) (lf 4765294659) (lf 4765294659)) (node (lf 57731273498697) (lf 882782498147827724) (lf 57731273498697) (lf 57731273498697)) (node (lf 3227927) (lf 855768597770256410) (lf 3227927) (lf 3227927)))) (node (node (node (lf 335879) (lf 3490145) (lf 7010555471708161441828) (lf 335879)) (node (lf 130304007577765) (lf 8855446056262632734764) (lf 130304007577765) (lf 130304007577765)) (node (lf 129756131000460) (lf 1044959918186889238) (lf 129756131000460) (lf 129756131000460)) (node (lf 17114718383) (lf 1153025967741452302) (lf 17114718383) (lf 17114718383))) (node (node (lf 3288473613) (lf 1080958476085460999) (lf 122057602334768) (lf 3288473613)) (node (lf 3959840803) (lf 1008918478797406284) (lf 3959840803) (lf 3959840803)) (node (lf 135804250415255) (lf 140754334122032) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986798679) (lf 1153030366190682132) (lf 7986798679) (lf 7986798679))) (node (node (lf 14563942553) (lf 1008908577555300359) (lf 1044943972181000252) (lf 14563942553)) (node (lf 34638710399003) (lf 1135009369001066554) (lf 34638710399003) (lf 34638710399003)) (node (lf 17114587351) (lf 7231799293808627335180) (lf 17114587351) (lf 17114587351)) (node (lf 141304358887647) (lf 8560145016600784257046) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 56628003282983) (lf 1117015861950873696) (lf 1044953867785830488) (lf 56628003282983)) (node (lf 56630687883331) (lf 9298240003512342544486) (lf 56630687883331) (lf 56630687883331)) (node (lf 136905372803241) (lf 140752387670028) (lf 136905372803241) (lf 136905372803241)) (node (lf 3457325) (lf 738678305187987488) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1253509) (lf 3408241) (lf 855774094523088932) (lf 1253509)) (node (lf 91277957943850287122169894) (lf 1135006073821823022) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62128917192781) (lf 1022413883174158368) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419314353) (lf 1153049057485979662) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10134659219) (lf 95666572132398) (lf 96763197915184) (lf 10134659219)) (node (lf 828761849185206420) (lf 1080983769416859738) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 12691792317210438467608) (lf 127558583386172) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 113643491687329514818043960) (lf 7969687076654419230742) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 87971266199692) (lf 981896878013235276) (lf 140753058463804) (lf 87971266199692)) (node (lf 173731159187500) (lf 1035940071327170636) (lf 173731159187500) (lf 173731159187500)) (node (lf 123709958062240) (lf 7305649320498383061004) (lf 123709958062240) (lf 123709958062240)) (node (lf 141303956250849) (lf 1044917583902113814) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 1384489) (lf 1080990361923141639) (lf 1384489) (lf 1384489)) (node (lf 5436416071) (lf 124809469067276) (lf 5436416071) (lf 5436416071)) (node (lf 1958125) (lf 7969669057857863204878) (lf 1958125) (lf 1958125)) (node (lf 3506491) (lf 1153018272367902752) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 90119) (lf 3350935) (lf 8560118000500578123808) (lf 90119)) (node (lf 3288670245) (lf 1135033558995271782) (lf 3288670245) (lf 3288670245)) (node (lf 7047028805) (lf 1022398488803180558) (lf 7047028805) (lf 7047028805)) (node (lf 1958115) (lf 5903651735997144842254) (lf 1958115) (lf 1958115))) (node (node (lf 1646737) (lf 3391859) (lf 1153029267752779812) (lf 1646737)) (node (lf 97318524510375) (lf 8043699246124900122670) (lf 97318524510375) (lf 97318524510375)) (node (lf 12396644407632368042000) (lf 1022425977802244128) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1153054011731804336) (lf 675621313334919188) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 12013723795) (lf 1116988374160179246) (lf 8560262124484747264048) (lf 12013723795)) (node (lf 1098979476296204436) (lf 1035951071677956192) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 16711885015) (lf 1044959920871243838) (lf 16711885015) (lf 16711885015)) (node (lf 141303956283609) (lf 6051252714582900473878) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 2214813719) (lf 1035940073407561804) (lf 972881979022901310) (lf 2214813719)) (node (lf 8523341871) (lf 9150621000632472748108) (lf 8523341871) (lf 8523341871)) (node (lf 843875) (lf 1153011673955860492) (lf 843875) (lf 843875)) (node (lf 3162371) (lf 720660606801412122) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1204363) (lf 3457357) (lf 882793493264105504) (lf 1204363)) (node (lf 8560118009301034123428) (lf 837768498280611884) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1679563) (lf 140752723230734) (lf 1679563) (lf 1679563)) (node (lf 7315693645) (lf 1153009475066789902) (lf 7315693645) (lf 7315693645))) (node (node (lf 13624369291) (lf 3506557) (lf 122056931246118) (lf 13624369291)) (node (lf 8781505959783715651726) (lf 9371954891426951331886) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14698569875) (lf 1022435873675477028) (lf 14698569875) (lf 14698569875)) (node (lf 2007219) (lf 8560027921910960783380) (lf 2007219) (lf 2007219))) (node (node (lf 1482901) (lf 123157383012448) (lf 1153025970560024632) (lf 1482901)) (node (lf 16577257623) (lf 1144046258828066928) (lf 16577257623) (lf 16577257623)) (node (lf 12765696388745191374922) (lf 16845078608) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 1007707) (lf 7305658333195195957270) (lf 1007707) (lf 1007707))) (node (node (lf 6509830161) (lf 1080981567239487574) (lf 1153030369411907652) (lf 6509830161)) (node (lf 17248542881) (lf 9298276023513268551766) (lf 17248542881) (lf 17248542881)) (node (lf 128108608413863) (lf 8560117989505461846028) (lf 128108608413863) (lf 128108608413863)) (node (lf 3293453) (lf 828746997858500634) (lf 3293453) (lf 3293453)))) (node (node (node (lf 122887) (lf 3359067) (lf 8560262115688654241824) (lf 122887)) (node (lf 33538124898341) (lf 8486421102795223040044) (lf 33538124898341) (lf 33538124898341)) (node (lf 51132458639373) (lf 1022401787874983958) (lf 51132458639373) (lf 51132458639373)) (node (lf 8523735143) (lf 78070694772750) (lf 8523735143) (lf 8523735143))) (node (node (lf 3154239499) (lf 918828887084204039) (lf 1153049059096592422) (lf 3154239499)) (node (lf 132503030849709) (lf 963872586918969402) (lf 132503030849709) (lf 132503030849709)) (node (lf 12618104419557713788998) (lf 1022418282294476848) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2040053) (lf 1044916484390223892) (lf 2040053) (lf 2040053))) (node (node (lf 3825475609) (lf 139650057412734) (lf 1153049060304551992) (lf 3825475609)) (node (lf 12416622745) (lf 8265123232001670463546) (lf 12416622745) (lf 12416622745)) (node (lf 1567305453124927564) (lf 138004280361064) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 1153060609606975724) (lf 82468741283862) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 55528357404707) (lf 1117012563415990362) (lf 140752388145222) (lf 55528357404707)) (node (lf 14161600707) (lf 1144037459110953056) (lf 14161600707) (lf 14161600707)) (node (lf 66527500738601) (lf 972854491232206860) (lf 66527500738601) (lf 66527500738601)) (node (lf 3211553) (lf 122056126103578) (lf 3211553) (lf 3211553)))) (node (node (node (lf 598033) (lf 3457381) (lf 828752496758816804) (lf 598033)) (node (lf 8707655931444491223180) (lf 9150620983040286703660) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14966907023) (lf 1022418280818081818) (lf 14966907023) (lf 14966907023)) (node (lf 62129454063665) (lf 1153030365788028942) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9731956877) (lf 1144008871808172037) (lf 855780692398161968) (lf 9731956877)) (node (lf 12148170899) (lf 1135019268364009548) (lf 12148170899) (lf 12148170899)) (node (lf 135804116066455) (lf 138003608961080) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783975) (lf 122055723548692) (lf 17114783975) (lf 17114783975))) (node (node (lf 12550627475) (lf 1080966174210916410) (lf 127550328799292) (lf 12550627475)) (node (lf 94905178124558541550600218) (lf 9298276008120105762874) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555735073) (lf 1153006176397639692) (lf 53332555735073) (lf 53332555735073)) (node (lf 9445881521099197104318) (lf 1153029266813255702) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 96218610196643) (lf 126452897726564) (lf 140753058463836) (lf 96218610196643)) (node (lf 118210990497987) (lf 9372081032898448162936) (lf 118210990497987) (lf 118210990497987)) (node (lf 9150666052579047833768) (lf 999880490666328078) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3244337) (lf 8560036935707285307424) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 155659) (lf 3227973) (lf 87966299422752) (lf 155659)) (node (lf 7046832169) (lf 1144046255204073479) (lf 7046832169) (lf 7046832169)) (node (lf 13490512069) (lf 1022407284896333838) (lf 13490512069) (lf 13490512069)) (node (lf 1859787) (lf 693632413309550606) (lf 1859787) (lf 1859787))) (node (node (lf 7379454317793767374980) (lf 3408249) (lf 1044925280483508260) (lf 7379454317793767374980)) (node (lf 97318524477583) (lf 9298077843139431333934) (lf 97318524477583) (lf 97318524477583)) (node (lf 101553901350691461164236816) (lf 124809469231136) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 958547) (lf 1153003977911222292) (lf 958547) (lf 958547))) (node (node (lf 7748434236364146507923) (lf 112162266251269) (lf 140749300269104) (lf 7748434236364146507923)) (node (lf 12819308711) (lf 1144037462735044704) (lf 12819308711) (lf 12819308711)) (node (lf 136903762043081) (lf 124809469526084) (lf 136903762043081) (lf 136903762043081)) (node (lf 141303956185305) (lf 720658407778156566) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 4228128791) (lf 1117004866700378188) (lf 140750239694910) (lf 4228128791)) (node (lf 1564847) (lf 9372081008709192351820) (lf 1564847) (lf 1564847)) (node (lf 57731139018789) (lf 792710504258076684) (lf 57731139018789) (lf 57731139018789)) (node (lf 3514795) (lf 720660608948895770) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597587) (lf 3260753) (lf 1153029267484344352) (lf 1597587)) (node (lf 3959808043) (lf 1008905284121002028) (lf 3959808043) (lf 3959808043)) (node (lf 1663171) (lf 1022405086275698708) (lf 1663171) (lf 1663171)) (node (lf 7315497005) (lf 6789194530728616263694) (lf 7315497005) (lf 7315497005))) (node (node (lf 9887797105876965343236) (lf 3408255) (lf 8560145025396877279270) (lf 9887797105876965343236)) (node (lf 26941189365801) (lf 1135002771931299886) (lf 26941189365801) (lf 26941189365801)) (node (lf 16443449541) (lf 140752723410980) (lf 16443449541) (lf 16443449541)) (node (lf 2023603) (lf 792714903646765076) (lf 2023603) (lf 2023603))) (node (node (lf 10256777027746147745798) (lf 126455917879398) (lf 1153029269094957112) (lf 10256777027746147745798)) (node (lf 1107986675349635222) (lf 8043699252721969889338) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 12765696388194831515674) (lf 17181728848) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2056411) (lf 792716001816215574) (lf 2056411) (lf 2056411))) (node (node (lf 15100813457) (lf 1117010364392734806) (lf 122058944774212) (lf 15100813457)) (node (lf 17248428193) (lf 1035947767908565082) (lf 17248428193) (lf 17248428193)) (node (lf 9076870068535266394278) (lf 972854491232043020) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3195157) (lf 84667764539418) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1171591) (lf 3490139) (lf 140748226527264) (lf 1171591)) (node (lf 33538124849165) (lf 9371864818334892130348) (lf 33538124849165) (lf 33538124849165)) (node (lf 112713566560397) (lf 1022424877619511318) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114734831) (lf 1044913185855340558) (lf 17114734831) (lf 17114734831))) (node (node (lf 783705509597364358) (lf 1008900883591462956) (lf 1153022671488221232) (lf 783705509597364358)) (node (lf 11879686313) (lf 1035930180957028410) (lf 11879686313) (lf 11879686313)) (node (lf 122610110882003) (lf 1022425978875985968) (lf 122610110882003) (lf 122610110882003)) (node (lf 2007221) (lf 8560145015501272629268) (lf 2007221) (lf 2007221))) (node (node (lf 10805780631) (lf 963872580610506757) (lf 972881979022753852) (lf 10805780631)) (node (lf 2039993) (lf 9371927876426256826426) (lf 2039993) (lf 2039993)) (node (lf 15101321435) (lf 639588118269378572) (lf 15101321435) (lf 15101321435)) (node (lf 1720444884832141422) (lf 1044917583901851670) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 99517413531813) (lf 1144034161180262490) (lf 140751984590928) (lf 99517413531813)) (node (lf 11953940561512800755716) (lf 1117019159478976612) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 108807751488355205353373736) (lf 140746884251660) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3178789) (lf 1153040262198132762) (lf 3178789) (lf 3178789)))) (node (node (node (lf 79791760605869320014184452) (lf 3309929) (lf 855774093315112996) (lf 79791760605869320014184452)) (node (lf 1433647) (lf 9372080991117006307372) (lf 1433647) (lf 1433647)) (node (lf 122059348295822) (lf 124804905271322) (lf 122059348295822) (lf 122059348295822)) (node (lf 13577312605488242360368) (lf 972855591012335630) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 11879456909) (lf 98967724548142) (lf 882802289357127728) (lf 11879456909)) (node (lf 12550824099) (lf 1080981570393604182) (lf 12550824099) (lf 12550824099)) (node (lf 9076798001593970114710) (lf 124807723647036) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023655) (lf 140752387735572) (lf 2023655) (lf 2023655))) (node (node (lf 14698373275) (lf 1135009369739460666) (lf 1044953867785797692) (lf 14698373275)) (node (lf 102816351084699) (lf 8855419052257054507084) (lf 102816351084699) (lf 102816351084699)) (node (lf 1585320401323032608) (lf 720652911562194956) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 141304358904033) (lf 82469546754070) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 127005338443943) (lf 136348368306276) (lf 127005338443943) (lf 127005338443943)) (node (lf 14430036163) (lf 1022405085738827788) (lf 14430036163) (lf 14430036163)) (node (lf 892971) (lf 6124994650483552600078) (lf 892971) (lf 892971)) (node (lf 3211577) (lf 7010555469509138186272) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 548883) (lf 3162439) (lf 140748226265120) (lf 548883)) (node (lf 12416524455) (lf 1144050653854679160) (lf 12416524455) (lf 12416524455)) (node (lf 15638012101) (lf 124804099702798) (lf 15638012101) (lf 15638012101)) (node (lf 1663147) (lf 6493974567954688507918) (lf 1663147) (lf 1663147))) (node (node (lf 9597722763) (lf 3506553) (lf 6789194543922755797030) (lf 9597722763)) (node (lf 105015105904807) (lf 9298122879135705120814) (lf 105015105904807) (lf 105015105904807)) (node (lf 1761491) (lf 140754333990944) (lf 1761491) (lf 1761491)) (node (lf 974899) (lf 720657308266528788) (lf 974899) (lf 974899))) (node (node (lf 151734215417860) (lf 117659824472069) (lf 101160438956088) (lf 151734215417860)) (node (lf 16577405095) (lf 138550545711204) (lf 16577405095) (lf 16577405095)) (node (lf 15101272217) (lf 1022435875957178438) (lf 15101272217) (lf 15101272217)) (node (lf 9445854497302812360920) (lf 7969714098252183502870) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 4228079631) (lf 981902375437156438) (lf 1153040264614051902) (lf 4228079631)) (node (lf 17114325179) (lf 8855446079352376918102) (lf 17114325179) (lf 17114325179)) (node (lf 107598678076771388835266596) (lf 7969786150348663422988) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227913) (lf 1153011674895384602) (lf 3227913) (lf 3227913)))) (node (node (node (lf 172037) (lf 3424599) (lf 1153030366995988512) (lf 172037)) (node (lf 11611234443) (lf 1116991675178090540) (lf 11611234443) (lf 11611234443)) (node (lf 14698504331) (lf 1022424877485293588) (lf 14698504331) (lf 14698504331)) (node (lf 16980484301) (lf 792711605917188110) (lf 16980484301) (lf 16980484301))) (node (node (lf 11610988683) (lf 3539327) (lf 1153030367398641702) (lf 11610988683)) (node (lf 62125695688721) (lf 9298194936729743179822) (lf 62125695688721) (lf 62125695688721)) (node (lf 134154915823812) (lf 124805710315558) (lf 134154915823812) (lf 134154915823812)) (node (lf 1859763) (lf 1153018271562596372) (lf 1859763) (lf 1859763))) (node (node (lf 1253401) (lf 136351522529400) (lf 1044936275599687736) (lf 1253401)) (node (lf 171527639466008) (lf 9298077849736501100602) (lf 171527639466008) (lf 171527639466008)) (node (lf 1126021967331868826) (lf 140752723837016) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 68726792364093) (lf 1153018271696814102) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 11208532131) (lf 1008926172358901850) (lf 108857825820742) (lf 11208532131)) (node (lf 140750240481440) (lf 8855473103149164445786) (lf 140750240481440) (lf 140750240481440)) (node (lf 1908841) (lf 855760900383555596) (lf 1908841) (lf 1908841)) (node (lf 3326229) (lf 140747823611930) (lf 3326229) (lf 3326229)))) (node (node (node (lf 57349) (lf 3318163) (lf 1153012775078117412) (lf 57349)) (node (lf 97318390292621) (lf 8855419034664868462636) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062962225558880396) (lf 124804636835862) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1958119) (lf 855762000700489742) (lf 1958119) (lf 1958119))) (node (node (lf 3288473615) (lf 1035922479140667399) (lf 96762392444976) (lf 3288473615)) (node (lf 16174686353) (lf 1144016572014116922) (lf 16174686353) (lf 16174686353)) (node (lf 122610110881943) (lf 138003608895536) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121147479) (lf 1153029266679037972) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416393365) (lf 981886982274367546) (lf 140750239547452) (lf 12416393365)) (node (lf 16711622809) (lf 9371954898024021098554) (lf 16711622809) (lf 16711622809)) (node (lf 14967070935) (lf 1153002877862707212) (lf 14967070935) (lf 14967070935)) (node (lf 14093884496544902529086) (lf 7969849206241004863510) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 810742502000967812) (lf 1035951068658057312) (lf 17181687888) (lf 810742502000967812)) (node (lf 918844288368394372) (lf 1144050653250650212) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 136904835915977) (lf 122055186677772) (lf 136904835915977) (lf 136904835915977)) (node (lf 3309861) (lf 1153049058291286042) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1384583) (lf 3457387) (lf 122056797028388) (lf 1384583)) (node (lf 34637904994319) (lf 98967724261422) (lf 34637904994319) (lf 34637904994319)) (node (lf 1071978770662473870) (lf 1022407286104293408) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 141303419347177) (lf 1044913185855602702) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1543675923) (lf 981880385338818606) (lf 8560181059691454447664) (lf 1543675923)) (node (lf 101716973625493) (lf 1008926175378800730) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426882121) (lf 15234465852) (lf 66526426882121) (lf 66526426882121)) (node (lf 13872496543863466164312) (lf 693636810013884438) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10403094669) (lf 963882479369502796) (lf 17180622908) (lf 10403094669)) (node (lf 1126002723126591642) (lf 8486511192379956658252) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 141302345490593) (lf 1153009474932572172) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304224686305) (lf 972859989058846742) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 15503515811) (lf 138547525812324) (lf 15503515811) (lf 15503515811)) (node (lf 8486466154191170060422) (lf 1022424876948422668) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 811051) (lf 7010438366023221690382) (lf 811051) (lf 811051)) (node (lf 3326265) (lf 792721501521838112) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 999903581618815008) (lf 1204357)) (node (lf 15637749925) (lf 7527055302971760164908) (lf 15637749925) (lf 15637749925)) (node (lf 6107537483) (lf 1022435872199081998) (lf 6107537483) (lf 6107537483)) (node (lf 8389533805) (lf 7969714093854136991758) (lf 8389533805) (lf 8389533805))) (node (node (lf 10403045515) (lf 3391869) (lf 1153018272770555942) (lf 10403045515)) (node (lf 131404458745999) (lf 9150566940944269787182) (lf 131404458745999) (lf 131404458745999)) (node (lf 14698602707) (lf 124805576097828) (lf 14698602707) (lf 14698602707)) (node (lf 111830139851395718072385586) (lf 8560009907512451268628) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12147925139) (lf 119858847760391) (lf 140749836877880) (lf 12147925139)) (node (lf 12013854871) (lf 1135033562015170662) (lf 12013854871) (lf 12013854871)) (node (lf 136904298930329) (lf 140752723689542) (lf 136904298930329) (lf 136904298930329)) (node (lf 9445854497302006923448) (lf 1153009475603660822) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1288063580436119566) (lf 117656670470230) (lf 1044957172092174398) (lf 1288063580436119566)) (node (lf 12819308705) (lf 9298194958719975735382) (lf 12819308705) (lf 12819308705)) (node (lf 108203214782563847118798886) (lf 1153018271025725452) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178765) (lf 7010555466210603302938) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1220741) (lf 3227993) (lf 1044923081460154400) (lf 1220741)) (node (lf 12550758563) (lf 9297996777246626889772) (lf 12550758563) (lf 12550758563)) (node (lf 51132458688581) (lf 124809469132820) (lf 51132458688581) (lf 51132458688581)) (node (lf 1957999) (lf 999900281875922958) (lf 1957999) (lf 1957999))) (node (node (lf 13758734477) (lf 98967589584901) (lf 8560262118987189125158) (lf 13758734477)) (node (lf 11216124826914795126800) (lf 9298276001523035996206) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 134154513055892) (lf 124805710577702) (lf 134154513055892) (lf 134154513055892)) (node (lf 8389599349) (lf 855765297222090772) (lf 8389599349) (lf 8389599349))) (node (node (lf 5972893719) (lf 138550545784956) (lf 1044936275599786040) (lf 5972893719)) (node (lf 1405189058262794264) (lf 8855401027962940342330) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 53332555817037) (lf 127558583386204) (lf 53332555817037) (lf 53332555817037)) (node (lf 14020088513050138345532) (lf 999900282412793878) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 12013854883) (lf 1035947770123173978) (lf 122059078991942) (lf 12013854883)) (node (lf 5033746499) (lf 9372081016405773746266) (lf 5033746499) (lf 5033746499)) (node (lf 66528037642343) (lf 999906878811570188) (lf 66528037642343) (lf 66528037642343)) (node (lf 3277079) (lf 999903581216161818) (lf 3277079) (lf 3277079)))) (node (node (node (lf 598023) (lf 3514795) (lf 7969786163542802956324) (lf 598023)) (node (lf 130304007577741) (lf 9298167914032467279916) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966939847) (lf 140754333909014) (lf 14966939847) (lf 14966939847)) (node (lf 1958063) (lf 882783597659455502) (lf 1958063) (lf 1958063))) (node (node (lf 5435957261) (lf 1080958477629521964) (lf 1044931877553012784) (lf 5435957261)) (node (lf 3959840787) (lf 112162266447948) (lf 3959840787) (lf 3959840787)) (node (lf 122609976631447) (lf 1022425979412856888) (lf 122609976631447) (lf 122609976631447)) (node (lf 17114800375) (lf 122055723450388) (lf 17114800375) (lf 17114800375))) (node (node (lf 14564139161) (lf 1008908580172857402) (lf 140750776483900) (lf 14564139161)) (node (lf 33539064487979) (lf 1144016568390025274) (lf 33539064487979) (lf 33539064487979)) (node (lf 1144037465621479638) (lf 675616915288408076) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 141304358756543) (lf 1153025968278323222) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 56628003266595) (lf 1135030260460388448) (lf 140751984623704) (lf 56628003266595)) (node (lf 12027664485213765386246) (lf 9372026979807314968678) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1117024664621465800) (lf 1153049057351761932) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3359023) (lf 738678305993293856) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1384581) (lf 3441009) (lf 999903581887250468) (lf 1384581)) (node (lf 91277957880799342247591950) (lf 1144013273076580398) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 62127843418129) (lf 1130500274231050272) (lf 62127843418129) (lf 62127843418129)) (node (lf 1153054011731837160) (lf 5903633724897170210836) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10403094675) (lf 1035923580867362862) (lf 122057602498608) (lf 10403094675)) (node (lf 1098979476296319140) (lf 1117012566435889242) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12691900403601495359512) (lf 17181728828) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 141303956299993) (lf 693636812161368086) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 10738679956) (lf 1008918475777507404) (lf 882809985938522174) (lf 10738679956)) (node (lf 1564735) (lf 1080976068271964236) (lf 1564735) (lf 1564735)) (node (lf 1153045214564909216) (lf 738667310071709708) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 17249018097) (lf 140747555438614) (lf 17249018097) (lf 17249018097))) (node (node (lf 2751782949) (lf 1080990363466727526) (lf 2751782949) (lf 2751782949)) (node (lf 5973286983) (lf 138003608600588) (lf 5973286983) (lf 5973286983)) (node (lf 1941731) (lf 675618015605342222) (lf 1941731) (lf 1941731)) (node (lf 3522875) (lf 7010591498306157215776) (lf 3522875) (lf 3522875)))))))
set_option maxRecDepth 524288 in
private def p34476 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16e458a527d8c1a18241b851fba3f617ea0dfd28725024a6c9428aff0e4e06fc0db81db0ca22c8c944863f24fa4a5c5698383253149f6117927d24fd4a2630685fd055a0acc944529b8db207dc58e52998eae49d413e52978c1a182494ac38906e14a4e1698264a52302fc1355285a50a4a3e32b8b1ca50b4a1436c9286a51b1b0c58a528b8cbe29ea942cb15250a2ca43288b230c3e161c94081b70c7e076c2dc86c30b3e21a43c8886110f622742ca861f0e4618fc30685fd0e7619ac12482ad2513099451b52878cb62caa942c587250206fc31f81db250a167c58a85b9250d4a16435878d11624a12943c65116454a1631f860b0c12181c2fe84990d961aec29a87450eb22cac3a7c7250e9d4a0e3658744a503197c49d865703f549fe3068609045e4894569527d87122b4a93dc84724f322b444e47e391061f8a93bc725045e0e0c142875724eb1f8c44188b2a4e71b941a7871ca4e30cfc03787f324df21e43cc526d85da1aec084832c8b47014c2d1829103f549ae021809d089e0302183c041042606dc0ea42fd85fa1a9c18352698f5e040e44d87c68203040c08086ba80c3019403080950159499e1718370a4cb1bc409a526385c20cb28f5c6ef23d5133e26784d50d7549869308feb04223fea930c20d041e401a0abc03f02ae023a92fc5890b52186292ec1b703a5496e3678300a4b30de490d525780a608c411981faa4ab08541098264a04b49548168403207d0db61b6903507f640b21b6c401080e409214bc29706da06f412152558816101c813525388be494c1fb83c108a5494e2078452a4a31cc411a8618a49f057c20c924aa49b195c2138618a497014c10b808ea493083419b40018022000410481c8a48f10ac30c524591361f92921c0550826023a920d0550cce410291fc3a1073a3ff291ec3a107563fba91dc39f07520eb487647d191361f4291cc39f0752434291bc39f075a42c240bc899102d48d639686df246148ce39187f90ffa1e443c7889d109e14a4295868f0bda1d02918c65d07261d8a1abc35506ae023a900c4990e5e153c900522f915a1fe20f4c2eb069607a4195522d973a15aa915c8ad10b148863c588aea29345246d584432299481e3989206a42318e4134520f886214e28f9c37306ea1a9c302874a97bf1bc435d4bdd89322f6e397842b0a7527fe093817e86c30d845ed8bdf13fe2d845ee4bcd82ca0daa5ced1f510b12d86362872b0eea1d224ffc72523e62d845ce8791113a27fc3618bcc93ff48444ff89fb0a8215145db8b850856483c363837914ca2c6c31d80bf06a6049c22d8185060e0f540d681ab039e023a90fc72f093e155c900c4310a692e761c287250ff222ac3a987550d2e1b6c2f98b9d06d6058c0b28bb70e5e127c2ab84310a7947ce3929201245647cc44e879111561d543258395156547ce916872523e648840b1922f0d161a3c3a988af02de1e2c5db88490a5147ce39883770c2e08d453291f30a82487c5db522f8e4a058c91087390bd617b43aa88af02de1e2c5db88490a5548ae3929217047608d45598a650c961d544558791113a48ac916c2e3163548ae3988373244247ca912c2e906e148862a09220a4031cc4900520fa41e1cea90dc725244a1e4444e921b0ff61e2c45787530eaa1a2c2f5873aa4370d94348921aa45322bc913c8a10ff5489639287f911560d94909c6970ea50d861b086c1179948061bf838715660ba411d837086c30d845b0921317ba1cac58d82e30d9a4894302837106ee48049105225a4262f74911c72b0e9548860b78bb686c32f7c3698725070a1d4c457878b0ff6484c5ee872b06c248840b18367045a299458d86390d9a1d2a910cbdf0da61c941c28753115e1e2c3fd921317ba48847d68367045e0e3c55952218e5605945db92210e96180c90fc4990a750d865ef86d30e4a0e143a988af0f16221c9098bdd0e56487c0b1836102ca2edc910874b0c0614ec5e684910b0a1a7a910c72b0d4a10c429d521f97be1b4c39283850ea622bc3c587fb24262f7439586cb0e9618e4532822d06d62c6c16d812706860c02909cbdf0da61c9435f92130a8215145db8b850e5e10ac24c853b02c605bc5b083850ea622ac45787910f1622743fd921b06f2299490ec63b017e116290dc3670bde1cea909cbdf0da61c94909889d0f2222ac3a787530c960dfc1c28ab316c2486611d921785d248563988370a4271afc5ef872524231ce4907c62517994836392884710921e443c5889d115e1ce42f5874ea40f08d41ba520197be1c941bf86d30ea622bc3c587fb109248045c2920d240e2acc902838916c148160b2822f240a14a2906c54117ba482e39592098d9618dc3a5520797be1b4c392837f0ea622bc3c588490ff60e2c5b081650a5614a42fc92058d3a0daa900cbdf0da61c941bf8753115e1e2c424853f083e14ac0b28b6107162f7c39286d306fe1d4c457878b1092107c295816516c21cc40b18ab324022994901c23505d20dda900c7250ea622bc3c58849083e18bc8ff86990a4d47fe392864b04561d448fec5fb115e47ee4508872a3f31afc315873aa3ef1c9c0b28366a3eb22b445551f38c5a1ce435e86bf16362f6c1a98127060147c6365874aa3df14ec35c8376a3db14ec25284a7006547ae2c4865903f216d22f0c6eb0ed1177e2ef808d0bc1) (ReplayFast.packedGroup 6 0x1dcc58585410a7e2ca431b8ae4837f18140df875f0c02489296ac78b16564b263b592dea58f228442d52b982de4b9294cc6db25c22bc294ac5450a862c2c2a78afea5231b64323874ea51f183c35a853aa3e710c430c51efa5a247ca439c6a705de12dc1e980328f23197c30c478b8f1629ec11d8731244a1e2c94c47478c621de43a3478ba5ae4b2432587250e621e44594928f0f1621cc8f791f0a51f0e1c3258725251d1e463c892d702c60e1c325872525a21d523c8d2d7070e192c39292d90e624bd43c88b2925aa2c2c58a85850d861d5445785530f162bc444386db09261a7c16d92948f231e441c3864b0e4a47bc439878b251f22bc3aa47918e621e448f88b288f230e1c96b854315ca24dc49d816702d64a1c97a81630c961c943988755115622bc3c8878b10c221ec44e884910e64a3c5919291017e28dc115862d2572107496352b9a57214ba948c54315ca24ec49b845908ba107495883cb0a5e0bbc58a868f0d324a4431292f6a51f150c572893b126e187c947845908ba107495883cb0a5e0bbc58a868f0d324a4497bc1c50b2d4a3e30f8731017e28dc159866b084e2c5430c85b9251d4bd696b893b126e181430b823f04824bd4594854315ca059c01983d308a54bd6302873123e14bce2138452a567105c04751ef8c3618dc31c8ae5146e2c5420f822b0b0a17ea8f6c73123da0ddc8f782ef05e24aca978d26f00dd47b63988617047e09048f652ef8f921fc644587f0a5b30e240df92d89087210c3fac8570fe94bb624984c8a5d7140c2bf52e98dd61d82973c5a70bc94b6e319867ea4ff190c26343718d5e0dc290cc6430e9d483e3298684a40721dc2fd4d038c6a335621892c68f1b194c15141bf837e2bfc0b781bf15fe1cc490745258f16227a0dfc1bf02c61cc490185248a731c9c20f862b24fd149629c852515ca1dec5948543071248648cc4525837e058c3c68539127614942fe860303624b940c08473017202f4067478d8e62184435b83768a4b14e451b81bf02c614943c18b2325ca29ec159921922160e948cc45258a721dec0df85250f1a2cac96d81630e4e14e4594862d0f062c8c9728a7b056608ac90c8755115e1e2c43985fb1a060e9466a52e58e6208ec1c58374a5b71cc431f864b14f6109c94bc23b0c311e363b98538837f14e43b987830ef62cac5918b290c3e190c0df84c78e4e4b4494b91f2837f14e43b98b2b0f062c8c32181bf03461c9c90c87550afa22c43c68837115e1e2c42481bf034614e43b98b2b0f062c8c3bd8b290a864b945728727127613c428192db15e202e405e86db0926131c29783d9083a11b4237865f019d4b9632185390bfa180c236857d07b213c42818af125c71b6c24984c70e9e4b169628836a5b70614258845c837f14e43b981bea5571a9c35c84ba8f1f18ec3c741bf837e2caa3c7c0bf04d106fe39385390f062c8c32181bf03623f9490c901f0eaa0e2c1d288b514f63fe43c782750f86067a94bc8470e9e1e44345889d0e7148264568846a3e71c9c29585290be24aaa3a5c7250ea914e694b873123e62bfc0b785370a721a94301874aa3e74a5c96d872724122b9420f92df07124b8c295816323e54b8e94b88490f1622bc3bc8b2324321dac59586430ea94b861fa91eaa5bf1cc496ec6cb0e9148263989209252d4b6e94b8b0b0e624b6c0b78aff0a7e482457252dba52e2c2c39892db06ee1a9c35c874b0a6e18dc57f853f15c94b6e30291f0a3e71cc48f952d9a432468296bc38925a548661bf9218a52f0e2494b92d38e620ba41b952d18e4622ac45787910f16227442492d0a52f4a5c5858b2925aa4b4c8cc529796162ca496a92d3243121763c7885ca4331cc490c8a7b070e2cac17492970bc14b562a092c8a5a70dfc0b18b290e460e34595838b14f6192c3aa88ab115e1e443c5889d109205bc57f92d18a5614a42f6868f0e714b3e36584baa59b0cd415683b0a597126c24e8032a59305bc57f52c78ca21862962c89311614b0e219842f00654b0639286d90c8e1d422d0c5870b414afe2c4865707ea1bb42da52a1884e4a8295ec5890b1a07ea95dd1fd0e9d4ae634c85faa56f1e4443885fa909f1e3c42752918e620ddc1b881630a5e1a3c34c9291146e4adc316873aa56f1cdc2fd822b25314ad64508848a56710dc21a8032a56310b42148032a443488442452af8b72167a956d28b11614aae34a874ea50f162c2c6803290d718dc5948827a5562c523efc883104d06fe1c4886b163a16240df9217046a08ec51b87df250e1b4436d85ad07ea2bc2943c1db250d1f7e53d82b30c86076c2db83870fbd4aae361873aa55319ac953c89f114221f2952d1f510f51f7e31192810cd61f7c951c8ad10f54a8631d9250a513107c392927f915e1e2c42488ab0f2222742a187390d1e149a435c6d925120dfc94f88b10f1a21ac93f529f8c864a763928750a4ff1b642c3864303b649fc2cf5299871629ea944c2e90db21cc40ed8371250f190c3928229046a08ec51b8a7b05660e1c94c47e1a4f222aa0dfc1bf0fc2196c59586d903e22c723f0d287162a161431f81db0ca22c8c32b865f163a29ec93f929b0b3e2b4c435889307061f84944529b85d24a5a945c89310d54a260df863f0c1a17f40ed928124aa28da942c22f04f94a0611582b304f906fe0df928aa4ff)) (q (ReplayFast.packedGroup 6 0x62471653639cfa06247eb536187ee162c1e386baa6bf1844120823f0d764d7625084a300654d6e80b91690ad245c29acc6110c1e02a49435357830a05fc04c80c0a6ab191c2cf53538d461aac38b5339809e014c15253038b1207e499c47578dc619442c485d12605192632486d90ead4b6636392d8973f1b6436d8b9e8e431b8c36385070e351c7e3258647156d147e38f86a10e41147628e851ea6a3054c0a8871aa69f19449a6c42708e54d2e36384990d754d2603b802503a94d1e028805306654d167c78f19032638829a1c6c70a321c5a9a0d1f510c14cfe11792c787064cfa44fd2c7113d4cfe32592798e4649e299ec6c30c4a1cee391873a8fbb220c3ee533b807a010c22e473d8e461cf299cc5d10dc24c8a99bc2ad04f94c063288684a4f31cec93c9300a66b0b4c136532f807e01049975333807a0104163823104cd4cc601f8041127e4cbe1a982fca65b1834342531388124c4a995c1ff19814c4e989806ea65301bc98980b2a64f194c11d839505554c961a783890655193e3278762a64719342d75321893212fa423c847115a21642b5531f8ca60b34340531d869e1b9438c531b85d20caa98cc53f25bd219e4418866a62f191c2ce479791161e5c037448d891a48ae915806ea52b01bc94a81c8a62b219444988a2851b0a340fd47b991321ee228fc51f011d221e45088870d3d1e663cc806ea48b20f43d7c89b0f5d2dee2a18b7a8f431e8492282c2a6274c1c3ca483f907e222c988c7c903514c3e2a1854112fd4c363f887e68207040c3d048899126222434f530b911620fa3d5c8990f554c2636c864708e20f643ab92ad0b394c1e44d87a0a60b0574078808ea5ff013c97dc05508e14ba61bc88c0a5b3146c38d52a3937626e4047529993a2274c04752958fa21e523ccc799022621e43d9526f80de49bc420522ba4561e5a946c409029215a4280848f250720fc915c88b10591f4e44587d2a3e3057c04748ab85ae0b540474877845a0de41b348718ca60a9a436c72b23e120961b388250a5d1306199832b020a054409a44b989721a942604837a51e14ec30c84a7094a08dc1198032904f0bc417792b0904b1ffc40488508ff31cb437386550ec51e2e2b7922b108d1d563979282887f1cac94141bf887e2b4c3c58b2b037e181430085fd071a0dc61b887628ea3224c41b47438bf619a49518870887f10fc59481bf0c024b722a8c8090ffd10fe21f8743146e18ec57287290ea22cac2a8928d113a22b4423855b15fe107c96c45518a86151457f855116151d4621f8743146e18ec57286351646190c3a8874f115622b444e929525191d463a18a370c6a2c8c321843f0c762b94394861b0db62bc43a8875511564a244568aff113a1534946854516151d4636c8b1d0c0a17f43a8443f8e8628dc31d8ae5104a2cac3fc928d114a227444188ad10da22ac21f8697104d1d461bf838314f607e416282a2887f18d45918643162a161439486050bfa1d441bf838314f60b1421f82a28ff3150c3fc849915fd209e4128b2b070a21dc57888270db22c7430185fd24270fd423648278e8628dc31a8b23104a2cac3218729104e1d4243bc743146e18d459188251656190c36d88270e9d21ae16282a6904f1d0c51b8b150d86161431d8ae50e5222ac45888ad11262274444928d0d3e12443fc4825837e18042fe92e88ff7220c43647f98c0618042a1853515fd1d0e3a188ad113a0de4394861b104d1d0e11683790e521fe4455874316560e1490983628e8706fc30085fd0dd60e443b1443f83b607e49578b1c837f06fc595878b15a610fc57f8743164618cc31a863115ca28dc5948379045a150c946889d115a1fe41c291f68e8706fc59586430f162b4c3928743070a1d523a1c1bf16561e2c56987250c3622ac456889d0e862b9431d863710d628dc1bc8b288e8722cc4418877037e2cac321843f15fe1e2c56987250c36107c9448b290c722c5451b8585045a17ea21fc1bf16561e2c56987250c36180c300843f25f618c431b86390e862c545918ae5146e190c11684990a76058c97f88ad10b2480494c8b0b115e11f42b588a1070a13c43fd836b096e0d9c34883cb10494bfe45592998f162b4c392874f0eaa4a441c18b1d253229ea412c58510c220942cb824f08994bee21f81bf16561e2c56986030c022ca494692ff146e18d459187850c864bec578849f0a9a14d2981c3f50b594bfe0df8b2b0f162b4c21f928d113a22b41bc822d25fe0e14980c8ab0ff21c943a8869706c54bfe45581bf1656191c58e864b14f64a643c58ad30e4a0e143a952fb913a22b445581bf16564be636d874e887f126430186010a6a153c585843f164618cc3188ae50a8a2ca221fcb0b0c02180c29d8163037e2cac3c58ad30e4a186c33086430f0a18dc31c8b1515ca28dc2c2847d045a0e143aa88ab116622bc45688831142218443d88770ff619b42fd836706d610fc12486910b2d06fe0df8aff0ab606fc57f86030c02126429a52f7a45e2272912c66b055a0a8a0dfc1bf15a648943b58b29251a227445688470ff21ca497b8a3706f208b497c92fb0aba2bc40b292fd892614a297dc6010bfa178297cc37f23ed4bde0df8ad3244a1dac594928d113a22b4423863b15ca107c96f528d8e52186c9468738a5eb124c29352df8e524b660b2852aa44b) (ReplayFast.packedGroup 6 0x1d2c3a985f30d2e0daaa1ec387286d50ee1a1943985c2496aa1bc64b0e954e2617093888e0b1c142d6543586860ed2a0dc6e5283550ce1a783b4a8631bac918542f85d607eaa16c34305c25062a15c381045e224aa14c381045e21442a88892a84f0d3c3905425846209a2a11c2310c31508637593f787224fdaa0fc16506d1507637593f6a4fb0e5c17486eb24f9502e315940aa8371b1c1a7871aa833049c92d47678cb61d9aa0bc7390fc21d4a909c65724251d9636f8764a82b025c01953dd8cba4f72a09c4f50df54ffe1c593fea8230b141db540fa41a47baa06c2e306ed502e3168a48a8134b443a954078bf214aaa02c24106e9500e2db85aea80305941b585f925bd4ffe11d9266a7fb02fc31d8231058a09a29fdc18703163d5a9fcc69910a54fde32d8762a7eb06b404753f38d7e4dea9f8c61704d149f693e876286e3197411d8370a7df1b3c09384baa7db0f5c25c53eb892e12ea9f4d27b0a554f9e1e984b6a7cb08fc90a53e38cb61da2986d30d05854f862188534a7bf196c23953dd87261da29edc42b24394f660b78bdaa7af18e491153d5897e057420a8520a7a708d490a522b85c61aea244d22b09114f4636986bf278d4f3e31286c30e714f3611f824125954f2e37683f5092e140c27453c987164e329e3d20d0a4e17b42f88739278b1f843a753c3831615b29e0c85b10b214948fa93bf8e724ef62f5874ea77747d429385f10e9d4ee624c84b6a76f1f8439d51ed82de47b2264c18709914ed632a86e7082210642d653b38caa1b9c2da85ad043217a29d8c497096d4ebe0c38f5ea75b229c39c53ab820a49929d4d2b50a4d4e9e1e6880700dd4e963608592a747028423853a190ae22329cfd049206e131478f539d8362160a443c887115d4e6e04f80cea7331b1c28c871aa72f149444753958d8216ec37c53938fd61e529c8d05520921bd4804538f8f2a1fac160538d847648529c5c43127014e263648300a70f04bc3dc8788a70b0b2c164808ea70714fc20f886ea703126429a53558a7e4d529bfc39326fb19743b3537b8a8a4de63158738a6ef1afc9bac62b0a864d9c9b9d27b0e714dc62698520a6df18dc3a253678926150c9aac41f0a4d4d2e32d85550ec14d1e713818f1c094cd6374855d25014ca610d81d8a64b088c2f1531785a20b3c0475309883e14aa97ec7950fd60b0a97ac4f50ded4a36117836aa47b031491e446f8c1611ba944c3c107ed4a0632d8760a4ef16ec37b5253828e49c291fc12b025a48f63c38788a40b1c94984487385e221ca051c04d0145480e01a9328906f1cbc41b48258e5220925e6c3812409028602780a089834d1c26048ad81c64a321b8c72d06e1228630f92889137192c93b489980aa494a449c7291799224639293669117161c9aa46498e4a1922442c72f2695220e2c39316910318d499a428d80a60a3243cc2e9264921de39292fc90eb1ca443b486f8e4e4bd2434c645250121961d6923c90c70e7c91f43678e520d9a2c9c5850b2516762c3859c839700e40e541c9807207221e6c03b079902c601a80b0815b00d405640af806a02ba059c035016504be024812e8193011c06441e38096078a0f0c04b03c1045e01b8116879f00ec1e741e58096079208ac0370229044e01b811287c301341f043e3809a0f8a1efc04d07bd1d4e39287528b3f161c2cf485f9142218a34fc8ad0d3d215e4568868906b22b441a47c1915a1f02408c87910211f5643c87d48f4b21e43d247e990f21fa2417c879105d207643c881c901f222c40747bd91161ef23d8c88b0f61206e445881a9073217c41c482990be20a23e1c85f0f85214e4419202908b220c44048339126224240ac89310c9201e40388149047201c4224821900e20ca406c8071041202642b886e8fd7215c3f547db90ae1f6a3ebc8570fad109644d84249007226c42947d9913620323cec89b10051e1e44c87868f3722643ec469f910a1a7a2fdc8750bf51096411842480df1e7403747958f3601ba3c9c79500dd1e263c9806e80371e2400d47ff8ffe202445b929ca55f19042c392ae90930e140b283650d3a1c941b385f90d2e17cc94e88af1142212429743638e520d8a1b5c72906d50d96394836486d31ca41b447398e461ce23a0c7230e811cfe391873ea3f31c8c8fc452b8e4e14aa297c7270a5d149e39385268a531c9c294452d8e4e14b22cac5850b29165e2c285968c9f1cb432753238b124c8a9b6c63326014cee319933a8e8f1cac3a3526580a249922d1c2150b454b7639592dca4cf1cc4933525d8426497214bc0a5052d48c6396923083f7014c0fd43f780aa0fda3b2c72d0ec91d8e39687628ecf1cb43b347618e5a1d823b4c72d0ed1178639685e083a701040e945378e5e14da29ec72f0a7914d639785348a771cbc29d47498e561d220e1c58d03850f262c583c88b6b16242da413580a204d2067c04f019d030601e80c08b6716242d945b18b1216c22d7c5890b5d16b62c485ac83a301040e841d9808207620eac04103a9075e02081d687af010c1eb43738e620dca1bac73106e90dde39883768e8b1cac3a2534980824d22999c63526654a3e397928ea57b014c95e52358eda48d29b5c7f5067d4da612682491b0d4d9e1c386488f0f1e1c00d53658d8e1c62051c3fd0919028606780a1014618627cdcf9b1fd2))) (q (q (ReplayFast.packedGroup 6 0x55d42b485671a6155d669285651a4555ce2c69571843e0752ab7c4930a5120264048794aadb16242c584d307ed55ae98380aca96300fca58556980de201c1e755678b12275c4e985b913b555969c982bcaac70c1c1515561819a4a1aaafc79b0f11557610e81d4a9f708540fd54b181fe026494353618b124b9e04580890bc549be0b68169006527c632186d3253924e620992e6824b01240928e04925b49bc27e4843867e210c27f44e78bfa18141534125809a012c7338e2d09ce169c2d485ab13e2049438b94fb0e310496092804b1c5a0c54721804d1cce139c2d38e7d125a24e4739492d809638b409283071c56309c614804d1cce139c2d585a71cfa0c7c49649f1809a399c0258e2d09ce169c73e85ab024a30a461386a7062a0c1c7218e2b296239cc496d4c1125a398a273c125009638b40268e6700a230a46138327063e0c5472189f109b6139c3908e7326c252c473e49f1809638b40268e672512398c4f886c7060e38ac9b0892d1cf94d8610c955c93e3013473392891c86012c7168c2926c2104420993991ce60c1c73e8e6313e238aaaaec4130bc952c636389398dea24e2092c04b1c5a01347338c29184e1b3c092831f09cd0496367804b1c5a01347338c29184e0494aaf815102a652c47218e730b4e1bd473e41258012016caaf81252aba37a4a52d4a51079557e367804b1c5a30a46138321064e0c549368134aabb016c02f814f02a6389c73995590a014b9e10c92e693e31bd42c789f0aab72044420492d8b1e24b2273c4e109ce1aeaa58c08b07ee0f1c19394b0aab315a47365557a4ca52c2aaac1b703a1554e17486ef065955463618a76a7cb0bbc9f255178d82545aaa1c6df2a851c1637087050d7541de6d9907704964372aa7c0e927355536249852eaa0b5414446554b843a0762344c6db09261a22aa4d3b70e9d1a262a093c68d0f1a242fe8686aa8f066470c5545829e04d293dd27b0a59550e1c695418eda1d8aa9fc6d70a8213d49cbc739272e1bdaa9ec6eb28a51da62ac876890af215c44e553b914a211433455398a4a1cea988c797262154de3729452aa6b170c37b55338796164a9b7c6c70eea4dbaa29c73128a554c645888330ded54be0fd832aaa2b54542ca552d81ba0af405693070fc954ae37c883310fd54a610f81d8aa4f105c1eb552585c21aeaa91c6430c4211f43345521855a19aaa7ec6430da6170ca7e929caa3f0f4c1e45509aa1222caa8ec85f10f9522ea4588b0aa37170c2ca9519aa2a1be2a8bc5c30b25545642f888eaa27190c450874eaa230b9c08d8300aa1f12649f7550d824e0bf2a85c5b90b255426422866aaa0f1b941a49262aa0b47d43a75503a54a1d3aa80c16f17b953fe23e85450ad553f6952866886c30d845e44701820e042438487010d75493692683f6a9f71c5438183150b5d53e608481070d7553de06c80af0f46206c1ef41f5847207d4a7ac659054553ce01480e903e6033aa5ac5a50f1111760a994b488ab11743018454a9e3044c19b94ef8fea1ed2a67c3fb077a044ca6783cca9db038c4168486a9d7001c05754e98b36078a2d2c79b03c209bc06744d98b4a13641fb54e781b600d402480f70f315396302861708b1538e0d487c729c31ebc08b483f80da01a4032883f09f9537e38a84190bc911d61de83cc88df11bc23a4f6d809a01247b654dd8caa1da2a6dc3cd29b3201c3d454d781121482a6ac0830a414e062159380a69b196c9a654d38d421ab425d54d18bfa182c22c54cf900e1edaa66c15d0a41532e33391e8a553187c95454c988021e5aa63c6ef0cb207e42d746cd8c06185c13243318d9a488a194c3310d5e0ca2a62c22508321c542f4433d8dea0cf2a61c5210d8e1b8435d54c1895212bc35d54bf884e1162a47c0e7291d52f608586baa97703dc08954b98376075217dc21f005a040417d81d48faf01ac033806d03921f5c3da87a7296f044c00780aca96b136c09a54b386320c3435d54b1863e1aeaa57c7d70f4d52b63e994ab8f4602b2a54d4690225529e07c8112a94b1ebc08954a383c61e6c3e754a18d6e1aac197549fa4520d8aa4ec21b03a94aa69548738a9371b3c0938301060a526610e81d2a92f1b9419554098a825022a4ac1b503c6524e2cc85e4a567010c9595491a5e201bc3df880d025e005c1ef448d881215a4071848ca91f025c060548d884e4872a45c8330df1522636086d30df22254446886723ea164c2f5929ca90f1a7c4465485a62a164aa41c69706c5385e06b80d51fe5122e07180d91c2d12162428067091552062048d2c891307fc24445cf8f2a20242e7547f9fee44142b490fca8fb1b6496092ad11054a262079288a8f720cc4585479836a0722a3bc25b03a551d63a58b9d0add51ce316873e97bf1cc41748bdea8e3195c0fb85b4a8df044c3d787baa8db192c94e4e1b8326386aa35c2e9065951a63d287b2a8cf1b4c3a9437187320dc2a32d35f2429518e17493c8a8c31b6c3a9545f83f20ccaa2ec62b0e7d516e0828134a8b31a542f88526a7130d249c45457916a229ca2ac74b0ea617ac3458738a3ef08bc8fb545385d21aeaa28d43f23dd513e3699416a87f21444278551116a50faa26c2e907124852a25c6570dda0fd42d65449915e489c4495447871250caa22c3870ea5510e0b2943ea88350b4593543f870a) (ReplayFast.packedGroup 6 0x104c2d383f6ac7305747f69637a1ba119cb15560f81a21e62a52c0832bb2363c22190d6a0b7037c86b43df902e0f7a385c6ef0bc91b2638590c90422437c104905b040642643648f2f1992332ca5280ff05f63e74191819521a1556e0ae95d8a94b1c2ca5282e724b55296016870b2192082482d81fd03a90f3e1e790d8a927529427f481daab613f23ddc71121c11c2e0138023003e00b40178cc919960bb4b07905b03fe082c84c90df062e1eec2d3963526ba1aec38589388f770d3c86a960f20b607fc84c83170416437c17686c91e5e01b403481fd01ea009c011801f005a332466587bb083258b4261935d025e1aec3df84af103a434c1de949307c51eee86a960f20b607fc84c831705da1b24797806901ea009c011801f005a332466590d9098a04bc3dd87bf0f5e207496586bb2c6e434c25a9638ac6f01b41de83deac1f1b24797806901ea00bcb0786ef062e1b943789099040a437cb1690d92c6a4354262812f0f761ebcb1b82f72c73044c756563783fa00b40ea563588260fdab16c15f0832582eb058520ac1f332c664849d005a07f4b1646c983fa332466586c921920c5418c960e8d931b24101820921320c1c82d56338d9e0c1ab17c70d29f11b2607e86c9020e496a364c6c903fa332466583150dde583e84c962f03fe416a3b1c7631fd91b2636490df040a084484c831521911b2607e8ead00da01a40fe80f51992332cb0794f90d9258cc2f2560f81fa3ab40828f9d020e07f4011801f0d420c040a89635011e583c0d68fecac6b01b403480f52c67104c20b90d521ae434c08987b3102211d4b18c44121b558be084802d2c5b0bcc0ea562b9c6258a60c681891e5e04147ce562781be110c05755bd8dea56f2b12c445015d588e04a80aeac371ba42ae93e2ab7b1d8c86454e987fa0f7a1e7d4e92c363e741e78f2f032a56f2b10c4990a75587e22290daab7b43441d390e08ec70eb487043cfa9d20574189961b1f3a53a40ae8ead21b604d4084943b21ba56f4add815d026a041cb058cc91996157c32d86eb0ec653041d6876d21a60cac18383cf20b5587622094ceac3753a40ae817502e6363cb0d945b1e5d586e75690db02ba012407b813902261ecc3d290d701be111405780931c62013c07490dd08ce43541fe94cf0f32434c0fe9619808610540475615867e4322a74cfed29d24374b0a8ead09620474ae68f2f030e3e740bb90d721a6436c6c780db0ace100cb0bd6052c1158567f690dd29d23324665811121b606140bf80992bca3cbc024818d031e03dc71890d101ce119c067846321aa11ac14e829b21ae426430c856707fa038c08987b101ce53b43cc843903fe0304130905aac2753e409a561188ce4352b07c18703163cbc18890d0ac1b0c7419286baa9d3332466594e8ac1743742b990e0ac131f1c0d4560788820f32189c0fd02690c2618983090d75581698387d92c0553a60a0814702763ab48648f2f095612cca594813893214da1e7c153079e437c20c96050a410f3e86b844101f2082c203858f079e204c40387db0f6e044c0a190c9062a42640da9605299a1044a7490d4ac0b15d486e5603888e0f3400980aea9930134a6455fd81ba57f2b00c01f0046023a17cc01d0042023a179c2f905e61aeaaffc3fd090d52de98394b6abfb050c106824d2ad70cfca7887ef001e55aaafdc143249253bea778116abf3111c05755f7a9f25732afac3c307ad57ce37186e107ed57c602683bd274d57be17981d4978b08942f24ba996ea2ea42a18bc4abdb4a24af5c6570b5d57a60a094a6abcf026c04e8618abcb135caed55e3806e06a43e387c90f5e57863cb80090225555610995548f3300dc3cc55df806e05142048798abbb0ef42cd83e0abb7054ca2d55d9807a03b404755d7879a1f6440c55a188de109c23694d108c3197cad0429588c211a430c428b85160a5430c55d581f2533aa57c0b1295e51e2ae9c03107e207eaae8c0890116169c2f355cf882e17a2ae6c15309ae04d2ae5c04b2b931e54ae3c7f5066d571602584010b361e543ed81e2ab8703e4922c1450226491427e55c189be042409a55bf84120cdaadec1b10722157caddc4310a7556e60fd8029019d072e0ff81b5039556de24b85070d8e12f2002c81d25e200141ef55b5807610149785255a4aa0a3419655b3813e4a1aad7c6112b5d0d261a4957cab63014402994a0983b035460e55af84d6527413455ad8cce3222ad5c59b06c156a631c86a32445569e22180df016556960a18112970f16e45c355918b122c4458a85bf16254caeac88d11080634b264ccc99265632b2ad1c0e72b43025c067559f808200f413555978c221adc2c686a304d20994a589596ab3b4bc437a87f30681566e06d9599812a02b2a4ec58d2939565e18081d4ab03560458e559599e615a467a4c998416081464c5593807600e465055918816101c6855295836a4a52a70d4e10f25563e06d80e317f156363cb87930f4652de3d794b6ab17181c307846cab130bdcabe5587996633641008cc09967083c1028cb2aadb1044ab6558584ea3092ac1cd250cce334aa7ec61d29f956062dc8b22aaff2c4c2dd8b1aaafb1634aae557b97862f042e18bc8978716ec2df8bc2aaf3163c6424c51809a01246284ceb9a9634dc37a8ceaaaef1aac35b85890b1a07ec1cd832caaeb)) (q (ReplayFast.packedGroup 6 0x590e0a18116a1af088486b56418286529aaf7c14102254e5636a9394ab9f0874af74313829a0c4aad7c21f2b9d51e60ff9478aa2f1874a8b54778bfe56baa38c6ef28e1502e10d94769c2f036470b448b81ca122a86ac61f2815222e36c888a91071b64441428d842a0a3243cc6e510f1118607384608eef1ddc86a4125808e0492a6ec6e729b94976020925ca3fb161c8fe92c0ac7f1efc0538170a987063471f42e785ce530ab1ec2c7284958ee910929cac731bbc2da51f1844247c2b1bc21b03a158c611185e8ac5f105c2f2562d895a12d435d5491898a03ec09747638cbe4e6a002c04d098a000ea48800500061d8ab15c049027e1e5ab14c67904ba0b62b0fc05303ee00cab0ec65f08e1585607c8145022558460a58796ac1f18d4341560b82961bd4280400d8076203c3cb800d07995776075939aabaf183430b8476ab7b040c0d4555ba766177aa7bc5fd0c1a0992a73c7e90f95536e05380a50c3153561e083d6a9870b9401954bd8062074aa5dc651084e18cc30c481d903a0f32327c6e90c9d48ae398922aa94b05ac0b39286a56f0a2c91cc0eb0141435e10e8262a1ab18c421f42a9810e5352150c2a90c1a0a82869c645050143262c38641256d3fb6174838927a53e760a78f9d026a129c29a47bb85d20e243dd4b9da4322e742b84f9d829e5704a2d853a8ab3127c2ac85349e5f1f0c45a4ead8686498a718c6a70659332e1d786828f770d3c196470d8d7e5522364c1392975137693295c10d7509b6271813482031dc4327401984da040479780fd1d5a006436480f5069653c486443cf81ea044a136c1011e5e03f47568019011202346648ccb028a050c86c90c909ba53e4386960b09ae4372080c019011202346648ccb04da130c1e78139027a04fc75690c921b20404b0543cf84da130c3dd83ce9b1f57ac1fb47bf821a52f23ddc26d00921b2426290d521ba1eec2338e3121ae10246c78f9d01fe3ab401b87970f4658a43df8feca0b711145e1c0931785363e13690dd098a435423381931c612f0e06980ae84db09b47f68bc3027204f475690c901fe3e740ca923897872f0c08e8eac84b3096430c4bc381ea51bc07a812e8f7f436c0ba8d8f088a024c057426d80921b2407a802f0276061c7ce810d021603fc756803721ae038c13693868ec71efc0974703836a078200cc11d00311366208808e84db0fe420583fd21be43546648ccb0806102486990d9095e136435d41af97860d82080c7030e1a040200cd0d70ec652940a7905b0032437c0d790d9081a09b475686c901ea008c00f879902260134023800d0f664354718881101d2023c20790d32c620f32a52d05b0032437c0d790d9081a09b475686c91fda435c2b495e2a7eb1ea484cc821090d416e00c90df035e4364206826d1d5a03d486b80e31fda436c2b181130f6e208cade85008ec7006486f81af21b210341368ead0d9203d479780490f321d8c26290dd0f7643523b1c1130f6e208c206949309fa1bd40d3876321911eee23390d701b238c20d7c1af1fda1eecb1b90d48f77435c136801921be3ab436481af1fda038c200804d0f7506be1368ead0046007c0ae90d7035e43549fa80f5082a58fc86947bb81ea1e620d7c1af1e5e0574011801f005e33246658411011e03a471881931f3a043408590dd0e1310440ae84d30aea530c1fb41af82ba008c00f802f1992332c08481070e12435420884db011e0fdc0d794c28e13006486f90d7081605741368ead0d9203d4011801f009a1c2486984152c1e023a384c1051f3a58c4aea426d9d5a04dc0358139028a050c79790d9219204147ce826d1b1e025438490d30f7643541de870121ad1eee6648ccb0822136c26e962f2c151c260838cc919961054a6084dd8e061374b0547018886536cb13426d9d5a04e479781432192051486c81411fda01ac09b801921be008caec8411082a435486990d7077a58c4aeb95dd062a426200ccead00461c0400c8141028a3fb413690d880331c047568023003e006486c841904da3fb4384808f01ce58aa384c15f01ea432436494f080331c2475686c901ea044c3d687b30f36204482d84390f76434c2028475079a435400c84131272179484c859903c5416e75680f509e2435c86d905b0826105c86a961d21a5416e25c802f07ad1eee07a81130f6e208caad86c90046436c86b95df081203642b180d101c638c427e92b31fda053c79784c52c224372384c6f30f7603d475681130f6a1fd436496148e033ab4aad8d8f0e021c2486c80f50d92416cb1d4709aab61b2407a8023003e106438484af21a65294797813929ce023cb0580d10f320fec86a84d321b9539e09c86c902ba58e47f690d507f6539aa52c4192ab61b2407a8023003e054c04780d1294a1e641fd90d509b6582aa52c1051f3a025400f84190046054c047806b0282050c7f690c9294a03a4b1690d71c62130c26d90d5077a53da380cead1992332cb0f8139028a050c79790d921921c04b1e94f8ac3f363c82d8ead1b1e5904b0f90d6ac83556c07a86c90f320fe408987b30f4a00bc6648ccb015e02547ce810d02161aecb2090d909b243541fe90d6ac8303d4364963babbe435aaadc0492c763cba9b5d36b0f6909b620c955a84c7098c302826cac7f58c4a67563d89ba58b2b1dc02f009a012c86a90990266) (q (ReplayFast.packedGroup 6 0x107c29f844aaf0718e4436577d82821e62b69c28f0b61222637396d290a30b4cbbe45f79096214444485510bee0da2bc0c21f05f95d5642e9754a7c3156c9f0577f8b7e16ec589486fa56a21babbec78f0c1a599a2b5c85b0ad55dee32086689cab406c0c68e54aef302fc13157778726586abbac1b12ee7154c2be54878b0a521ca9a57438dda5d0abb8d3150e715dbe3288470aedb1a649aa576b88fa188433657698c8619a2bb3c62114995a460159690948715042a28a42aa671a0c22985b72a655d9690f8520aec7058c0c151f38e5e47caa7ec9f1116220cca7e85632a695d86397843123e614ec0b49286aebf06dcab8480b90160f32baec3d7097d5cd63c19734a633107c98c575b8e52192c1178852aeb31ca4116862310a55d5ea8b9535079613c425b55358d8254d2a11c72b28455d5623e856aaea71b04b9657518ef64b72ba7c415097d5d362898582ae9708b45115749844a1a1aba3c6c10c4e16522bdc5030aa615ea45bc4f50ad521262068796904b21242a888b710495d1630b82a4ae870fd427757418c621de498f573f88c61862b9ec1b1076d5cee12a825d0c315ce60ab8184ae6f06c41dd573585a65cce31a9300ae63174c376864d07da16b2b97c0b9085a1162b83c6412e0d5a062df8882a847197ca11425184560acc12852818ab610c4b409280a66b1dc499a551d8b865472b96c5c32cc159de11995708b6b59dc2da486b8cba21aab95c61f0e715ca604182d8ae4f0fbc1e4537f8ab64dfa2cec5bf0b395c963699218ae47190c97c57218b12177c6a556cb8dde5b2ab8fc38313e118de31b9222a41f0b34907571d866a1bf2b8dc82f090d5c66311862114895c5e3188779087d1da61708343065515663b4860b0ab15c563068268ae2707cc195453d8d725aa421a853cacaf5954b2b8534ae2305b421b853cae1f16ec44545a18c8e1682963c379045a18b4963570d858a0ec2b85d46327ca07eab84c16f25ad5b1e044834b2d8d2f062e18bc0ae0f16fcb5992cd0cd55c1611882c529e95c0e30e8852ae0303e4a7856ff82fe061404c8170adfb03c4b7dc21505b15be6351925d05fd5bde1c8961aadeb1bac1c88100a3ef0e048fb56a985d65aa2b79d17122fa1bd488f56f18dd21aeab77c6170a755bb6020803f06095bae2ad93e28ed31ba43b456e98c8e47f2b73c8a726f15b960b2943f0a515b8e3288682a6471bbc99156e1842607eab22c6532c895b7ea988752ad631cb432e9296a503156c94044a788562f6c94784a5094e5ac430c54bf8c6652fab6ece571eb2063480e56db884e115ab6cc62b16e943ee2b390fa94c7298c2dd8a649c5f063471756d787324e32b6ac2e102420d1c18056d38caa16b2a11c6392b52508ab68c0e90141128e09984a3021d5b3e377832aa6bf1bc49af56cd8f6220b2b65c6570b595b26333919ead8f04d419656c588161e5ab61c65f08e55b0637085ac8507012c0238282ad7f1a9c357871cad7b014c02a85b4ad0f1904b4356bb883e112ab5cd28908d95ade0db832ead6b06dc0fd459f8c8216fc36a859ead6716fc36a86f8acb70bacb2d56b1847a08e401950c9a19221eab57c6290b255ab605f94e50f1d5aae24f86baad530bb401945b38dde16ca1b3c52d0bf20d9a8f9c65f23e55a9e0fc832aacd3531cb3491eaad4b0c3c15356a38cbe11b2b50cda308823682b4fc08b011217a2a8ed5172a3a19a2b4ec5f5111109f63f1884504fa19aca01c1db28055a6e0ed833527415a66301861704d55a5e020803d04c55a560b8969381fe06121cdc65d073617825c1c6210c3a2e0ab48c02f02e15a3e3df81709b4b44cc2218da4a48f18cc923568d81de0302726cf4d031a3932a61d00529863cfab45c0bf03095a260ed8868ad0f16fc335568584760dd2b41c5c317c15a06356853cacff113c2288618aa371874a8d567d8c8a19aa2d7c6e10b5d59ee0c280ef26ad426684c806eacf3170c5e9567780aa0fcc0195675842e07ea5f2c5b917c959ce32f82a2a74718343088617274559c60a98134a9eb07e4a7a545f8dde517a5e9c5bf17a559be0f982a0acdb057c19453a18daa19042df859f27421be2b35c45508b2010c95853a9a5f2124c9d488ae84a7170c30e88670fba2114a8b8253088619c2b34c225082617a2b33c2d32ccb18d43425663a106093c6dd566190ce21142ca82490cd5597e0a88134acbb07e437794c7065616dc19a86f8acb708e40f981c2acb318943618594acaf10dc0195655894a10d429a53e9883e150c9f493ceaca718742e18867108a545c2208668aca3489c1b5564f8b865936a4589f0ac9708942f455098c8618744f885c32a11489632c94c703f216dc91256498ca608c4163863505460c1c1325647846a485ab22c2310c6a1862412c1650e961d4c2f985f10d2a2092a95d52b0cd54ede9db929ca92b07fca4a523f809248faaf1c1412bc5210e0a588428007012400154658e625192902c587240921ce35c8872a3fb1c948fe563f8c2658fa002c3ff00092076202881cab8f0824ae34709aada1c22a49c145292557c61fd95f0a95f07fca5755c5840a5712382c5890e09565e2ff9596a9e3050ca78448d829212329afc73126bd2f363948bcc867b052c19e470d8da61c32b02c0db2c09537e11294dea92304fca485629844658a2b05c40d2c15) (ReplayFast.packedGroup 6 0x327610c92bc917b32746718c8119c200e40a484090a022104978804d009622f466f8cb50432490a5f1c589010e02142f14bd38b122f4a5ebd26f251d2f4e5e985c30b722f8a5e9c58917a62f5ac1ac66719b5495635586110d6e17fc2c4858d24a960ce35586a30a2a1c72ac1d5831a7d56b664995ad18f9495692a94a0b0631ad435197fd882a12eaaf7c00f2bdd5ebea7d832aaf530b1495e55b3820a56cabc3c6ab0b121a8c2ef82190e36561620c85e29983561466053d1871e0ee29bccb2b163216ec59052ad87b2168694892ad0b413f7e7ef8ff7049635ca97fd04f23be15a48ea4969892e1b2c5ef495f8ace15948e7495589264f4242fc62b0d7e16fca9d93788bb7176c2ee808e908f1afcbd7456b88625ff2038c07109ab0154bc344c98a8260b42b5407189e213244af884712de217c4ad85412f5225349b980710cb625a44ba40718992257c423896f10be256cbd4894d00a6008c0108071004a14e497f889d24124d9c4aa855d09aa16d44ba982fa5222b3a97fc54125fd60b695a852526aa1a3cc0157a980aa013c21384710a82196c32b8975159e4a44457852525ff4f3c4b0485f908e25bc264895f09e2155c218855b12aa25d436d97a924ee259c90c88af25fe17f432b8acf12c216e442f57a992be0154027894d0a8a11c44b4c63f0ca21d3cbd48966908f0154027884712b610c423885fd10d9211eb8b89670992257c278896912aa60b44a6847d0a7e211c9c1582d899201e403a936f0a4125a6b8b896712c213c42ae89752f96141c4b452778ca20154027980a90ef1b5493b485f8c4a1b0c42f85250b264f3c1e5854108a610ac4ad46dd8caa1b9cb5e44c9899215cc2ba80230042153c4ad81710a2a21dc567804f00ee01e44b486dd0ca2259c2f385bf26c74d8c82a46dd80aa013c36e487780aa013c32b86dd88e2602c301894d087e150c4b744c98ae615d402a804f09e2154c2a7855512aa256c4ba849309922b3c32b96bd08e21b843018969087e4f444b744c98dba008c010804f00a2153c2aa817112b625d49a28647305a4a7443b88b10ea21322c16c18f03163bfac15c6510c0619fac14c41108d9609e32884310e5e1a0c91c8470a6fb0e4c2aa937cb04b1dfc98e582380a20154277582185160282c0fc385288a48a4946581d884214bac0dc6e51109136602a84d8b0331ae41b958178ab6204ac0ac65b30270e442f0581182a2516ac07c16325ad60360a39310b017109c2385809871a1d9e2aa8766b00f0de41168383300b192c93c51fd8c8e08b431791fc8443088416c58038a864de2c00c43d10a55016067939b28095ffe0c48e58affb196c23b4b23a85a2c8a3b3c7730ecd5b0e21396c2aff74b04956888aaff31a4439d57f789324f823b0c6ad0a621d82b81c5852e055fd605c845a889b227439c4449889a17b422456bb8b121792a4fc62b0a865aea93cd2792fea1a44a4f57f5a53a1a2c93c47f98ff207eabf9c76b25b95fc630f873aafdf1b6c94e57ed843e074abf5ce45201606347a257e99ea2063472857e78436074aa71c14129c54f1e24986db278d5f9604c8032ad571cbcb5547ff8d3a1a541c187ff25192c2ea168b0aafc747ac0fc846705410c0e3678041007e0c0aa01c6450c3e1ce445287e3056621a4a0192a8afc30e4475657df9c3e066478b57dd9c863d0c0c690088fa7081c15e87e70fa61e5c00581c8a94706d4a519478a52b012c94a57db82ca507c34e8528aef30714bbc57bb8926059429752f790a65eea43ac37910ea4bdc99e57d9913a4cf297ac6d725e958f631a963cafaf185c22948838b76220a9dbc38506f24edabadd75b1165171e19b85c704125962bead1d70af240f29ddd20927755f4eb2993a8afa30fbc23656ef82de5bbca0657cf8f060b3434352ef828e06a49778336af9b1fa415e573786865cdabe5c6d32e4a51eca9a57c9a332064473a57c7a8962b3a54bd4c7152d5f163f0874aae870e0c3a55471ae860fd4909947102664b0aa41c74b0ea617cca414101871a0402be1c5e50d0d51be07b813928dd1f563ea87f2af830adc23f866caf7f0e1492c57bd8c861d2a869c22b0566434abddc8a5279d5ee6904922f17995ede3299246a4631dcc91857b58d4e1a84b5357b38cf218629a5c77326955ec6341860308d95ebe36a861f0b7e4e5a42bc61f0b3e215c39c57ad827a5722b1dc0e9019d21deb1d8876a9171b4ca459724af5706c41d84bd58b7e16e45ea48098a2a1b1c38d45cd90121732bd4c47d24595e9e20883f6af4b07cc11c82a2af471b8c38e57a1879612da9b9c62b0a7e1a54345937326a9515e29f853928ae1d4c427869526a9227e44f856ead1f536cb475409a8d21b229d6d2d123de50243a5884f0d1617ac9d6579f820a5e7604f8170af370f5425c4acfa85a2b3abccce7b031a3e0abcbc541279d5e5611c91f2af270fa423757918d1e1ce2bc7c55f08d94a560ff9294a5b71054021804f01d647c2182c6cf06091e4632892da847708ec3c856e7909e5b9a98ad659262a4f3abc6c6330d095e2e07b8798904b0e1441256f98d6e5be2923c72f248d0cf6108833ca797154c9e55705871e5c122d0c6d90b415b6e31996da9707187c5c155cf8376573abc4d243011e5e1e027846ea96b012ca5a55cb8072572abc0c3512f015e1604285e88897))))) (q (q (q (ReplayFast.packedGroup 6 0x183c2af9577042e4af4238811d2ac155de35586b70d460cb4abb875f011a086438c8520a82b013ca0a4c19ab2a30dc0c3818d18d2328460c557b8b1255eab96c0fd250d333607e95cc9943013c92a4c83849e09346508c8319995c862c6858b007a5f92b7cc215051e4af2b1ac09501ba02b2b17c7c70f5e590aacbc29327350f3e04b83cf250d565608886b52b271a8c25f557d81ee04e409755798ebe344aa4ec01101590c0635b86a306025272a52c2230cfa178aa40c20303c11c6e01f871aa6b316ec2dc8b2298134d640c3818918114d862c487810f06177a9accc490326303292ac03f0b1a162c04f80ff0065347e0bc977299e333c46434cf599ea10342058d2299eb520469a4cf198f2166c6494cc39a96330c2cd8d1e99d7111c90143779a96344c2c78cae8587184435b8376839f073c16186a30e8d32de20c8c9d84465aea641c58d2fcd28665fb84451a15123663e824919050b0e1618a19044a073c33086070c2217fc2c4834f06861794660957d08261064ac99255289a4d646758c9f19e633d4678804d26c2483c3428c9d075232dc64181ff09194d863c183ad190656545875359a6b20b0a50cc2c314324d661a18b2c94330b0c50c861126b20d0c67e944d19d54d6616181cf0c2217fc1a182d32afa0992949cb2d19d733ac51d52558c2217fc9494ceb86f22b5a660c589044a58ba623cb731795302e5f78c7d049631da5f3c26903a52f966238c0b031a31825f1c21903f52efe20c96ba8e8b0ff43cc4681810e0214b5d42c3839e1a045df874505861adc35182ff16592efe35586b7177e0e8c19547458d020b0cad88a19039e1aac35a86110d6e162435181ab035a1d141958be30efe0bfca268be515ae0de467e82190bca4acc20c84b697cb17fc30882650d461adc17f8a3a8e8b1a0416186110d6e17fc35183a707120bfc1328a3b0d461adc17f874497c7181c2ff868497b3334c654824b17f52efe2c4858d05aa0b340fd46818586073c35b86a305fe1a041698a3b0d6e1aac0e78681059a0b5495e832b074a1844a2686a305861adc17f8b2d0e8b2b5c1bc8cfe8d031844a2686a305861adc17f95b10bfe09941d8837f14762cb458c8ad710ea0594581894717ad0b0e50c81cf0cc21aac30386b70bfe16343a2949d03aa075c183957303fa09141958ce90d0233641d38c930586051c3f387f1066d1d160e7858d177e073c30385ff0e8a1a0a161c20d01c20b0a113c1ed044d2f4e68c85671a292eb62c4858b09b60fda50cc5b7039e181c2ff8683143216dc5d681ce977f086c16981d2975b1aac30386b70bfe0b5416692bd06560e9433f4a198b1228641a1937894df28242dd8a16943316dc0e786a330490ddea528376851b1aac35b85890b1a0cb414694a0908755e463b471b82f205cc9ac450b8a7e2efa0e7c5890d46510442181cf0b6e2f4c98e877517ca2f620e7cbad0d561adc2c486a3039e177c2858a1904464c9420c871b074a0cacbd496f894332eb43a2d5b10d6e0c0c30885ff0b1a1a8c17f95112fda4a1c05b82688a1716242ef88430bfe1a8c59687750e89073e5d695b110861aac35b85890b1a1a8c5f18a19165a0c0417f8a6f039e3304162925505a207ec0a6808f06560e94189931d17ce60e42858cea9983210c308944d16d6286467e8bad2b621aac35b85ff0b12163466c82692b2e31cc1ae8d07071e07ec561832f198203f404b928694df1a8c5d686b705fe210ca2086ab0b1a29bcb7c81d30656086c1c78cd905662b0a5f1c5ff10d92eb642194410bfe1624351834f068655f42ef8bd3195a2cb4ad48a3b19fa1d1412483ab19b1210ea208843069e0d0c5e985890bbe55f419a861f0c2217fc58c8b2116561b0c32097212d660eac44a8cfd04ca5cb451d484390862dec5d68be319d231040a19361195a0824a13d4ef066d4d86a4e95fb19b12f8ea20884316f61624c1e4bad975a1adc355978706560e3c2c485df30762f8c9b0858b284e58d409a8027019e572e303860f08e12eb62c485df10862e2635a86a30e1e12ea5bdc6b70d460c02421c843285a2c62421c03f2b62510430f86ab0d6e17fc2c4811d02464a1c5bd85b70bbe2f8cc1d86f317122eb438797a10626130cbfa832b071e0e9cc1f8843102a228c9e78bd72e5e2dca421c5b70c3e19ac33480e50d8659642c982070806210c6718c8b197a051cae557f597c6048c35a86a304322eee95984b6975b60ec2c485df284e0c4a5c4c78110112dee01f95b1023a4a1ca168733171233a45bd98390ac206c4649814717762eb4b904bbb812210e405c8c0101b656f40574bad828e15842c6858b175a0f5c04683f9081e075468e8d2d195a0134071803904124c425d6c6070c1e1ad42c4858b0d4612dc28185130ae60fdc2364b7b807e56c408e92870d4649ccc1984b117ae34fc5d08b7396e615045bd4b73975a15145b94ba18c1e17fcbfa4b89807e56c408e92870d86510430785ff0b122f4cc1b85b90962141c5eb8ba117764dd4bfa8b8897af16342c58bd6b07f19143208ab8b07b2c642dc8b20aee35dc42c948bd81c24bba421c1c509e219a433580e5040e210c6408569117960ee35586b7065a52841c78c9cb0731e14b905837a8821a8c2db927317a55e8643f88150d6a1a8c36197a10b25336e073808e996b32bc66d824b1805) (ReplayFast.packedGroup 6 0x33d4341871b1a6a34fc6748cfd1a3a34b466c8c010296083402680e5049a11149014b7b844e2fda532c20d29e1089e074804f008618442c684b1082a0574684808f075e0eb45bd878f03ae299411380ce94cb025c04f818293fb31b463986f518cd1c6e2c4959129624d642e18b1a8603047c08c8c271972286438d83010aee34c423743018e3630941808d09184218442ff858d0d460ebc1d68b7b182e488c609878f03ae303c1248a390e2328b42a08a2e8603010c2c4858d0b164a3c937805300aa304460d859b075a2dec498411f82322864180871b143232e4613830117ee105c08f8c130b9a305425895fb180d0c066138a19082e047c2c583d70232181c30786110bfe013c074871102ba1164959809704320c0406747119432547408c4301874e0a8a08ccc27197228646068301023217363888cc0823f1624a5241199432309c65c8c0d02320c0420b811f17125aea08fcc81185e050c2c5841707ae013c021860f0bfe163410f8c7708b2025c01980f50226571c3da41198b160c0420b83d7009e010c30785ff0b1a12c46458c8908b210240738097006603f408c811f18924accab9813f03fa08641118c7718f231f401c81b501ca52d2180cc93060231dc1058039009e010c30386110bfe1624644840b0b9a12c464589fd18fa56b4341964301ca3184b158c4901fa4a1c04b8c0b04ce299418a85ff0b1633c4207972f07ad318607284b11916013c021882d191a158c08e848f250e111404b8bee93fb1734644804f008616342c589fd01be2fbc04b803301fa0eac14649fd86025be42e68c79009612c46458c931912102c63b820b007227f4978884107563204b058563191927f62588c8b02960eac64045cd992632242058c2f0b9a2fbc06f89fd18c2050c0a28c8125b6322a630c30118ee5be463c81b50096324c10580390f261ebc64394a718c1321eb7c8c7901d6027ca5a49fd991217345f780df185e324c205830118ee082c02780430c0e18442ff95ad0d06302c13388dd02fa56cc6898c488b9b30bc02780430b1a162c04b803301ea173409b8143027205146408c491916105496d871307ae31f4ad68d370ac2148426b8c8e8b9b013c2c5858d0086025c0198c8919260c0463b820b0b9a039463e8c772df231e40da80f5012e039c61785a50f5a044a2e6cc93060231dc1058c8908161734027858b0b1a010c04b803301ea1e6461745cd8d6a1a8c0268049190e31242078bad09750c06649804f0086181c30785ff0b1216342c58c890816565464082112c2230bc1808d09006e050c63e95ad0d06116407280e7012e00cc07a964319161734379879913fa4d644f545cd882a322463e80e52b5a324c20580430b1257fc283851b2512023c6438213009a33c42e656439902324c35586a309e21bd438e95feac2356546408c930d56163435184b11942322c38e86f52bfe502c0c055ff8c0e17fcad68683164556562c6821d2b12074c307921d1a11560602780430c1e17fc2c5841502be0f5c66d8458984f32e46138c94aaef08940ab4d3788723224649840b01ca123c41687b102293276c1a8d4a984f286469b8c9d082a12c468480430c0e183c2ff858908b255dc61385750a065ae2613c6070c1e1ad435b858d0b165334613804f012e00cc0ba810f175a135c23655778bfe12c4684860f08b203b420a80430d56181c2c486a30a0e1c649448471009e0d5a64ec4b11a12105402186070c1e1ad430885ff0b12327422c85150a0e03b49448471009e025c0679761246a5e3a69bca191a6e547620b94a09a6f06c469b54b18b125604ac84d378bfe181c33f93531a6e34bc6a58d410ac65582a50c60f0d6a17fc2c586a307ae528425d4c9d8c0e17fc2c485df193a1a12a50c17908b1495630e951c9a1b080412682752a5932e650c8d0d24aa321c2c5840f07ae015406186070c1e1ad435184732ada4fd425d94b1197231829fac60f0bfe116266fd64319bd495650c80c30e36030c303860f08e234c6303860f0d6a1a8c239956d09751c6e0bc871a9a2704e4bc54d11875e300a687c3ff2c2134361ec80c32b95342e69884c518ad1d061bc87409a131ad42c586a32ffa0f5a38dc60f0bfe162c22c83d700f260c408e871a9973030c303860f0b124a2423984e31811321636186252ee131a60a7945a989f0144082972098331c3c2ef4bf78d6a1a8c25d4a19af4230645fb8a19186f183c303847297ef15cc6894a199432313c0279595186e495463481871972321250ccd0b009e565461b97a11a1a30642b0803f01fa4a1c048809717ee286406f80af0f522084aff8d0908222eb2677d3f5178532e60d88c1998325e82641c6ab0d6a014402a84ec9833528468784d7189e55dc60c8053197201dc03c94a11a1e3434ab68d092b2a30dc30786b50bfe162435181730a76488c4df85070b365aec6884c199a1a565461b803f0bfe1a8cbc38127023a4a1c5d08c19190a05e45fb947719de488c6418a192af329345218a449833528468784d71832313aab0d57b161552866879595186e1aac35b83132ac20ccca5097872af2157aa50d7a12ac2565461b831302b2528403c834f0a4126fe4df89d70a82281aab0d595186e343c02997872f420564ab057a18d6a1a8c25b5787ab2a30dc01f8bd6aaef30646425561aada014c189803f0c0e)) (q (ReplayFast.packedGroup 6 0x7f466d45cd94320f3c08c87cd028200dc146811f17921ecc6168d2519a6315c0248d3b1a8255b45e983fd25e2083c1068d3f0b9a3392616cbc90f6a1fd43d983cf02321f340a0828d023e159c6688c531a5234bc024956d17a630549248ce0982b04643e68141006e28642e68d2d187630d25e4c3cf0f9a04645e485670d92314a5e4c7cd0d92315a418ca19023e1f3408c87af2bd20f3c2588d09087220c43648bc917da313c629856718ad2fb61e7811918d6159c6374bc9823e2fb45f595e517f920c698387af18290f3e1468a19023e12c4684860f0bfe116461583cf179220c46968cd918660834674483197920a344188c2f0422083c6634831881610046168d150f9201544184c2f98561f34af18118979317fc1e78c2b1432047c2588d090c1e11646178c3b179230ce61c804d07fa30ca61dc28d023e286430386110b1216340fe95872b025a940fd4c3382321f340a08c131a2631cc6278c5c979330bc5e483fd009a047c0af85ff051a0f3c6158a1909623424307845902321f340a08439082a010c05e924b1836304c6898c3318ca313c6254bc9985e2f2408f815f0c0e17fc14683cf0d0630ac50c84b11a12183c22c81190f9a050421c84150086162461c80bd249655846598c330a064a246674c39823e3474ab68d44986700dc2058667091e20b43d895e0985f2f2408f815f0c0e17fc14683cf0d0628642588d090c1e116420a80430b123344696820f017a492c65d804b185e100468a92890a065582617c1191432047c2588c2b0bfe342430784590f9a05046098d1318d6313c6294bc9823e1c4c69785891432047c28392890bfe1c4c28a815f0c0e0a341e78683096234243078459082a010c64e8bc9017a492c66143cf823e28641e7871519810f3e6158a19023e10542c483cf0bbe178c28381fd251230cc08c87cd028206a4af187c707fa1ebc6174c338f9a3384b178c2c879f0a3450c811f082a181c2ff85890cc21a1438785e500ee0f3a617ccdf0f9930b661581190f9a05040d44c2b851a046460cc0e301c233421e7c1190f9a05041468a19023e12c46848439079e1f24416848519a2301e07081a8879f17fc50c811f09623424307845902321f340a080430c0e1ec441883cf08e120c63d885ff1432047c2588d090c1e116408c87cd0282010c303956d079e11ca3e6ca19023e12c43e6956d187d1f3650c811f0962342421c8119051a30cc0708c3918760ff461e85671832123c41087cd10621fac2ff860f08b206a4034813b058230ac1378c4f185a0624ad18c0698330a3450c811f096230cc2c486610cce310c60c8c40851b286408f85ff09623424307828d08b1307ea349622851b03bc50c811f082a010c303860f051a4b6c97d91f086033074364428d82320a340a08a19023e12c42c6940b0602045c3d987b50fea307c6178c550ace32a46728d3b041255b468c804d18c30ff49784c5582320a340a0858d2816045c3da87f519c256fc6524c3588024bc2617cc2f023130c614980ce983f0a3408c8141022e1ed43fa8c1f185f0194071833719c1307e14694e3023130763d79608851b286408f84b10b1a502c18080ef082a04640218c3d1876159c071828d00a2054c5d691f1011e30e461a81fd009a0ff4c06428d9432047c2588c2b051a046450c811f09624b6c0c68c0698371634ac3940b19312f9e30885ff0b1a2f9c64d4c1781d6565a60ad5ef015d304e07c87989713089495948ad898a13f2244c0512e59089e2048487250613f208fc1191432010c35a85890b161a8c113841707ae12ec9f78123087255cc6098177017a305408f96bb0bc6490c028804f008a014c379866117122dec4568d23194e345c65e83fd00721222456c8ad18d6061c6294c13844e162c50c841727ea0f5a608c1a929ce0af2607c04d17ef0ffc9884b89829204ec62a49fd898a24b2113c119143255d467a8c1517ee089c5bd8c2f13fa307c6078c1b182527f608c8a19044e181c30789fd029204ec62a8051182d27f66178119034630742c18a19182a2fdc1138b7b13fa33d45c48c110416083c1d58c9a9823286460a8bf71822011c08c95752621304601c8301182205dc6314c2f8232089c4fe8c25031a064462e83111a0d307608c822716f6286460a8bf719ea55d460e8c2f184a34d46568cd9008e052401c8207262130be30385ff183a1a0c50c8227023255d43079567182f305c08f4c13829200e46094c1d93fa0464aba86070bfe0eac60e4c279a16346260ed353161619fcabd8d4a93fb286460a8bf7044e27f260ac08d00ee047a5fbc6b50b1a4fbc0ea49fd82322dec5fb8cf52aea28644fe8c25182a303c10880392622306e02680451836103c08f49fd823227f45fbc149028e338a4fecbf702322dec67a8a190c0e183c2ff858b171227f40bb845907ae305e20784709827082c9884c11807200d45f84b89831204624fec04718e6319c4fe8c63042200e49384b7b81c63072180c037007230c2113c227009e2864c18811e844f328408c81a3009e162c2c68a190086047401980970301047e02186b50bfe162c35183d709765cbc08e9286823328646138119023e0c0411383ad16f6103ca504b7b96f605e411386b50c2217fc2c683af04d22e249f781d697130ebc11386a316f605e435b82ff0d561a8c38e86070bfe) (q (ReplayFast.packedGroup 6 0xe2c14a42e392a214fc20f89d114021b045e486d3007e010c03f808105c60a5431385b70bca225c37b86f909e20cd44b197b50979258e5e486d30d72597244bcbc914021b4c01f8043111e223444b92b5277621742958491188612f427893c28c4f2f244e88a010c4e25444b19355109e22d494894c717921d3462549639792280436989d10e9a124424994c712c6313c9488c4b98960d82627c8b11066314a4b1ca0113a22f243a685bb1896313a14ac29517922744500862712a2107c3698753116222bc41992b526aa4e0c248896318a616dc2dd94c71895314e360803f00861bdc27884bd18871b3c365893e92c71d3403f80810bd2258c4d391fd18850b8e5e489d11402189c4a882e318a6282a171c951271a1a9c1718747127d316697282e925c207e437784c0989701fc04085e52e82281214acbc913a228043138951052a4ccc62988e2852b0a5446d46278c4e190c2e18c58852b0a5450549519792274450086c10da61d3403f808126ea14e4a89929112a2316c99985e91895316e46a92e1119125464e88bc927d2058c50086c10a7214fc9ba841f12a24b9462d8c6386f2209262dcbc925224b8456749519792280436989d10d82483496f92e512a128064e88c3d17922c2c4c78c531426151436193cf113a47d461989c526ea4a444d692e11401279634a921893a327bc4f289d098ab1b4c01f80430d7e4fcc451889d1066482437b92f509e212f42488499092e4d544cb49e988fa54ea4f2cc55187a2f2403f8081130227a44f285e518b65c5c4fa4c5b8d7e4fcc451883325ea4b844cf49e9930227a4321862118b311f4334887b90f647d4b924c558b6e27964e889ef187a26044f289f518a71b2c61649e5a7e622748fa8bc92522531c4f24c4f8b6e170c2dd8c4b934e310ea258360937327042e189b8987f12e427897ca987b00f40218454985b01f401f8043010230f424b8c2c987b00fc02184be97932f2461dc5a9128d30e624c803f00861b2c25f4c3380fa00fc02180812eca12e2617c24d20c130b629084b88f171e2c9c14c2b807e010c9904c158c3e1cfa5e4cbc9007e010c25c807d010248d49188c14983311f42644c15aeee1482606c5a9127d17e696f85f92fb52fb60c98f1a97cf00fc02186cf06062f4e35c84be979300fc0218a0f8d421ab425f49eb9f12386c78849a99fba40fc2c790269317093c46049838d7e54fa4b2c1b10309240e37886cf05c25aaa46ec2c52d2d235e01f80430a0612e23e9c6bf23f25fc44bd933b138116a636782e12dd90a5611886392b3d017e029804f0c2e182c15540578096011c7b68f291c020a5402b87d31ac2235c02f863324ba178c7908f81118e3cd412588dd0b523dc2463c0eb2df5017e7b689031ee2012c79488d7052a017c92e8f210fa6358422188c71306092c2c78f350cf23e0202fcf7111ae1f4c6b0804b1e523db492e85e31e423e042d489eb1316163c02f94d51ec9235e3e98d61052a012c7948f6d0c7618d42f18f8111ae017c7b885a91315235e14a863b1eda53547b28f711eda012c79482950c6a178c7c0863b0fa635842d484431315178e10c84130b4e178a3e9c0471c02015cad1405f881e3dc42218f6480af012c79480471c020a3c79a826f000e01747a6896500ae54b46b0405780963ca40238e01051e3cd44b2826f052a015c02c805b00be235ca4782610fa63c8246bc04b1e5207e41cd8295009a18ec47485a111ad25960258f29048a092492e8f2092073d9444dc40f29a90a560238e011792032c0238e011eda316c62c8295008e38045e480eb00963ca45e98f71010a3db430681bd03f6169c7c086830b52240c1c4839112ca283c1fa889b0db626a25e9cbc9010a012c7948f6d17ce06f45e985ab03f52f9e0238e011eda316c62c829497a7011c7008bc901d63cd47ad8f7101ce3584042804b1e523db462c860d0c2e06f42f081fb0b4e3e0434185a91206283c1c18ead12ca494446e955504963c825e4c0471c023db462d8c59179211a405045a98b52199c79a4bc9808e38040258f291eda316c62c8299052916a633080471c02012c7948f6d18b631640758215051e0b645e4829524ae012c79480471c0203ac1478c5918b63db45e485a901412f26330804b1e52011c700828f042a03ac16c825f1ac2011c7008245000e016402e94ad1eda002c62d8c59048a2f4c14a825517912f4e122825d179307247904bad84ea0af25bdc66708164e3a50cc62d276d22f610a83a3065120c625584b30d75043e176810e8f9f083445e43cf879e0a3435a817919120364606811d0f991ad635a81190796564a3e6c03d0b1a162ca0a43cf879e037c69780df051a322406e83af19a1173608c83cb2f410f3e5fc80e517e60a346888bee851b563c60c80e301a22dec04b96f919760a342c6940b194a04641e5860f0bfe51e4122845301810a36071858d1832502c6528b7b2df232ec0da809700ca03442d287ce823330ac08c411f83fa083c1058be68233286408f84b102324fd46844119879e158408c87cd02820a3450c811f082a17340a98bad189e2f4c5f6804d106257a43f787b31792159c6688d291a5e135c60a852119c21bcc10683409793286408f87cd023217346278bed2bd21ecc1e78415175a2f4c026815300a2050401b80431a4a0ff40c492f11842) (ReplayFast.packedGroup 6 0x934b1a4357803a0d5a488c143066d243610382730e052406201803b01c6051c3c948ed877a581a471d41d0abd2386372871c91b7021c04285e691af0ca4a17832c91ab1b1c25d48d18806102c8d248cd8dae13d4a9a48cb88fa4e0c9048859116d209e00e86b3104e4a5a460c13b028e37ca44bc40507991dd60828c692a9e027ca31921f02e11b9eade959a8dbf08f406680a88b531ff42a8884f115214b42f6873e88af18e413182690372075214ac01d011e47c41118718846b0074b3d83b6810300ec2218403274d00762d4801c80ff17f4306826a80fb389413a8fe680f7185c22b403f8cb60e4400f403d83220664785401f8dbe550200ec01d007a0e444a3401d807a251c3ba8773124600fc49f876d11ae24dc11a89330c3e01f400f80812c362464290813509ea007437396eb123a2544a9f401d803a0a5403d80cf007a251c3ba876d126e08d4499807f010224bc2f385bf232a39c40cc8f788eeb1dd401e93f7128d1dd601e86eb128d12f63758397263508d601e96f5128d00febf9803e80830ba4199403f987600f601f9783097a225c2d4803d119a24ca01ec897007e16a411a807b052a01fc16c803d008224dc4608775119341944648d9e846b00fc46588d10c7208d2468c5a900fe225c04086f30bd2234403d829505b22354495803d0082170c8318d9d1316437a46ac89712a9234644b85a912660ab4b4b85a9097a233615988c0919716a425e88cd11960ab415996971181233644b8932919716a425e892b2a120e0c48648c9849e4382462c44521dd225eb8b803f807e303225ec5a912c9010e1c188e2807f12f444b86610e661d3403e807b00fe0204464803f0f0a17a44b18043118a2c2a021c54508fa475201fc8c9007e010c25c84f1097a225c36395b7097e12644659723133630644cb48cb916a14e442e94ff1369232601f8043187a232436384bf0d725bb448848c9897a30f461686cf122123162e19298912f23144998295118a240432588970d9e232c4bb88c8919723144658b230d7e1b4c14a89010c96225c4ec93c526f5232e3678295118a24043258897007e010cadb88c9934e1a7c61589c0918b16a414a88ed12ae16a446a8897118a234446488af0a4a600c17188ca9193192c46d92f91191232e46592011199236e01f80432b6e236c47048c592ae16a446a88c5125608ac32588970c561c942c2898110a62294c01897a9303107c48e920118561b1c619497bae122472462c8970c5625944c0897b11892606974933e92f74b1c4864965852a23b24abc03d0082220244bc5a9112e25562d48932846b08d4acf48e3845e601246ec37924f1236e3699444912f00f4021889691af1afc49b48d58d8624aa44bd6db12211f8690c87d38fc25caa3bbd22f23ea0e14a41449191662114bb443038c8619aa14ac30309224cc414a4491852a4cbc4958491052a010c01f95b7265e18943bb933d28c6237497488c48eef2f24452889d108a47d494887770fa6190cb9197bd11920dfc11892248fa70a54981970511b51dde5e488d513464cccb9189fa89230a54021803f2b6e4cbc5e4877709224a444974491852a4cbc4578525125618b414a932f0d86518c24847778c5a0a549978bc92606531c2db8777116622bc29289331256190c361966126791dde49997231231189e0248d12897b00fc01e896486072d8414a42e38d864dea14ac30318860c0c367829511ae0b8c900891c89231cec1bc890c85c70c0c5e4849105c6150c4aa86cf12310c0e3bb8c0d11c630ac44b849105c61afc31383030fa624741bc93ff12ad0c0e4718c2b17921244369803f0086228c41986f70df213c419a84bd0d720c0c48e462797921afc369803f0086600c31388a291c70a544bb8c2b05c612442db88e312f65f3c4dc497b8b6e2f242a18955133e170cbe789a691c716dc14a877709225f3c4714977807e010c24b85030979254649585c31265238e4fa85c31415225e14a8897266625445e484910eee225c99988e3059a0a543c182e300fe02042a1895511921a1c9e585e492a34804465489792a2225c46e88d092a3237446d4897807e010c5e48c3f09211ddeba88294892327bc14a88d7135a0b8c5e4803f007a010c44b8a130d961ddc61c84bf164627142488643083e4be445792b52ec614ba44bc2e3052a235c4d686c324024dd44e2469f883e150c9d442e3807a010c1718455131d0b8e1718c3d13010b8e14a803d00861154360858517921b4c17184f10a061a7c44686fb066a2f9c488469f92ee2f2439291f5106a48044bd849325da1d4c948869f02520dfc4c382db28bd0a5601f804300fe020414a85e5097201f404092e10a410a5661e829513a228045e486d3298e261c2dd889725210a5614a89510b6e274450085bb00fa00fc0218081097230cc290944b13792756024938692c700f40218ddf236a110c8ec495192a20a545e48a010da6274444b92910ea60dfc4b18499187227545028c550d9e24ba4eac07d007e007c021808125c2148425e86a7026a517a4b1c37f179226f462c838512ad254614a8c331369225e360803f008622c4313c8330dee13c425c429580fa02044e88a01052a0b8c29084f10d822f2436986270dee22348fa889725c2275244bd2911791189e2db85bb28962752171c03f008612e214ac2e306fe)))) (q (q (ReplayFast.packedGroup 6 0x1922251c2ed094523ee36796d491ef1b3c91548f18d9e544217fc6cf05fd015e024805691df1b3cab848eb871e0b240f682a091cb18cca9948d98c3a5982469c6d329f9233e30293a29177036cb0148a18d82546a448c6d32c9921ae369964e800b04fc00248538c1e58fa362c03b2be11926118886a8b2b007420c822326090206221800d0f4602bc003801301010cc6ae0955684f3038c630405fa0a646840c88e7a80430ccc19581092cbd000e027805508de265c01080030abe10c4238961d0c7e194432b805f13b624144d58361070e1924457852504f221b4506427984f24cf44f642798db6263c2a28735131a4f6ca8088df1432259a02fc02100060154027846f0abe10c423886570c7e58744cb807500e601dc03c805f04f223ec4eb8891116622bc43388450a4a21b44ef861f0e764a642dc8595060659840e282ad29ee233a13cc04f00aa265c010846f0006157c21884710c7e017c13c92911166219c4578525066221b431bd42d12850cc69bd8331285a2452198c61f0db2114c1e5950b17ba4f6c0b788d31432258213cc02100be000c02a804f08de157c21884710cae18fc4d286db2e4622bc2928279140e4dec4c48bdd27b605bc46c8a19159d09e60108055009e11bc001855f086211c432b89a52e4622cc422961d11fe18fc13c920b131109e623e86210cda0accbc188d880bf000c02a804f08de157c21884710cae265c35e805f04f2488c50342798d86279a02fc00300aa013c237855f086211c4303899700be09e44ef86bf13ba24cc49342798d7a488a02fc055009e11bc01080030abe10c4b0e899700be1a2c90c88b510ba1a4413c833111e2245424c96212dde058cc0f894c866311f42a2896484f309e4484833111dd09e635e92230d221a2cb10816302de607c4b7405f8d160154027846f0042486445988450d7a000c2af843108e218fcb0e863727b6017c48488e50c460acc33585b913ed017e361962102c605bc348868b11fa607c4b040238d86164a001c0230006487c010804f00aa265c02f897d092e255c4e382790a8a1b1213cc2790d8b21b44e442798da6014c027862b0d7e4f04a0b8965070e0e1423e88f712b64c9c4e1412d8d8a488a02fc023000600840278055132e09e4096805f109e22d4948943d10a6197c32b88fe90a7015402784710c2e51322dacf7f1cf20634827405f8042000c0118279009e01544cb85b523de14ac20f805e8b6b1cc40278055132e01cc02881630b6a4d1497293a306ea0e9c7bf81931cf116d60278051030e06246ff4279809e01544cb849700a204b413c841f07b601c41eec6f109d90f6e0b2943f25bd09e64a681652dca50fca03891c825b14fc2a0805f90da264a011c003243e00840278055136e25fc01189db0ca211c409689d700be23ec1c386492e2e14e44ef405f8c2e0b3499c4023a43e26dc0278055132e190c011865f2c3a017c30b837f267204b44eb86d9253a22844ef83a5087d04b637696bc8047487c4db805311f6008c95f89d680470e1c3108643083e1c942c386491166228442989df04565e0c4674003884e008c02a804f08e2195c303863f132e114c1e5961d24ee487c010849712ae130c001812d120e23f40efd7252682545a096c49712ae01e403b85e5287a22cc433812d13ce545c501412da87a22bc91392b5116621143fd8867092e255c02786d903be26ec4f98bcd0259077e30e85b9255e19ac13a8e76825b125c4ab85bf2a2e479c4b089690f09000e03c80770bca0154029804f00a224141b089ed16460e1c2dd91c11cee474c8618f7d29120ff406c81dd027a000a011c055009e109c2388657132e114c1e5961d24ee008401189db11f6275c1c386491166219c03a807300ee01e424b89572532545c585402380aa013c21384710cae587493b921f0042031c4df86d9092e255c03a807300ee01e40968541138623dc9518023138d04b648489f7141a2854011c38729f900864f18023132a04b490f89cf0042150449b40218046265401086511422197c485860b009e01cc0288077243a23ac16c82b31c6e3ccc8878199031a439c1d38ff6825b008402780550046265432f890b08de157c0638a1b27b62f74a8088eb13f2058c4ba838110e9031e0278055132e21b2011c0210cae28243288a110cbe242c45d89e3009e01544cb847d0046487c4d980c70a8a21b450d40c780aa014c022804f00a23dbc85c91b71cd604ac09681df03ba0f6c1ee80c72479008e0108651142218844f1847d0cae282432f890b0c7e013c02a8053139e1c9c29f841f217246dc735859b04f243243344021839e278c0278055132e11bc238841d084e10c44ca855f139e14fc4368a1b0042008c50b93f3113a482424b92df17be25d2011c05500a21b8c283849709d9008600e805500a6008c010802500a21a8435285b509da255c2788a090d7a278c50b86d5305a27e44478a6f0ded265e2fe860308e1263e9e789ec931706440cc8f14930f03dc4c0c139299d25ee1009393175925de35086a509d9259602780511ede39ac0c6856e92c735cc81d84432051255e02a80510a0e1b8c27649558292051c37d49519aba11147b149478322063c700493f8ac640f249bd20b143524ce170981a925f0c7435d492b88d65cfa491c1512b8252ca48ec3850d2a1a74a2487529233) (ReplayFast.packedGroup 6 0xebc79487850d060cb4195814f04313ca66a483af19ae0834072872d0e6225cc4b886f30efe2d9424086671a8e1c3c699814b24e13c866a483ad1a0a1acc3548cfb06ba31c43ba832c9e23184c304846d07b2484c68283850e622b3c35986a91a9216841d681db06553be622095d49d5b1cb4397855e9cef100c1de87009c6f38dc73b820f0402428273bce37212e08148664e3784060844106909c9ab7428c10090ce9203011c6ad8f531eba3d5404982112c4e4c1c4804e1b8c3214ccb474e1982a61362706c2112d89273e17489ce8ddb432c89a8667228513b637684ec9c034a94a91423b87164f2411d89f5a7ca27d26fbce191f0e064c7874df39df23e240c68e0c9bdb37cc0cb818b032a37b26f9c9eb0312061c6fb492f89a224ba5f6cdd917da061c7004dd99f222fb47114dc5a81202b26e1c1430f3136b66d68daf1bb611046e14daf888611148d84dada356373c22391d49b3708241069064919323244add36912b536261e980329b0703547234d7f809e523c04b899f1afb0f24019422181de08821b1c379045a18b4bfc836287b714fc20f83da904f1adc41348dd845a23726bdc62d300d21f6393847d083e19b443e92b52eda47ea6b0c1b903a1357635386b9096d35660a2814902963a5269bc6090c2611c269ac027019d34c604f80a5054d348e01b958c9a2f52f4a934d1380aa104cabb4d11836e168c029841724ba5cec4cf95f49a1f53e4aa24d0b898a03dca494bed83122fb2684c0892e51341e23d925299eb409c2238d6e99c741f46db824b21c5337e075808e99b7157c00fc65b003d333e8048cc7a27615a489c4cc3884e195c2384cc180a2014c1944b778b722dda10cc0530432023a65ec6430c96288265cd22d2f7906ee0dd81d6991f25946474cb3845a0daa617d077185e09241278d9a985f30bc6c14cad849e329e2c78a30993b021c04682d899333e947e586671fad323e838824b1b59322e1258dae990f00ec01c80351af531b6780818d1c2131ae8c0919f0b1e41fa2e7c58f080e173a633c38714e131961c08a7e98c31744427935498b710c4b104c5987a64bca62ac7812865314e1c281652759313e21a8437006528c6a168a309897140cbb942e585ca074a621c20d262130fe0b19620987b140cbba4c3b8c4211f43384c3981560ab49084c33a89a18144364c31883e14fc2954c2d813e0aaa615d42d160530663208b20981b50b45744be7a85a2c3a5efc62108fa5dea5ebca2d06f22b223e9c7d32e452f362dd8bb2979350b45754bada85a2bda5bdc0b703052db6ba784ba9577141c2818b0a956f09cca9649e381ee5692456c13f07fe22b240ec5650292207224fc49f0aae278a54ac41f0c862a5497c4a97aca622ca54ad7d31165224eb0d81348eaf17443a9874b109e51622f8c20f16f5174645a8753116a1d2c36d88b528ce5ef43ab85d116461584960874d06c2224c2f8853f25c22e8c9b78b6c8be317c44498561116a4b04bde874d0eae17441b0864b0db60e541ed8bac9127158445a92c12f7a1d343ab85d106c2192c2f986db0d2e16243fe8abb152a224c4b48bac8eaf22d4453854128a9174654b87572e2e22d42e84a97952e2f24b8b88b525822adc56793ff163d17463a9874b0db617425e4c8b50ffa510a54bc8b5286d1d5eb8b88b528ce2a5c9608be10eae1d2c3258a6e952f22d4a3388a70a822a5a1b2c69d06c92a5e3a986db25821d4c3a5868b0bd6192c39c8bc88eaf22d4a3045d18c9617443ab8a96979329bc5f04bad95024b8459f4a6f974e4b8455f4a1b8dd64d2a50cc409142f052cae44a13a69e568ca5f4a11883e600c2a1927a9417084cb5a4a09abce0302502c1f10baa4c8a219c6ef0cae5af495f81f713c626d4219921293c71bbc32b96bd13c5280e32d85e094034a2423849f7856659f248bc9f7122d27f6a9b89bb289927ee0d681ab0bb527e66e28d890b363762128c62304a1112601a803b089127de01a80391afa36042628d5893eb0bc44d149f381de0b624f7d7452c3920263c0834f0dca2022486c7150775112623e844884a300d401c8250891300e4025955f1219007600e84888587007416149ed803a2f5a2edc01d0bb5136600e84d893c70074a3849dd803a5e224edc01d2ec1276600e96a893a30074b2b453d803a14f24e7c01d26bd129e00e84a6938b0074b3d49c1803a587a173c01d05cd26fe00e91ec937b007493749bb803a4f324dcc01d28c926d600e935c936700749c249ad803a4d5a4d3c01d262d147600e851c906f007441b48ab803a22aa439c01d10e5268e00e92c2933f0074958499b803a4b2a4cac01d250d263e00e924a92eb0074927496f803a490a019c01d0065023e00e808e92cf04fc4fe48c592ce231487e844321e1231622388c492cf36646ca84411b25259612682491afd258622386c492b736d4125907a92af1cb4b78465daf8a5fc232ac65d0caa07ea3fcd4310ff1250e9a3819903223c7a49bc6292ea509e602682788dcf036c3734933809a343a493c0392529233e30a88ce919714fc465423b8e6208ea3a0c62d0e811ffe32587fe923b07fca5148578d7e215a435c6c110d51b7e21986de921703ac61848c7851e231a1cac39518b11c0e0ff8702892b1254c0e49078ee64df247fc6eb2fc123f625097268ad7156c2b546498726)) (q (ReplayFast.packedGroup 6 0x1d7c3b997f30eda1cb4330863d0aba0aa450486b7066537ae04e87590ebe02d46f5817717a60cb2468c3fd11a126066738e031cca26047304f419e820824108908e9d3340c474c902713023c528d8d5a313d537ae04e875f1bd60ec27b9cfc9032a3dca6f5c09d1bd6568c3af9117851e0ca26f5c09d0ebe27ae6f589ea813b02d404e8177141e0e449f14bd38d4e2f4a7b8c49d09325bfa04ec09d0742280a04ecf7102fe056404e934d009e1184ad189b3084e60a287dc6052fad0276077809d059e0b1426c95a308dd43de09d81471e7943ce37588d69f0f08248454f7187220ec204ed48f2d1a02749ef4ef3993a34242904e9f941e4f8a6d0c1951f0d2dde87990f71d6a57547d1498b9f8e061c7b8495780922dda254cdfb13163d52227c0e308164c421b7c03b01c6445a144c0491b4102d63b6841512ae15cc05a815f1bc102d605a80bf01720f2c08c872d12ae1d74b3f84af09521d6435d81c109620dbc121875f08a2113c1d882870511381e07080e32201122e070848a9bdb1dcc2904d8381c6360a4abc0b507a602e425784a912ae0e44a6e9289017a56824abc3cb0232255a1b7c36f02fd27ae4f58ded1c0e0664779448381ca120a740ce9f1d31255e3748957304627626f1cf65091502d63b980b49b83061c0c78fbe9823038460840b5882a1db41c890fb082a02d41c883cb02321cb40af8dc1076115660a08e8089df37ec3338e02816b0f2c08c84af095212c43b6872d1bc601cc05a82a90dd205fc3df84ef0ab2514c0b844ef8dd20f2c08c89570ebe13bc1e089d89bc712c44d6447388e640c478a8e991bc640fa7edc207041a3f6a239c66708e53d960728f649b83095c12f95f50cb61862006c00d2362004a6dec20f040e0834899906a9b4737043338dbc81034984040813d1ad7368c80140818092020481d801380761e5c3d184472bf2004c9d345c59ad63fc478590250b8a3fca8d8c7a329d5308e7498ff11e16308c7fd512da26644b2239c47307fa40d28d2d4db006544fe0dd81d70b1a1aea899c3071c6d44b6104821120c5445e2019310a12f265435d5067840e41aa74fce930cce3a7a793c4730cce425a6d1cfeb0cce401a675cf3d222e44dc89490671b4644cc024813b049e101c10580db19d537be01c858f080e55a2144c72d0c320a241944da1809a012c7934b778096011c6f745a58b4a1fb25bac455225a368489584450ace2ddc5ba50698806159c22094ec9e8341a4105913e9e47159c2208adc9d77014c10a808e9d473c8c75d820b1d453c8e10482111d4d39067a0818d1c8138a610482111e4606347144f3188ce43e277acf311f3e066477a51819c763e940c98f369e63065c0c98f30a2873ff40c38f36807b00f46f88e39031e1d7c719513592863974811818d1ebd441631390fd008e37ea87ec03729c13eee1088bfe9dfb3bf40c78fba8907120c07190ef1ff543eeb0d8520a1e33e8c86f835d21d543be5e08b0aa1cf00a40168170a1c7196cb474e1781c6385a79dc4030e012f3e0a1814102723c32480c18d0322240479d42f985f205c22e2c13d010117062e585c50b822f3a66fc04f19bd432617c80c09be706d4a404deb9bda37cc0c8818f1bd542e685c91d9080246e285cc40b07fa47226cad0b901b6038c6ca50b99ad6037c7f94d4da17235348645077a0ee38726a6c0df01b23532864cd6f01a6387285cc0db01c603546a750a19f26389c0c98f1ea12f3fcc7fd8f0b0816189a83bc98b203138e60c68e38a0e339b40c68f749d03051c09d8e809c6b013c073808e9c2f03547364cd799ae3a82245ce17091638d25e0c5bf17813ac644d89969d5f3ac475785671d25418683090fb220941862b4856521f90d461a89418807b00f40c68f308ce31064290466f8ce217ac33750298ace440a7f3ce3b1ffa063479b43c3878611c27ebc54123c93a1e99e86c32909379674c8e87031a37927e5c0cb01e53e2609e8e8e9ef308347b64f339f963ccc8204d2b828234aa7b6c14329de0d027b2c0d71c393d8eaf6846e9ea70154207808e9e67061c7ba4f298e5a04d43ad94f89e433dcc0c7918c9e2309340594ecf9d9e159c2b491dc9d9f474c2b291cc9d9713149224e8d9d96063c7434e8981c2039481f46138c263a32533c5c30b72299a742c0e11d1a3a9c76a8edb0276081c3624df9808e37e2653c24b194d378e2008626878f0f1c25f49678092259a6f0c55d0a41351e7c2818d1cf934f60c68e8a9a57051409c8f16944334ac5108de09a6704ec0a48e889a5706340c88e8499cf06340c88f5c99af3a3c0c68de8986b013461a4ccb8282045c9348c069847101c3134bff881a5672510c18f1bc5184e0c78ece8c13050ca1344739d3e189c78e42778c664bca038c0711a56159c69e4071992201c46958d330ac634f2038cd4908e634ac2b083af0c2653343878d4702ba1854304860119ae1a0c33383a71a0a01c4510827717fe07b41514bff8e5a1cc455e8385150109de0428d050d661aa413782771846033c01396c680e31854304873100e24ce41c08904944333ec6828cd70c2a182430095d9011e2ffc13480e9049a308c15382771441184e39686090c021cac28c841919961e12239c473074e3522239cf110c26182423980e908da0fa4695872d0d661aa4300872b0ac23c846a483ad19ce) (q (ReplayFast.packedGroup 6 0x17fc3078452984717fc307845a85cb0b9492d4c13933e36244ba42ab863e0aaa172c2e505f90b9e173925a97e72b1423e8aca839b07340194483807600d45f940b5890602d45eacf35030e3e825e8cc231b7a416410590cc979f0234a6b4b7d8446337a5bbcf19203a06547c74b75aada572a135c5ff0c2209aa5b8c4992caa4e04bae425f860e0cba12bc25704be1862497c5ff0c2209a245dc60327e1201e2fe97148fcf170c2df8b7c8ab315645e747bf882a0f5a38dc1b903ad01a630e86c12a2a54d201ec03d075a01a401e83a72c35195619689d907a62f4a17cd60105f101a63b680688af3268c2384069807a15e403494cd00f202342088415276a0e9c32a871b023a1bac19690f305d61efc9ee471b807a15e4a66841500d21c6a3dfc463019a25d238dc3a705791c261bc8a328cab00f42bc83a7075e01a4a6693b50822023432d84710c2e0a9c87942bd97a6283c196429995ee4ddc57642618cce45d212ccae715b6150456e4115872e51aa04dc26104b101a63b6803d02ba15e432a84d71176573408395c10e5a00bc38488890eb21d7c195802d0eba5794666942d299a201c04683f9082a0ebcbf981fb13520a6438d86a3125601a404d8b11037d01a613780f5285a06fc3df8439125e2c4408a87e7057a01a47518b772bf6419a15ecb7101ca0af41248ea72bf641aa588c6612efe170c588492f8032199c49747bf81ea198431e87bf048a24bc08a87e7100a0dec87880e519ce0af208ac7b1101e04547748ed511da3b6a5b8ceb51f465c04866492f9d8e44743ad90788e37579433095f719361c6c49749a9854e185c2384655807a15e43b683a72c365334aa2808d0dd6178401681070caa0caa4bac03313360f22497cc4118e65c04674409ba1163b8489b91011f92081cb80403d813600f426b95e512030c4c0bf48c18a8215145b848bb8e1e19c2403c1530a4202340ea802d0269026e1c8961b007a026c08e96708f7f43bc23e8adf0b862b9204dc09b1d3d1d6e10486088c27269c1d8409b807a026cb0d803d0eda10540a98dec8b8b187c31197668b833074af444af97aa5a0c5e8436d86da0acc51885c3146d0db653b85c314f5026e1e58119095e054c396875b125e3ca2040c141182500f6a16803d01021bac1c8809a81030e441d8836d072225d408e942d007a086c0ea802927ca5fdc0b8403d807a1db404083ab302a15cc3ae87590ebe170422a818503025fcc2ae86610e5a098c31e84ab0966057c29085c51942514cbfb968e8b8b023433082630c7a1cb42e283330d6e0ba466445c586161aec3088e648b8312c40c242ef93521712040d8150eb200f43b6836d096612ac2588159023a060417780810aba15cc309866119b222243af942d0a4201e41fc85c12fee1efa2e0c455190e201c2e088bb1f0e33aa45dcf411c523c8c5ba48079182354c87b806f0f2e201c48087a31cd6397c45d8d4e9183353448088c09a9b35346bf93111202159c6ff4d4d80924c44480818f0ace395a429c18f031a394a040c03d302a1d641b684b3095612c40c0876d0ae60564309811d0eba1d7c3308cd901025fdc2ae852100f21efc23889972b965a64429823b1de51efe04f979d08c64f946be42ef8e5a4f84177436d807a0612177c3cf1a9a1aec3df804f013e119cbce82ef08c635f2006d02d209a35d478e900706da04f40064d7f809a37e25e7cbcf1cfe04f474a4d53809a01247b44ce7841a419a66cc4190bd2556c044861299931cb4bfb90e2993719842ef8dbd0b824334611cdbd22592fce6d18d929443111c00649a981c236522e2cd9501ca03746b74473806e00e401a8d528103409423985c50cce409c6b78f1501ba02024c0c0492f5925d601e81808b8b49846ca85c51fd5120e7e981871f0111ce8128ffb205a35d478e8e89010102d6333898a813b04641318bf3199233646568c9a807b50b404e875f0eb237ac01e809bab9e0c1c199403d8eda1dcc04e8deb02be184c330875f07561d6405a872d013610e405f80bd01725314444897500a6085c4c783f906165c2c01e84b30956047484b403d91121d7ca168473007a568cb2d8f712fee35fc07a8483184626a4790403d9bc2288401e8ce7130203dc2774de19c4a408478e4c239d0a3ad2239c8890ebe50b487784732b46596c7b897f71afe03d4746848288e722242e0875f08e6122c510803d034a199c88244739bc611cc61149759bd6026c3b68773013a057c30980b50ebe43ec1d5875d0546568cc05461388224dc204dc76d0ee602743af8deb02be0eac3ac80b50e5a50b404d80bb016e1b346f08053042e25d44c784d907f24ed4185925704ca17fc73095a32cb6266c1e486bb006612cc07a817f137a120c7468f210c2626a67038141022626a43d78e990f8e159c0d44e99a21a081c8474e8da1de17040d381a513523a343338eae9353189c3cc8113009a1ec47b48f6b20d23d82241ce81135240fc7f08f1d1ff6120c103862693533a0487785c11352120c79349a99d3226a481d853f15f13986366875d08e137866f583ab01361b3405b876d0ee602743af815f0eb202d46f0807908220ccc35c83c913b1026e330876d0ee602743af8deb07561d74bf9872d1cc2085c31e809b0aba0aa2810c1992041026ea4780c11412026c732c2a72579398604e875d0eb2) (ReplayFast.packedGroup 6 0x90c30c86772d964412006cadf05de194435086a7096a0cbc0ed925d052e186433b871f08ce16b487f8ecf1702003238fc99701e60f642d08a0515c10d7e1bf86510862058c397914327720f2c44d84710186033c04383d70062090c30c861b0cee5b2c5cf871f15aa1d4c45988af10ce1f8c91391610d220d7c51c8b170b2e29f41248280a2c34a34ba5836aa2870dfc32886a10d4e0cbc0ed82970c3219dc8a184670b5a2e7c58f8b170ea622cc3fd970f1651450e4cb80f307b2168458f8a0587d628140475133830a12e4a47889b08e144b636995050df144a636086f8927f523484c8d0304661cbc21896450ca2543c1698635093224fc25d817711024436ab88682927f08cc49f50fbaa4e1a0a49fc93f21f54416882929115c1441645988670b2643fe57285bb15c143ee32882d3097205dc44088ef2c1d24fe44d84b5030a02ec46745cf927e173a87bc305214143ce189950692bf257c97f50f18d8e4ee2871c2392f6d0d8e913852506c542868b590130ad2458a2e7d0a120950c1618285650ace4582105c20b0b9d37262b48dc8a14347442b491daa13312647e48536a12f2764c0d495f92be41242b19040a11f1b1c9f3493fa11e24fc8224d038e5e340a847c5650ace472a7fbd383109e1742182d0110ac6403a0e6d3ef024e27fc35c849d09360614182809903993ef671181991e3537be301860b0d09328e08c8def0d8a328a540c38515013d6683897c29e430464223844117f13bfe08c83cb017e308a744cf2116612a3e8739691020a4692543ce89150e15045474e578ea622bc913852515962c341b18a2e96ef3bfc5bb4dff9bfe063c0c68e569bff3d640c88dfe9dff3bfc0c781871f793bfe77f818b1eb136666cc8ff701ba35ca6ccc0e101b636627a0cf412aaa38da838c4190d0d41a60f382a4a0cf105422a50598232101c1fd8d1ca0af07b419441f783ee00ca828c777159d40f632897b0910f1c9436c8887252140ee31996e2a06318945184a81870e2a0255ecb6507022af2816c18b2341409e8f291d70ace414a782c61f24fd3bd677a8f05032a065c7024f059c2a06647824ef59cba3d7c0c98fc29be33bd46f84ff383e20ca21fac3f519853766201909898db268cb514817902e0f8a5f6cbed18da37627b2cc75030e317a29ed7110a7935bebcc9052999335bc6648ff29adb276419640b5816a35b2794c6bf25511976321865c80431ae40104cef87fa33ba743ce4d202938ce3658f2897db058c5f64c538c4a3a1a61bc54118a527de31189f69223082448848bd869622f25bacb75186d045637581149a6703847b24d1f828234ca68bc21f1a2d23f621788fc84fb191413e497b809625ea2e3c5031a3d0cee2e3833a9c131b04a434cef81be33ba2f8c0e50be1217e320885e894f1cbc2534df19c6637c40ca8e089e5b0e045674e2f9c5e3cb2812cfe91e5606347165021af92412a6becd7d231d3fe63f8833e9d273fac0a18e929fc3261c87a4bd1a2662f42729d1b51ca643d27eed24d037a363a7edceef0d923e0a60fc0df183d3f668eb94cb22212a9e53082b3154d3f2662d855e9353197c4d44dbf9b7e47446eb8443235d2e067ed8fd904123faa3f3c7e717010a7e1e58119053e0a6cb3f4fa3a53e3e3e95283029f17051c09d8f3e99eb462cb6490e892c733d44b14dcbad42111422391289b7f3e2c6df84411b953e2e222844723513e1e2fe8605054535b68288ff90cce40f267acd6d19e93e064ec96ce9ed73dac07180e121fd3dae7fc80e520793bb67598eed0cce3b7a7b4d0dd22f2199c8b24f619cea412c0c68f7a9e53482c9eb948e82df05bc2af4d69849209346b444cb8db61d3c96284ca9e4f330c5004f2384363bca383c7070f09313e62796209e432d1c2a18b549e33540c3364f158c3a188c5184ef385ca0762500c42729a2280422a4d4d9a9a412a5c3d0531faa061c7c14b81970e2e02774c1771b293b8606c80e51c75299e5338a309db7037406f91029dab082410190569c733fe471c8f349d8f05040a38ebc97ab2f547fc4d6d888a11046b64eb5afd2405a17bc2f72a953abe17a821f2971353e6af818d1a9d351e6a390549d4f3cdc0c790ec9d3f42e470b93109d33354c6a38fe71d2b199c7304e8d81aa036c6a84e898a8a14fc5504e85954a2a6c2a18a889ccb4e6c2384e61a0e241026c9ce6d1b9e024c6c94e538cce46aa714c13902863d0a712c4272c39378e6f19112981312c422a4be598122f92707c13b028e3d0a6fdcf851e6e199c7ba4de3a13e166c87c4d7d8cce468a245c48b1bc527264e48efb1c1e06647dc49c9939235f46fd49c9832e064c7aa403d807a50824c9c9df132614fc4e44e078a7e29624efc97f13be150c4db429581de0a526fccd531932061c7998d7f0cce3e126f6cded1f263c7c0ca90229bbf367c6ef86671b9d37b66f68fc3031e3c126f6c18b275d37ae03c80750a4136f66de8eb69bc3118cc104dbd9de2199c7714da3831239726cad0a11b2a38540c68f049b2b06240c38e049b273dd47718dc51b9d35fe8a18fa49afb06547294d758bb2023a6a9d2411ff935367e881871ef533ae30b846c99d3063c0c88df499cf3c640cc8e2099b3406478a81951f1533261258fdc993700dc988442d8132030203dc60500f502a621680a898e703940a186c49883)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x235c19492730cae169c2384b839cd615a47104abd820a0e24b7f4a81884e194413b82d51ea611c2521c3131ec10a9e32f82a68b9f290c7039578800b00142e749f98d5a12da4b2c383251922ee31d88bb0f1e116c11b82331b1124fe87381d48b9f157c2e743c385a61944b07891702ee12e4a93889b0785245e1698635110209a486b823303a918e67b884ba892318d4b4890fb097205dc07f8269046e05c222bc49911a90c2e24897bc801b021cbc24005a132257c00680050616482c4ed430b801a257c002981113b6115c2e7853328462d844af83a106860d2cb34954b0bbe596c14489bd06c224fc36593b907a20c2a1b0cb232efe0d8222bc95f07420c5cc0889bf086e2d844af83a10756173c298853321ee0d341a1834b08ae552c43686cb259e4ee42fe8177113603041e885e905125b2c53387e7122e259423e85651991115e9eb863908ae1a8435395a301760ccc047830729ee099423883eb24ad276e1a78784938b0e1451f4837870a2b420e0c6a11c61001600285cf0a6205b400681c10517423c84b41c1906e257a002c0050b9e14cc006872f13b62d844e282c50c7a0a2c0e049c593b62d844af8005074a0c5c87b89bf13f227141898a812a1e4a4a540d507131d27e600289db0b9e14c446a81230d8e43c44d3841724e5235e37288d693b7257c00283a50b9e14cc006878513f20b144e2831315020b144e2831312be0e9455e82c5138a197c09186cb2772276c4d9889b082e5b4a55ec5df0512445c49f4a819502543c5934a818652076c46381f92c3a4ab41b049f9abba276a49fc3170fce24fc23e9076886f2a0455e4317886e0c5c2b185652031276e43686cb1d624ee24b2d47f13b609346e48d728383587444d90f0800b00145b089f902ee0ec41bf85cf0a6226fc39786e5170207045c190f7303643c4b5f8eaf079616dc13192932f7a22cc43388452a460c0c5cf896513b52e7e5188023149907064df800516c227e40bb800d03812e0636795248383543cc0d90f12d7e3abc1e585b704c62c940e08c85162500164fc83b1001a0e3c00249db970209344ed4b819b8e35c42b38dd092cb25942b48d68800b0c4c0bb83b106fe00124edd0611fe9245e3f28a6713b500164af87850b9e14cc87b950f2f0621b436585fd0c364ee41e5889b018211c401883d12736075c04289170bd25b2c0fd8b81000a299c144cecf207e41342b19046800b38dc14482ef0fca00147ef90610ad225925c0cb2306c22e0443091f528ce2c9a5c0cb2317022c4c36093592d5d2e065188a63274927e62e7853111aa173c298895f001a4b3c3c249db9d9e411a49fcdff0aca1cd241bd20b0f091f963f28d97049e417a3f2c24d049236023cec30507751cd60c781911bf91c7e0a58fba8e1306347be40058aca1c2481a80051e391c263848f091e263c3478381b502965712384c40d027e001497890010fe60cf233ac34f076116c6ab882628b2705dc25c400d937e0032265c62d206110de18b91870ace406a1afc651086218d441b430ba91e032cb9c421789ce3e1ca4780cb042e5ce2182c34d0696023a0e0cb81060903061eb889b010e3992006c93f09325c5c397950f001a18cc5ed938102c652ec13b94bf07960f4c0bb80bd12be26f446a84bb29a6438c0de86bd119e0f6444c95ed0baa16dc33e896f069a0ec40b0837f02520c2c8509293018232140e0430b860a4a4c060873706160de45388ad3158e192c27a84ca861728c42c9886123ea519c51b40c1973e2e9a006c00d127e0b5c1859621030210dc060430b927e2714166872f02da0c4c4af85cf07560e9433d86750a66186412181bd065100360069098838328c41bc8acc801b257c0b681692a1e24fc24c97170e5e10c4328938b001a07048509133252605dc0918fcb06be0e84185435f9f963664850865108621dfcb8b872f07620dfc2d8835f0c320a6c39a871f0e122b3a2d8c37f04de19440b681630cc22e9c45a87c318ce030c14d829d08ce067c4ed90610cee3d042d882c1163e1f944fc879d049a0df2633c65108621cd438f8b1e83830034a87893f2e2e428494981c107420c5c4c7c38518cd0c5e8c891890ad240720e0c93f2a1e5c5c00690a125261dfc1d8837f062e0d7c0e0469787fa57220e0c651086205b4899831303810d7e30d81bf052f1afca2741c18ca210c439786190d06090c14b80310382549c19786a127710c5e9c58651086205b4a87913302ee048c189835e801b4e2c328843102da05a449f872f0d2e44cc006817702460e847e5830b940a19dc2738f8708ce263c20d8317061658b2502c6190d0608e46898b8912e91a5e49f950f060a2e04b8b92930ca21dfc0b1906907620cd45428ba7116222bc4199227140a16dc34b8682950b0e141c38a848d2f2e9c458869710662d745a18b670d821b6ca094ba78ea6519c36d8ba68d2f22c44578833244e4584348869715e6504c0df5069874200325cfc8b1115e20cc9138a0497031514562837914512816502869122c22b52502caf325ea2ca2006c3b12e2e0c1432884310efe44cc1c7800c8e6b10c423883eb07e2023c4de823920d11c7e3288471240a0f642db85a10d06076c30282a4801b0c4c09181772a1e4a4c9c58651086205b4397835f0a8a1cd439b8adf001a4ee41e5889b08e2033c04383d70062) (ReplayFast.packedGroup 6 0x2ec00281c322e6412c8ed8149039a10e411081770626375c7bd80db03521f1c9838bc3016639d4126910b031e305c8cc4221830a0884a3195a2839b476c8258149039a05dc1898dd71ef6036c0d487c70f924c1c98588ad237e0c4c7bd8dd7209645cc521818f23320e2caee910b1136474412695a7235d073682581cd030908867b08abd2041073677392ab2792568c73a80d529c5070e14f8127018205ac4df80050442070c43993c883870f0c00280bb018226fc14f81770626095c110816b02ce1cc4439845529a253941ea83d32c5a00cc0e6939b084e021423681d9251216ac0e141cd839a57cc79343c3800a03044df829f02ee52fc110435f9cb23d6c0c6901e853f03040c2816b02ce1cc405d84b925564f2414f80bd07aa11441e98033047e4934ad0429fab4612e444d846e84af3fb406041cd8f0a35ba060c0bb018240540e68fb306be05fa060c257039a00140604257853e095a1afc313030e3d3214fc1cd13fd095e0e680bb04ae05fc1898d4c84af001405d81cd1026060405f8220839b073410bc6cf024e18e20e6c005039a045c05d901506be08d414f96ff020a045c67d82570c721b1c10b429f81fe0c4cbce8e4c84af439ca5f94bb04ee4d3c04c8177017a090c1ea829f2f3e534c12b435f800a073411a80bb022e0f920e6c1cd046a02ec00283c306bd0f9611091728787439c05f863b030a03fcb35435f86be08841e183e51ee223521f2c78523c90f0e07f979d14850d7e873969105a61244a7b880703aa05dc04693ec851708346084235a71602ee00280bb2e2e2d842af950f16161b2c9dc83cb16122c3cb9288b310ce545c582416f8d82170c3219725291622cc19a88452a420ec2079cdff19ce5b7205dc0bb0abd03064ff811681774264079816d0a6203044df80bb000a543c08b816f051608d20b7c11722d605bc37982358f0a45da0b7d01302922c2c1a7911902de36c406d81a90f921fc419f820304124294aaa907482df404c0bb948f2d1a3b0c24591631c96436c01b8409008e083492940f3aa1e05b406080bb000a03cc22b90f102ee048c1a7981b05d62764b5f957107a2269c13140f38f0a413c8ef814901e606146ed831301b63dfc2da81a908ce1f248e1930b115903ce3c2904f02ee3bac2a391d481833f2400280c1137e543c05d8117202608d4166838f07624544c08818f1e9503061af872f01760014299964501822c2ca4682d32a1e2c34079816f07620dfc14b8b0e82df523448b95a3078503ce31296d8818319443bf966681773f242af80bb030a0c4c0b6853102de0304002950f01e652fc1458217822e1e14207854881e70014060816f2a1e02ec0c283130a6214cc07984e7042e045c1f283ab22ae103e7a8818f202d0f961da83290f0a231c10a86c724e6235c1658b9e842f05bca87818502460c4c0b685330ca20b3445595dd08e2103c1f293b90d4235b41d5821689cf001460b83a5042f045c75a40f381e6085c17bc3b113b60eda10bc00502c605bc060950f06fe045c66440f381760614091950f02da14c4299872f01fe05bc06080050ca203cc1d883b705ee08d47e58a050cee085c273846708350bde002816f2a1e061407f85330a6205b407983b10ca2048c39782351f960bdc502821707a2596c4de40f38ca20614091950f0e5e00141bf859707761a1c34282250c0a18fc0ec8d5d061e070c4ba846701e625ba31fc4b50611165e3bf8549961635a458740c1839a157c9ed80bb0a6605bc002859701820b1432f8231071e558c13140c1830a048c0b180c12bba2c3c1568313160a15248788b0b0f0a250ca848b088a930b441678313079612d444d92b308e249cc03f8b0b0f0a07144a185488183098c40381c5160a03048788b0b0f0a0edc1dd837f066a2c2443588a10dae2e62060c89b08e203049cd8031010a07522cbc65105a618d46818881046644322a4ccc9161a1afc39b8b050b2e21848fa9467161d121637287ba817702ec2af4257860a195211ac117161a2b2c5878a2f14ea18b40214221961a2bdc2a18258822f2c345658379145d02ee3978177000a543c25c94d308ae2c2c2428785105e02ec9ed80bd08a20f4c1ea89bd2f2a4e6c3ce9631265208847ee8116817705dc22b8785161605bc31c86bd0972543c0b180bb046a0dfc6b48b5717962f1c43a8a608177226c3c28b0b2a1e14cc397852302ee02ec12b86570bbe152458490ef22f9152644d90b908d6049431f882f10aa0ab412d889928b6604409b83b527220c8470b81a90f8e1f24401930b0a9213f449087370dae3a7c5848ed50b9654aa44cd135073a045a42ac46b0776604442a41179ab24e4470b81a90f8e1f243d781171dba3af475189211265215674c8b0884af095c23883b7071e4e6a417d1cf20923b942a3c0e329c51216002817708ae2c2c0b794d30972543c299872f0a4619843288d13226610e405e84512cfe0f4c2a389bd10aa200c87181bd105e1f1c9cd88cf090a2264af685d51ea604dc6b8900f1b0606a26b8d293131e35a63698e569a271cbc05f80bb1a06591444d88ce99932c34565921b161d322e797819c84af03bc12b842c98cf096c7914bbb842253223f2c7e520e6322c86c4a8185ae2a025c1cb831cdd2e9e7c881951e352e7e0918bba8d531aa4359832c971309dc5c4903a91af)) (q (ReplayFast.packedGroup 6 0x15cc6a042698882123a133c01d0d01082e00e86070bfe16242ef93610d09046e4ef8993261e15144be401d8b9a046c00e412d888234ba00ec01d0d561a8c2e682ff06ee27b42ff85cd003a184435b858d04ce04b438783a704161ad40bc826903a60d440eb420b803a17fc30882650a0e1ad466d8179052a33e2096c119079631042ff812d003a184410582650d6a05e46a08f21119255e2133c5cd0e2a1c4c00e86b52b1205e413342ff8b2a0bfc1d7871885ff0ea400e4295823235145fe8cad195502766698cbf04ea308200ec09d2b620072135c119193e163c67e401d8d6a173463e8181003a04641e58c410d6a17340ac8519134e2fc208dc04f16e902761bb85cd0e2a1c4c04e8c950c0e17fc33f8d4b1a5e35042b39566813b17340af86ab0e261a8c00e87150d6a1464ac4829504d6046467f8d4b180632b4657401d8d6e02741a4801d24b60bfc08c83cb0b1a3bfc5d0811b03a601dc4ca401d813a163449781190796027435a85cd069224343878bd108722e8400e8c49079e04642c4858b0a0e1b14bd38d1d18a2328a497ceff03ad24361dd83498b9a057c04e81190796308c35a81770a0e04743e68be484171aac30385ff0b121a8c3428d990e31027635a81270d6a163404e81d7269224bc08e80b7132902762e683490e1e1c4c2c4858b0a0e5e9c2ff812d0f021bcc308826504162fc404e8f2117ea328448695789943173435a928f18fb32845ba4bf19a2a1732105cc7d023200ec6468d3f19ca560c68c8ca9028e01341054be5826a2f92486c249049a2fc21a4c90d0d561a8c38c85ff0c220d241348da104cd0d262e6890d0d561a8c38c83490bfe18441328d15a91e2dd2486c90d0b99329e08c83fb080634521bbc5150b99099e30885ff04ce04641e5837697eb04645fa8c9f194e33f26d0c58d293131f61468c8901ca31f26ccc21f2b0927be32f89ee9b2f41c42904d89a4c6543419486ef2dc1360e2cd89a4996b0d0ca8649d39616274c2dd89d686ef0ddc65a8a309903155c1894c4d80f201dcb5d4c49989a320409e8c48989b04ec0a38c4c957b12649ea8abc9b03463c2b491969afb19ccbd94d75827a051c78f4cd59d5a33526b9c5df001a25bc6614d69828e35a26b8c99b0975356e027846718251fae3f58d5a844308840c8818b1c2935b66ac8215065135a609e814b1e2d335666a855e918f231c1964d598652554c0fd4d559c82401a695d19b23221bd48904d1f9a3e34ac6d08f0e9a9b45dc8b8856322d134f677b818d1c1534ae0c7818b1ded347e8058f45030e3eb266cc14f19b1098613090da892312448cb4d139c8a3d140c98fac8c9b1a1c32685e482c314240b04d0d8fce11f40d74d038de20cba673c2632cee09a2130c26122c5336609a802d020e54ba664c63f2aa930467148f888f773a343dd8d768503192c1404bcb8c0a4cb25e3c3ff080a469a4a1c6e30a0e250a5d3c5a717c5260e0a581431d81236e4c1916c905f347c695882f027e39fa3d0c7a10b4e236a5cfd0390dea40fa5cccff50dea3fea5abd14f222a1bd48aa45af8bae16ba288c5110a1e023a2ebc5d71ae9074610f81d0955316fc2e18aa892f7102449640d781ae25ea55ec49909752996abf8b2289130804244478b88fa1e2a4c1d1650ad24052437d2f51306223c2f6886e94c313d44234a438b7e2f7a502c7250c9627fe11592ba93b71b4c35f87e091c30d3c27888e093770acc51843f780620fda4a1c6c70e3907de37796cb2bd60fc40fb48278cb2209a443c6bf165501a62e180688d1b161c44343678d1a0d9a44cc65707d6175cb6041ef83de17642d7469b8f06483a349c5d3113117de35f86f68a5b1b4c36d8b4086cf1a64349869b0bee14b21b2c36506cd23de93389bb11ed235e42788a728b9235636593b8918f59d419945f78e5217da456c6db0c4a5522450d33d0e7618b4518489987d65b2a229d82b08a50b1e32982c72cc92206914896490eb146c28c89b28d5f1b3c92d86af0e3121ce4d1897490d760acbb741af961643bc0d744e79afa43b21e3d7a725120f1a0e6c4e7039a407a430ccc11ad91fe6375839107660cac10a87f890ab024c686482f9a3e34ac74d47eb8406083484f47bb9d1a034c71347a7837223ba3d0c4132ba20862179cef305e6076210ec21d06511e7601b80351aa91cd6106820f223919de10e81d0842f085c66c4655ad0a5012086c10d1f1a406c0ca8f168c7f08c4ab14639841a54b22dac21f1de50afe06e8919049a1e9c3f582be8b57037410685488b2f40b48294549849a1e8448c454781f22992299c6030c161a0a054c23d0151139e0e68ba68923463c2b1919c88a3463483e914d1b6e32b48bf440f8652178c47043e58e6a5f7a1e1c2730402559212bc25703165ffa12bcfbf032238420e6c1cd04ad0a7e16695dc84af37047804235900e583a110cf931c4e065c8114217842e062c0c38f54842f3ee40c78efa839b062c0c38f5a838706240c38df4821b4fec77e40bba342063c7c140b39a7a379a002c5cd016630cc05980bb000a06040bf83131c662fb2002c235000a02ccbc1810d01fe5e74189817721ce2d8458597170176482c43692dd042e186c0eb8b0f1612190cb9288b3160a05bc7b083a515ba30bcb298a30821b5bfc08692ce8183266c9f380328167030496b80c1137e) (q (ReplayFast.packedGroup 6 0x2ad62df85b916b52ace96c939911552aae9a8890295532f5c58049cf8d9e273ca264a8f876a0eec1bf9336950f196caa14a83862650ea342c72f08621a120fbd6cb00aa07da53bc0e5142d29c6a168ad88bf315042fc47438b0a170c3a14839909e217441c956f0ada061c9764a098b86548a503c3431b1128161d583a9226927f637795ea93db2ccc59c97cb1669279e77080df2b46367a4efd42d14e1274e4e993591566170c55a49d7a85a29da4e9caad15522aaa155c9230555270635f93968b2f165c7ea496992d22e1a4cac62b0c4a2dfa4c9c6a7065526164d197d1006525ee2db85bf2f8d25a69cd8d6e92cf0834986833e803b00746be492f803a3352495c01d2da123de00e88f685e700741794923803a5832488c01d1701243600e8a8e92070074b0948dd803a378204dc01d013508ee00e823a915b007470d4885803a343a43ec01d1a21211e00e8a08908700744fe4331803a0cc2418c01d124520b600e967e902f007449547e7803a5cea3eac01d10611f3600e89028f170074c0d4789803a4ada38cc01d304d1c0600e89688d8b007495046bb803a536a35bc01d2d611ad600e92388d5700748f946a3803a491a342c01d2c891a0600e962c8cff0074afb4309803a0c2226ec01d09b9186600e955685f7007417d4611803a5302050c01d0141183e00e88848c1b007493644cf803a133a303c01d0c3117fe00e86ba8b9f187cbb445cd8c5a28122cec9552621164600e953c8b1f0ba490a929b19d51636345972a8b171814306867e8b131afc4564549803a4eacb09453d8faa2442246c31313d511fe1c28387150511d616693d088b71b0c56f43cf8d7e5cac4518833114a211430f884710ae217cb4396b30096080423f83ce880f107c30f87232e5628449fc88a486a31b541a843cf829625ea1bbcf8f252102ce0598e9c86a319042ce4349a98e2b3a17fcf2d15710b0e560838116d10a961f989c0852b1b4c37c4257852a095c7c881971c450a5612b901e84430dfc110428d8a7e1e2a145c5610b9d09ae35c853c84d313546364267866a3042010c6ad004107be32c81ee8417150c29c92190d16107c34a96e70a4d075e310887c83a70ffc4b341cf99823e02096ca871d09047e0a3828a823318b446e409d87fe342a021c2092e01007635185ff0c1e04641e58043023e027435a801d02e605e4911928f08b6046a08fc043003a1ad40bc8f2102320f2c30785ff013a010c35a817908b61a8c911812713da096400ec0430b9a007469f812d0cc2350435a817302f2047c637412d803a34fc02181190796183c2ff86b502f2116c5fd82690886349200ec043003a16242ef8cb7083219846698bc50d6a33940b9817919ee31bc2d58bfa823f0ebc5fd8cf719a6047c06e8548813b06c4021c01d02320f2c2c4858d025a010c03b805300aa313404e8c8d19e2324c4eb89e71086074cad48a070a8a3bfc4c4409d80860f3c00e8c4d00aa014c0228077025a04641e585890b1a073c4e9809d0872308c77f8c1b03a60694651409d813a010c0e7804f00a20464105844703ae2fac0c68be883af010c04e812d0d6a01d4039807700f243240bb95a9251e046a04ec043025a007414a809d098637aa0e7c043003a31340288c5d009e0634612409d803a313402a905900a20f3c0298045023200ec62b8cbf1a3234fc09d8205077a166c40b8788808704641e580431742265408e86b48087073c4f6809d008617fc35181d72446099a0ebc09d025a1ad409389ed03ad073e135812d013a010c35a812713da16dc1619477039d09ae096809d00861ad42c6858b023a00cc09389ed0b6e17fc35180b724460b0c0e781d704cf00742c485450a7e2ef45e68bb883af1a8c2ff922304b1073e2c681d70d4617fc911811704d62ea2021c5cd0d6a056404e812d003a04642c6858b0086324c6448cb704ce106417f82190882087c63c8c7713da04740198091039e2fbc60594ae839f04b42ff86a3016e488c246957880871ad408c83cb0b1a162c1468043265634b42208567023a049c01981cf180258144158486839f17fc35180b724460d2467e4043851a1ad40ac801d0232162465b85df04ce106417f8219178a07f410f811d024e010c7908add0ace34a465d8ce117f255b4025814706a1010e2c6858b006627b430385ff0d0a184435187cd016e488c16182a50ee2010c2b385cf19a232941248cf28087073c35185ff2446046408b8ba91d123a145868c9f0b22010a1a8cca700250d261618116813b04642e686b502b2027469f84070b1a162c692811d0066024469d956d1a320ef43808bfb0f9a572a04ecc8d051a007408c83cb0b1232dc2ef826708320bfc3308bc5043207f410f8ce5028e0d2413b809c869304642018d24813b32fc0258cd3023200ec97e938f048a2f64a47809c85ff00745df429599060074626805500a601442c48d3f197e34646138d82841700742c48991131216ec4c2412d8b9a16242c5812d0a065e9a096c20b052a04641e58c410b9a181c30785ff025a324c644844104d219fc2b9846c84d300742c487e716fe4d645c2412dab160a341058295023217342b9812d0ac2181c2ff867f02320f2c9958c41003a16246a58d2f0fce007408c8589088209a45bf8b85105a4d6440784751a39082e2e6801d196e082a14ac5cd1a76) (ReplayFast.packedGroup 6 0x33c2ef802b01220f5c1fc8273164610dc69583dd035e298c3f2856319c50f761ee918c84e7177c71b83f705fe128c13987e5217e441c55b8dd284e738dc1398d9d213a437c866906301be052c127892684e7039413990a92186362c1268563088a2912139c2730912369c835911d049254b2244c2730296122483c8d85049a18e2251d0bb1b9a44dc880908b239a03740a5848885ff274c1c38381156a0bfa1fbc5df07ee46346718a6687ef177c68683dda32a42bc875912521024554072814b0492249a186c6cb2762482c44d82f5892e0f72155d20b11360a6e36592231c66265a13dc6050bfa137430c82ab1f0e523c1d781808153033405c80a883230bd434041518d4227e207dc3ff24890326379833e815f1fbc19b4089a8de55f2030c20313a90086204814b0f29004e01087a30f7a004a010c0211f4a02247fe806102f2367c04a910f0322440a009c0211f4a02247fe806102f2367c04a8035221e004c8c080e902aa3cdc0ca90ed073e433c09e9111009e012423391031db643e40a88445292202bc88487a30f2e38340fe80c880c302247fe80130042460479b8fa5032a43b41cf90cf01f63adc0308d9f2b460a743f594f080c33adc0448ffd0026008479b8fa5032a43b41cf90cf01f653c475b80891ffa004c0108f371f4a0654876839f219e278c3d987a51b3608440309113048a16d2010d11101123ff40098f3704f643e4010910f053638ec02780e902ea367c8818edb02e60ff42228eb7027220fca6786270ac643d40fe910902ba586214dc0891ffa2aac0448ffd00263cdc0cc923b219e04f4887802104f643e408987b302ea1e9401b80891ffa004c79b813d1b3e024c0698bc31b8a57e45c38439048a232487a8d172225008604480211ff909ee0448ffd004202247fe8763221e02247fe84671c7605cc75b80891ffa004c79b8139105a440a0ffd36b13c506e618e87d48193023c20c91128147104c5d385a707ed01960a488488043004c79b80fb01ee2aac7d24013a20600840098eb70346218c86780c91f4a59043da87f50145008600980c9029e3adc870943b25ae0ecc18a8fa521da06b401084a300a20c141fc909f009600dc66e9111032e57344188e3b221205140dc906503fe529c3d687b30f36019497841b9aaba00a40dc80cf1f0e205a010cfa521da0d7414d8135004244440cb88e31c762f6c69a94311f0e483c355875504624a4c5f98836819305d46cf80131d6e1dd471d910f20b61e8c3f880c9219e028e0a180a281931dd471d81751b3e443c82d879f0f56024c06f8315019248ea051c3350766028c19b40c9a13e09ec064408b84c6201c31f4013861a004c18e83b280270c348678cdd01fa053c3d3926502f21f541908d9f2212443c84f87eb0096022c76d801281171024881401382963374009808a93cf034c01a931320b51e9e1d9830d81fa053c66e81731f4a0c34888826d21f205e46cf809524ca1a0487a83bd1e76440a0f2c1530a06516a032d09f19ba01944f38ee104de3e1c233870303ca205c83287a71bc52e1e1088c34853706c414d4aab82e63ada41fc445090e5b34089482da952416a3b1c1751b3d0a6e0448ffc83233b6cb124089834602247f39111220605445e68ba1221e40a40c881a91b3e1f2c222971a8323022479b911103463f9c7538d7f19ba039c23095a302ee118c233829d05363adc87c909f032207fc832809b085a10e44168fe08323022479b81a31afe3f9c0bb8eb701ee44448818151179a0124bbe415187fa3cc2044c0892221022e34090f481132ea488481511752442404484c309c643e40458fa503223adc01b8bcd07fe01345d0931117520224261883f221106460268ba102ee367c887803501b6159441f8b8681172ea4884808909c643e41ff804d09be130c5d08cdd031643b418880a301163adc49184b5221e43d42b2803b179a24b2045d109011605462b49102811744245d0808b2205028e19087ea8117038c01b8c0e8113440c1898bbf026a05445d49109174215a42048763005602240928e3b032243b419087eb17a1022688484090ad2038c0a890cf06263adc01b80830112022c5d08cdd019e119c87c91eb009a028c1938bd10422366c889963315561792051d0f9009a47ac13791090812427c3f5879501461f6c33081e525ce378a3b1cbbf026a020c0288bd721da062c0c88fa51c76027c3b1939b2f4a00ca5ebcba9221210242b48bbf026a05441898ba10642427c3f5804b17a3038c64d8eb6977f2ea48848ba1020a3e940c4818b1c7643b45e68467220643e4204804d06220c9486780fd1d6e042407a802d19ba24443cc81fd03aa366a5d4cba9177e444487690cf2bca57347d280f501fa0c840c48eb7213e1fac71d804b179a119c88190f907fa370a5e6c0e322052efe5d4831121d92ea60c58fa52bca44425d0ccdd0292051c09d81412212433c79b8eb706260c6418684b309a217fa5c3c3ff03a624b479b84c306251e460d8974d134d13ae09886f10a1213aa362c56323c1182e30586c48efb0f5422a460b8c1648722eec9a7117514763be939d297e1e442ee9277017a14723c8c77d0f212e0628397a296eb1064bc0808e96b7048c0b04b358a2e144c45547618cb64a043b093e096670de450e45558aaa00f42bf4ad98aaa160255cc45f0fcd)))) (q (q (ReplayFast.packedGroup 6 0x1584b40859f0b7e0114b43866f0c4218744d083fd00a201f406c84871056200c2a587092099011602a8053009e0ab44f7804500fa09d43bd890880fb013c0288e03098a39c2022c77b1361009626a844d08ae1e0494888b1106622cc42287fb0db216642bb85730ac201540298045009e014403b8079004a198430f85e70aa6107435f96812d6616fcb438d690dee0ab469989ef08b20ffc47988b9188601f222cc6bf10661b642df86f72d6613143e78f1c883b50b40eb402589aa113422b9291004a153c2a989ab133249dc29c8978804b135422684570c8e009434f854f0f06270a012c4d50a9e113422b878108b2107402a8025009e5dbc59189c3131a1afc249948d0d1a0b6ca4d893488b3113422b9291115e4ad436c858700aa013c22c898d2ede185c4be954d02c605944a6940d1229116602a804f24ee523471288df0b9a241222bc773285a252a226c44d00aa014c32b9638889b50b4498443f8ef628520b7c61d02dd0fde369953113e10f768028f3f030e3ea21ebc839114d0e662db8b808717109c1c543958d8250b458b438b8c76181a178c00502e6115a114c48d02fd075e0df83dd165106fe0df82f124022bfa0dfc39514f60e2c59182f115fe08a456981bf03ae2cac3218385023228dc11886aa83af075c9bf439585e22bfc1ca8ae507325fdc595439996160bc457f822915a60e0ca1e88af244e14949bd8691251a10c461f4395872a28dc17893db15fd0e561788aff04522b4c0eb8d7b0ec22caa1c5c2f115fe5bd45958b0b04522b4c0df893b070a0e2c53d86530d0a28dc1bc92590eee058c44e84a728e61514572438b961608a456982f115fe5bd459581d71af650f451b88af10a21494572937b0d161a44c0f921f2716058c7e442f185e22cac0eb942085e308a456982f1186e2c2a178c2f114f608a456981d703620e3ca088c63146d0bc61148ad303ae24ec6bd864b146e06c41788ae50d3e2bc41b8c55325d50bc60d880bf2d16048c08e8791117508a696b81bf03ae08a421f8b29127626fc57f82f116560e5429c8ae502d6059c2b081b1089a0dc455d95db07124f948d08d5b22690dc60eb939d04510bc6c04822884774d9c2a188d68453075c1148a7b04760dc4595423ba5aa2c2c594822914f64ae49728aff02c615049688394845324ec11489bf15fd08a658581d7045249f459542298c9611341ee8b290e9622bc292854105e1075e0eb8a3704522b4c3058ae5071608ecbc18b2887172cac3b58b2b1652075c51b822915a60f5c57f838d240e058c3058ae527d22c5211dc22915a60f5c57f85390729075e0eb8b2304522b4c1eb8aff037e24ec3bc87830ee22ca45858b2b0c5a150411d8a7b0c96603c26341d78cc20fdc0eb83dd0f09075e1148ad3037e24ec0eb86b7073227d4b6b41d7871608a456981d7109e229c9648b2905e34f3c58a41d794f60acc1eb8aff07ee2c2c115864503ae2b941c5822915a61cc40df893b071a4f9432d84272c36181c578803d048255bc0b183730d4e0bc406043f78ee60e2c595822915a60f5c57f877b1652603c782438b87ae2bfc0df838b0a8221b4594438b84522b4c1c582b307ed0e2e1148ad316161dcc59583d715fe1dec594844d0a862b9431181bf12760e5445987e3108a0c0c2db8b150b722c741c58a7b10d211460ed89fc87170e2c413938c889b0e1c1fbd46314f508a61eb8aff07ee2ca4114844d15ca14fc228422987ee2ca411484518ef62c2a114c3d715fe1134572841f07ee2ca43b5877916562c8c22882291629114642688b313ca149a114c58507ee2ca43b58b2b0ef22c8c321847d0c420f5c57f841f0e4e1f7c42297032eb2112c3368229187228da226c3f724162ca21fbc3d715fe0fdc1bc8a3708a211343fe8551109e22a40b292df0bda5e44294445187ae2bfc2a1948d15c911361eb8aff02ca1134a288b2a889b0fdc1bc8a3707ae2bfc0df87711646187c2288a7b28565ee4348844c88a31cb43248231102e0e6a1fbc3d715fe1144412816516560fdc1eb8aff161615043998661182a1e1444e9209245e55bc1b28af106fe586a228c3d715fe1dcc4128b2a87af0f5c9008b0a87af0f7459481bf127615841eb8ae50a8a18ac9c5855b0aae2cac3c28fc915e226fc49781630db62b4c11483850ea6505c45786912ca10fde3b88b2287af4e041ee856107ae156c3c243d788560f7459481bf0ee22cac24c83d708b10f760df886c872b50f49488a7b072a2c721ebc0bf27b22f6c51b8ad302c65efa0dcc32503710d860a380e118850c3683b885309510bfeb10817309710aae10682110cd50a6eba8802a84f73d740c98e5a84e736048114217a046368c7e141bb800615e2048c563042d00aebf987010d961cac01584d7099e134c14d8091030106be95f944b001a0862048c6cb27ae482c91185fd0c0611c4a4785070a121414278863100061d241d783a7075a03a404781830962049c7f981bb03fa177c82b809106c2299c68682ff19c50246048843704e62c2c0d788c5154e0e14be58b5084e706bc23e8f72835f27b41c283811521024664384511eba43ac89288d1009204f407295c880575fcc36593b1055606049f5811d0246125c9f7920b1136488c31886030bfa4f5c3a487010e5611c407483ad16c20ebc1d3830d09ca186413d913f257e) (ReplayFast.packedGroup 6 0x89c8af84e30e9209b418980f51d9245a4380844322b61ccc2728798844f026c88f917102960ffc01a804d05e64bc43d980d71f6e529c76483130986089a179c0d71f6e025404d84e5066245a2113d17107fe013401a911f0296353449640d78136447c0408c692bca05cc261898302ea36d43ba8e5101a645dc8b891691a9a1114113409b81020e7c8ab809b1ca2035c0cb8fb6828b0ea487040d7813639440408d011062053cae08c692bca05cc0ba84e3062a45c4764915f215605141ff8db501a61e743508d0107520d2c1e1801301ae0914179409b810203a42318d0110621b3c3ba8fb7077a5514189802d1a6a3b2418a826f0cbe42ac3848575030645c4b0a87ad0f361c0c83d809b0ced1c2604083110eea118cb1088e2877b02041d4801309ae45c4271915f07fe130c3ba8fb71a0220c48bb8d4d2b863b240bc84b51b6a456c06e8095077a57e422394d9112d0cc673b915a81030cc49ad90170e1634040a995e51f6e1c2466684671d925734ae0915f005a009c0268755223e062c021915720f60c84491890b11de1fac8be840101011c26af287091f6d1d762338e508eab57947db8755202d1c267288189202d0cc61988313202e1c2c384475583160c448ab47098e123b22272d11f04121392384d4e3202d1396384907a87bf1e8c40783cc86630cc476484d722e2138c8af83ff202e052426184e509fa491441d801707bd139626b935a8663135c8b884e322be139426190170e1634043aa83310eba36d441884b522b645dc1de844710391d7627290170e161d54198831102ee455c0c58fb68eab340401d803522b636d434081771f6e062c18e91568663447c26b917109c6457c1ff804d202e0524261833126b624b2198c14d01fa34041018209215641ecb1983308e9310248b44709a23e3404101820d042242ac870870922f91cce026812508ce457a393c0df22d11c2e07191688e135d7c478887c8787012c1d4839f002623241e191568e03307ca5343cd877a0fec1e646e784961b9a37ec09712151b7611182f88323105ca868191043e1b9438546b79d9a3a440ca8e8a8c9b56ec66d4549a7fe15222c6c8a51166163490c45ed9ac635440c68d76847b53d411e85ec8b230e1408c451d8a3a1934bc644218842108c3c3452b872e60642c8407380e639a42b38e1e86eb0ca49d5832a82d709040b58374872750c43b5852b072648d45b3452b8de60e4c35b876b28610e4e48386dd07265ddc59e4393a8621dc42a286dd0c561bf423e9777072648d45a086bf27e6217c45288a3113a2b3c3ef8833241253742ad8b3b083e4dcc225852b0156058c36f85ec8dfb1b74bbb8b3e8dbb1bf491a84c32fee014c36e46fda8621dc448393772fee2d1c5a486ab89ea4fcc2a286aa80a71afc02946dd96824dd45a546b7920e5fdc5a68b6716aa5ddc5a188cb2dea2d8a355d755114d1a7e2ae84328d1b0f3c9e58ace8d0b22042fe466f9622075a29dc2630d9a05d429d4653ad2a0602324c3852f790f9e35286a107ce13a231fc2750c610876109821c8c73435c1318213065118de2af84e32edd18c637889108c5b2a0c47f435186861da419486f10625077636c838328da22cc42287fb0c3e1afc2df83510b3e5a1c1fb889103ba0adc1ff8a168c335b9434e8385280116d631186d3070a522c7d1830b07ee0ae415d8481142d15263678731289a4b5c1c485b511f608fc2a48a068c274bd4a3d92908c171ddcbec46078da65114a3d86fc8a3f147c2429447029e21e41a783891fda06b4a3183b3193a3aea28fd447090a0d3c1c482e906e631a4283848d0a3d17f632597428bdb47acb2e83f108ad179e2a086bf10dd0bc62c2862525ed000e00182f08bbb000c5ba45db80062aca2ebc0031669173600185dc8b6b000c4e745af800626122bcc0030af1169e0018d708b2b000c2d745778006175a288c0030a2115ae00188748aa3000c47b454f800621ca060c0030181152e0018b88800b000c002430580060c1229cc00311751356001890c84d7000c13544cf8006313a263c0032cd50b9e00182e68953000c4ba44a78006304a251c0030c25123600189fa8913000c42144878006165222cc0030bb5115e00189d8889b000c4e8443f800657621abc00313790be600192b2851b000c4dc4275800626d20dfc0031365055e00189a68237000c45540c78006268a047c003133d01f6001899a80f3000c0ab4033800600ca03bc003011d01d6001835680e715942b18e1c80c3464c2b4918a80ab190c78c4053a85a06fa015c02b1f910146916874e809f05ccb104025827a0182001c053000601440278025036235bc2a7804f004a01440d8913500ee01d403c8d9500e60e2417c4053804a5082022c56307c9009601284d500aa013c028804500a601f4063875f0eba1db4585811b138e157423889af084e264423e828d03460c3208dc055009e15aa063c025000501f6591876d00050116022802509aa014c39986f30f0a1d7435f8055009e156c2ae8471084e046c03e972b114e2174063897f136e4ddc4ce40c78dba031c4c48a6114e1031e23e885f116e269203ec98d13864ddc4d54053804a1dc40014045818e18da012c025008a1dec3c18a0c808b1e04012843f09aa154c03b844d0b32115c3c080790cc2179c0129291116621143fd85770ae6)) (q (ReplayFast.packedGroup 6 0x56c058807f01e206c40a783af00de064c14383a907460ab494980f9131e0e1416482cd106e06ec01680fd021258dc10f813300aa157c2db896f17b647ac2e28377159d015608492930266531c2af8acf17b61b642e28bf300a906ee0a7954501e20ab439081bb12de47ac2ef41bba98e2b3c78a9291156a3e3a07cd1a105823f0c8938ed1044e03e4a789555040642c20add42d058a02c403f83af03260a1c1d1815b052209e414383a3075e06ec8d082c18626135c248429185820a447e18b2d02ca15145818bdd15d10b065b585450a822ce45ee8b4e82b746740ad8290816306c41d7806f03260a1ca1680b1022d056e13c919c816306c403f8be7029e055c1628245036203c41d7828707520e8c0dd81790626130c1fc82790a0a1c848938fc31b76465c5858095029613f40ad883d0dba4c1c6d680b083770b141d483a3075e060c12d8279044d01fe0a7828707520e8c0b9943b03760b141678157029e4eac160814f275631a403f921f21cd01fe078817502e607ec1f68505060e12e403f86dd0b590b060b9813f06561ae45b6429384f20a466328ad68377053c0b9943b02ea1dd49d583af00de064c14383a907464a4c0dd813f06561ae417596370522263c1498ed12162420c6dd9663036a1f5a148cb6d037d06ee1d7806f03260a1c07881b1029e05cca1d929302ea1dd4082816302520ea41d181a303b63aecaaa83f90526596c0fc82910582598c1c281ba85830b0494941bb959e16841ec81ba858328cc5139291070a322a149c473024a263c76891272106598c72e81430412287406295c8850f053c07883a907464f9496b94632c8e0ba463493ab0656085475d96fd2e6207ea13cc385070e277a113ced1224e420c0218fc2843f3f5477791450086424a100c28f1de9064e1d792dc82b7449c8cb86f52345051635286b10d721ab424b8885065904fe3508992825711fc1614107817e173206fc5c30c86189436993cf190a4c5479489c1114a228c2028207108a20cc2e78a772251028e20c821f13b9022620c821881030224037870b202d01be06b917101023d44037917b098a457c3ae8331011101be044806f02ea0ef2037c08900ce035c8b8806f1d923edc6a695c28113035c6a6808901ae45c40408f5100de3b2407b80490146577c8b440a381023d440378ec901ee04e408987b71046035c8b884c522be45ec2618d0100da140437980df202e041c88f96f3041a080c87090ab08be028c3d082870039041e0fe810722fa083c0a2410782b602047a8806f1d9203dc09c841322d2119c21f812a81bf068c06b917101023d44262915f044e45ea06bd17b22d202047a8806f1d9203dc09c80d701be041caa78175025739446da882d22ed041e06f80d722d202047a8806f1d9203dc09c8037202e3ad40c795dd22ae004c233811322be1ecc13c8201041a42ac187911e81bf02047a88fb701be061c80b40df9f6e035c8b480811ea201bc76480f7027201240c981951ca2455cad183a3073e36d42338013223e037c8af820d0e89035e0408f5100de3b2406b81071f6e064c0ca8e5122ae0e8c1cf829d223e1fac304410781ae05d46da917701023d440378ec901ee04e408987b3102245a406f815d009220b472880e908ce457c1fe88ed0f32456c0fe841500ed035e8b480811d6a02047a8806f1d92405c071826f01ee04e402481130f661ebc0c787e90f8e455c0d48293053a004c85582012efa1204160408981023d4403780891d9101be8b480d700de03a472882f31f6e02040c98f5080df041c1798fb700de035c0bc84b11b6a456c22a8dad012a037c201962714e24c1c06b81791b6a00d40aa80811ea2012409581950f26455c0fe83a3073e01dc00984190e69041e8b8840901023d4409f82f31f6e035c0aa804922ee35340838db5006a111406f96230f461ea49858797104207f4247807709fa140426285cb22be104c8be406f81ae05cc8bd80811ea23edc037915f03261d72037c08106c20f644bb806f27610d86037915b01ae45dc8bd84d322be05cc0bc8fb71b6a0254223872707be57e2184c7d9079901be25881071b6a130c8b880811ea235341798fb7032a01bc8ab42f382e6035a037c0d70e9200d40408f51027e012427e83a3073e208c76d84e500dd041e0bc80d781ae041a113c4671d69041e6da9177020e45c40c090170aca00d40408f5102760124680818f1d6a455c60b9169002610241b0911f044e456c25a84ad0611089e06d9616820f45dc80b81070ace45a2083cdb50962456c25584b3030200d40408f51202e0124680818f1d6a455c60b91690026100c1b08309223d035e80b80811ea205dc0c38fb68137518c9cd4081a2f6020404d80d7044e15d426b95cd005a041c3fc8fc8844f089c17983bd8e4e36d2179c227077a0bcc8af43bd88ce3944198c0d922d10bce179915b0102026c88f80d702f23edc764917122ee052c77c916885e7020404d911f01ae089c0bc8fb71d9245c417990e12c2a1edc411814f22d2353406c960b1ca245f420b8b7c85e703948b44227a2e202041138db502f2035c7db8ec901f2026c88f814b05e6457c02683ff0f32083410490e118ce41ea179c0d71f6e03e404080ed0136447c0a5814f08ce1d24092879903fa08444b7917c844f026c88f91710296035c7db8081029e) (q (ReplayFast.packedGroup 6 0xac55047ab805629f23d4c02b17191e9e0158b668f4b00ac5a147a180562b523cfc02b12d91e66015896a8f2700ac5de479180562d323c5c02b17251e1e0158bb88ef700ac592477980562c323bbc02b17c11dd60158abe8edf00ac552476b80562b0a3b4c02b16d51d8e0158ba28ec300ac5c7475d80562cb23aac02b15e51d260158b008e8f00ac51c474580562c7a3a1c02b17151cfe0158ae68e7b00ac59b473380562932395c02b14451c9e0158a588e4300ac52f4719805628fa385c02b14d518f6015863c8e1300ac5d9470180562aba37cc02b162d171e0158b9a8a9700ac5ae44619e8e45340cc8e468537402c2b4914c812f568c0f98461012e16bc09a40f180561be412b81cd25ae152ca1a83b704020604ad18701053603c22a5c1811406095c0e695a301ce1c04a47817f029a0c4c2a582c919be0fa4ad0454b80560ec41a7854b0b8e1e12380c231058a0a8c18a83b08df3454c7d9818b202901f65bd807c8dbb0bacb5b46cb8a2e144c0ab45558ee615521ebc5410d7e1b5c27a83d72e551b1636286cb1b2209246bc46cb849e093482e46c5a0de43441258daa8d63479436291d68cf74d949a180748717196c1c543c5878a00ca294c1731579133e0a9867a85db1e2c17682eb099d11ce2a081652f722274b95868f0d2250a42944317836211ca186c4570f1501161868317008a03ca1a4c5b70b760d22015d7510055105e20b955a8d5b47948eb8441236519ee37289028c6744bc2238da88c5f372c6d2912a8bdf16dc2df85ee8c3316dc2df94c7146517d63608b128bdf0d244ef447792f627da231d44d25ae4a6c9f286170482059c231803307de11da2edc8fd006517361a181c48b6b1b5c249969d2f7511361a182e10dde0e3cb53410b8d720bac085844c8b535eec91097ee85e702fc0c0818300aa047417940bb8176414a29cc1bf2bb90da639e873f0d1e1a442f785a906d114265cf900288a7170c246443ba2361d7c88a43938726277a1edc6452f810a6e1d5858083bf05640ab41af82be1c54338400f801e52aa015cc332e2e50b414d81af0a7200ac5689725116621149058ac514122b32015d42d2f065c5c14d81af005614e490583db15c62b7c487891303be28a2015d717285a0a6c0d785392f0600ac57e8ac91236247c57c8a2d03bf1b042e185b4805750b4bc1829b0a7206bc369802b15a22b3490592190b863804562402ba85a14e40d7829b16c20e14a3388b3108a00ac32181df24162b7cbb5952306da16dca63845283bf5f2c0ef84f107962352015c1af053614e41c29467115e489c4588833285a1d343958b13146a1b2c24c802b0d8208b40b1836b05b6487c2ff8aef0dde55fc97a429ba85a0a6c365874716110a6e0d7978324161b2c29c942d15962c14b8c86d30d82170c4928a2f15ba2484116829b08762054433887f112a0c0cbb495350df2039415c847b142d10ee2e186430da61c94bab9517112a2114b81843b2ed10a6e24c849715ee2a5457641c5871e08020d7d42d2fe65d4458797f3285a2c64a1697f32f0628ec2fa85390b86176c23e8c332fe650b456b87290d962d8411686192a2e5d1c1e581c5053606bc57a88cb119a2c0c44a8499108a12fc2e68c3a835f1884330921f27622c0c2848505083e06bc60c874285375fcca1685390bb617d423e8c3315ae1ca4116886d0c061884b108b03083e232c3a18af50c820a6c2198b208c33170c40a886710fe22544fb8bdf119a29fc59092e115e917d6b8b942d2fe62c9a2edd20b2fe630322e6c177191d16b62db8ab5069114e65b0841c8a3b3f047dc86671f3d142e994954b07751406836908d0dea4252275c379010113963b981b10aa912b6286847288b318bc8ff4121824201da1a3c617048208fc25443459a060d141a380768443116434342178442085a252d42d124112460c68e2a891f1014510448daa324e92015c02b1025122645188b1277d121eba4851c89030bacb8942a385421184151447f875a0202239c7810afd11ae10682032135118e04f97d10065117e77795fb2289114e3378a64888718cc20a841908a510fe6238b730a162e3a214cac115462a4454c93771585104e0ac811b08320b5416b84d910d6103c20981590236106416a82d709b20b343b8867b08de1c642af441382b2046c20c82d505ae13643c1886a881f1424282811a80c3018480f43fda2a23d2c0cc8e4a87db39547ab43eb81ca03746e743df8f0a0202039c07317050f3645383c38dae13d441c43bd845a0de40b292330bf20da44278691114e1d021dad233113a48242fc43b38eae22bc91385d1109e18621d7c31328b605ea1d1c6d30c862a5c94f40a18ca202821bbc77f069e1b9403f83bb091a4d921b3c4a507910d8607b94f086630dfc1004191832250e2195c39d14090bce05f853882b711ac0ad42c38d8221da160c76f15b10a462fa8366850f10a4a8f4227892e13aa10fc61f132908061d98055076906ee0e0840e83275a7c6b9415b81d6237207cc6c7091103c681381168163146428d807680ff0d3c3bf86e50bb501561d79421075201541d181c1117a03c40d58077028a01fc1d183a9075e015445e81ab016203c403b83291dea56e41f586ef2d960cb424386dd1ab902c61d783a307520154100832880ff05cc5b6406fa7ca518c6ac4055a85a) (ReplayFast.packedGroup 6 0x83477791d70d5a46cc63991c681af06c401183a700fa0e4405bcfc92289008e03a81b100fa31a41108023299a10545e98a0f065d008e379822118d205740ba83a7035a01d402a807d0fd6004c06b802303a2037412680b7100e165409c8e8f1e8638a4ab541398026035c0e880350fd601240f98ebd214604e442a8e43273609bcb1e8d99228e17c489c41f3849a037413381ff1d5621546f4833f27361fcc13797cc83a3355cafd8da8816f01d40d680b7004601f463486e50dba07440f9402383620e9c06b8055002601f41108075035a02dc634815d02ea0e241bf82631192045c515845f07220e3c37283770abe1edc1978cbd02da14c436d81f30d4e115c94e85b70aee12fc1e38287146222cc1e58867108a008c3bd95230e65008e86a802284430e3c0d6815d01120e9c191867b00ea06c41d3943b2a9e31a40ba837f00aa5334255841520ce0c1c00988c9101e0fac6c98667100507ce1d381ad0cf505568658eb31e6a11ac1b0410f8efe088205bc07d02ba0e9c2ee86ae8163468473d81991f0501f60d8839f02ba1cf41d680550d0e1c8403a801300fa043c05882a9299a2f3c26c83f9068602dc8c791a309ce3b448c280e5041e189c7af83150b6656ac91b40b782ba035c5e782a909b20554a66841500ea015434384f103e602dc11f849907be283c5e995bb060e130211fc55f1fb1055602a8155002507ce02a8013086e055696996472e1208fc0ba855f02a902c61aa80b0821f0e7c1d6941c80fb0eb4a18815d00aa0eb4009872100ea1cf41cf84f101ae0d3c15494cd179e13641fc84150b9a518c03e80b72342463c8d18ed111c6039410784311f3a189c7af40b7822e1edc009868703461d8c1c28dbd1ca63f6429688e3173a10c47ce866708fa37ec4c391c880fb0154045823102ea02dc1518307062a07cc366807d021e12a23b1c8370f6d02c60d680b08e8709e43db4721835a14141824603819a176a145c28b0c061c8239ec225035a13ba354c951088e11046af4003800656ea346c1730009195608d97328aeb5f542b98575208119361a197aa838737dc0e18d3c8c07180c3eb4613a67a28c21abc35717b5180e145854314a5131e12c85430a8a2bda05ec0bd098d1806aac8e72889f255422745f593c223e41c1895c8bcf1de453a8acb161e35ec51745ab81d60a3c10a84332b710146321952308fa16dc4708050897b1b042dd8612894f27a49bd423fa89a4b5c120823f02ce129a1cbc66102290d1e10189808667154c23141fb8c861642080c6eb02020456a31839705d24f4c543927d25ae4a6cc0993e502ce0ccc1d58d09193a045425e826d042a4ecc0fd4333868e2a1ca2692d702ce04541a58332868f4b5c0b38397068e0d344494347a5ae059c1cb85aa86671bac174839727ca231c1998241068e00ca2d5c3b1029e224a1a3d5d303ee105c1a3401d8c0a180c30094c7003a53d228dc6c31599128e2dc8bdf254e0b8a076c51b0a32055c1a7838f20ae022c25180ed016114dea168ac48a5715043f044aba99a01548384445888a1e043c1877316d21da45b28887167248045a793750ee61da49008b4f0a8625c42b0868d168911163b98ad70f062b443c081d70f42111425544b3836202fcb458123023a1df408344ab8362312c5634445ae4622cc21c81b10c86187c3868ac5159a24dc0b78a27074a5ab210fc6870bae160a099c3a70101009e0178027026621820aad1e51bba475c222824d0fad03261bf86a880eb06b40d880c902e6055403a876d0eca12ac326407582aa032410f82010a3201d210fc179096211540aa870f0efe0eb4189817902e6015406484b10956193429b8dbf043e10fc2598cf504f60e1432a8b31165e150439e44b396f22dbc2a08742843f44f48f191d122e63f446eb910b0cce16aa0aac17902e6015425881550a422f3c3388c09096612ac093821f1f92204c6df852b0f0a08d40ec8c2f145114ae33882211fb22de45b78fd70e85087e278803d276a50843b88b23043e1d8c5388b9727e6227429595bb24122cfc98c8b90843f1dc49f08b230bea1dec2f3821f170a4dd45db45e796f24dd45d5421f843e2c8c4088b7f16de4d642f3481196461b5c9f98545113a2704904935927062ec2385ca5714ba150438540c9872203221dec541077903260b9817906260e7c1d38055096205547e488131022148483880c90055204618984b10de6146403b81fd102203260648012902336cc7d99173223643748ac8f4d01ba111cb11813d1ff21e8a064c55f00ae45147ea8f83236647946ee820d027a037412684471232480c3d183f90fe2032429042218442365a407c2631b5a2324524480384c613c401e8dad1192292c3998a4f0d7e0fda3fec6010c2a099227cc6c7127101b60368f6d09f2538a276c7830b050fce1f984ec8a3b12c400244ef8832057c03b427b939237c4333827b0a3a384c0ca84ee8a3b06640cb8f0284f737c44e4866704f6147229dcfb5032e393a1efc0550a7500ae01583de885300ac214439580560e52383c02b0e0d1fe60158aa8851700ac14547e980562a123ecc02b13890bde01582f6822f00ac08b47d7805655e2096c02b025910fe015843e895f00ac25745c58056171212cc02b04b11f3e0158a6e8f6f00ac94947b5805624f23d9c02b12811e1601587848f5b))))) (q (q (q (ReplayFast.packedGroup 6 0x6e4261908d09fa1594848400b828e00e419b87ef0fa20724a3c800b2b92035406d80719c5a1bf46c64015848a015c1d28055192e3f8c1048015063a0c841928fe900b61f54a3c90490fa2052c057401580ae0e9402a8f1f027a3f8c1048039192e0b441628245066e18243f687ef1d421ee43e881c928f200547f4812f06460c6c4b480711b2a1f54233939e80e3305c1d280551c4e049403880d302ee35da038c2d300ae0e941ce80552b920fe40ab8159209202dc1ff85e3206d01860a3805d04120cdc3f787d103920054a788cd680bb12447924059866e1fbc3d787d100b1016e7f18fe91d4214f4a3c4059839251e400a95a51d55015e1ce83a500ae36a402a900900b2451437e8e4303123eacaf283a5073a44ec02a900900ae36a460b8e4301aa45042b2817729c63af202bc39d074a0154055805700b2451402d8055074a0e74667405ba01257940bd8ced0372331a02bc39d074a015402b80599e864024bee8187182e3eaa02bc3a5073a020402a900901b601640d487c7260e015c12280ab0712061402d942d022d016e1ce83a5063a0154055818119da03f40a680ab182e390c2c091411786137425a863280b333b40a48ec71c1e06e489d4057ab3202b47d58093182e390a026c6011c4d010e3308784804f051c0a59044801300240788a03013e568ca0280eb1fda021404393e50762485c2c78549069e3584617816700660fc41e0807b146217946358dbf143e0e1c527400981e2568cb49938b2f39001e025938b018e04b40038f990012009c1c790ac804f012c013879f12b2062c7f281b112ba1504860402780960d748534009809a012c00390b508d2031c7cc812d2716002485680270702059447a402793be0e1c2f089728013012c00380c72b4606041d390c4800f015c1908057000e0c4c18a802705fa0c9c9f1812d0086043c0044043825a015c0038313062a009c17e832727c607e409c8009070a2522013c043019a015c0638007004e0c4c18a83b12a8a00bc17383068087015c06380070626568c0bd80e91a6a5512013c31301d60a3c69a95a32a8a05ea003c0c700ae10cc2d5804308d213840308c710c62001c6648a0a800f031c0308057062a3ea42d58fa10086136c7e68327004e04c404b8d651f8e0fa402c805b1f2a092c00380e904323f4c37a866712cd001e06385ab00c23e8402b8315064e009c09880971aca3e541258fbf00864f8c096800700ba01c4137952c80c3015c02184db08d20c5419380270262025c2d5843327c604b403085af019a282c5f1813902ba0d7402c805b223630bc8b690dd1ed204ac8bc415d80b2016c8749123232636e483f919f19ea092c095c6f512cd018602b804309b60c5419380270262025c2d593e3025a016ca7981b7090201c48748061203e41fc3738db880e3015c27084db0afa17d40388631021d010e063804d1f8a460c02194f302b9010e0268057062a0c9c8989183018e3f142d5843327c604b402186a504ea134406691bb17c649cc8e286f50255010e0268057062a44c468d8433064e0c7c27486310faa3b6402190891416197c664415d831640ca09cc04b009a2b3c2d08972825b4b5c063d38b00ae5e7c1c4805727165e7c06384690137027c08293e50b5e516c041809a818f015c9c581052f3e04b49f280c6825b015c9c5979f253611b2087c27912910026004805d1d9a53c489140dd89961ce206bc73f0e9214fc3bc40c9a26a579410b40b7a012412438f9054811b04b4145843f070e1b12044cb4f0a821da203ac8c10f2614fc3d4403181ba3c42011c031036201d405b94cd02ba06b403b808d00aa043c0fe86c70de601f4064808904260bf40c18023099e1cc40388cfb0ffa045a011c1b100ea02dca66815d035a01dc09c81fd0de6008c02a807d033605d461780d704c61c2a0cdc19b1eda1ada0cdd1231c7e065c7d441838dda3db477640c9806206c403a80b7299a0234363802300fa060c10086ff0e1e03240cd8f6317a5066e2ff849b033503260648d04830701f426786b3292d00c603a80312a9e568c0c14031816e06b40ae8077036253340188075011a1b1c0f783c704d25684017849d0f7e12fa018c1ad02ba02dc03b802300aa00a401880cf03ce08e4b394031836206b405b94cd02ba01dc04680750d8e00c40f583c708dd00c605b80230362533403e8031011a080437f870f0337363c23741398d8e2dc2046c1b1016e008ca668cdb011a3f2436381751d5a133c0d880b7299a01f4011815d2e1201540d6810f00ee0234a169057043a18e47f9832903b604e414986c4827328c409c8279147504e65198a35147616e4bfd40d79bae442c89e8ee72bfa45ca05bc08d004606c403e8519016e1e1410040b78822106404681b100aa14cc05b96210abe40f205bc415004601d403e80b6811b06c406b8519011a1dc425540d7804606c403e94cd0eda0802046c02300ea01f420a808d016f31a415e408d804601f40a2803d276a146403e802300ea105425f981717a60dcc36786bd141e1044046805509e2068c0e0812919b226a40618b1b16461b5453286f7111a1f0441a819b15fa05949768b3e80470e4406b86f300460e9c0d88055002602dc03a8fc91ef23bba05bc023074e06c403e80b681af0e4406b81b1299a104420a8023074e01d402a8fc90026) (ReplayFast.packedGroup 6 0x3c70b805700160c847168203028e049400b81b9002a37a47368e67006e1a5a00bc0551c4e385c10181470c1237a40a680171aa200d47398e27024a39b402684092621005e02a8e271c2e049410d80ef00ee01cc2c183f9094a4c4200ac4db08ba2a0c0169636801f015c1d280551c4e051c092800b0002086c12282d104b61eec6a883211c5a080c0078e671c3239cc00a8de900da348a00ac31309c639ea007c057074a000400583211c5a080c12d8d5100aa1eec16982451c4e051c0078de9296e1fbc0928d23068210041fd86f31cfa56bc731400f874a000412d8d51006a01543dd80571c4e051c6148125001606e41908e731c5a0ffc101804d2621002e000821b00ae0e9402a8d750016091416282d104b6097412a8015009225a400b818d0042056c00787bb1b2a17b46a38035042200940db8a0b06360c8c1b08cd701fe0164733840124e21bd43ea8e7280b3497c05383c4804b084401a80491aea40941b08cd7004a399c02c8bff1ce501660ac84d8804b00d45dd95c50f465272010cc29182e3d92007c015002e06341d2805500160b4416289690002095412e825b048a015c6ba815b0f7636542f68021204a080c1b08cd700b2016c7398e67040600d402483ff098a00943cb800e804306dc19196330b460e244564017874a015400582d1058a25a400a800104ba096c12280571aea325c6bb815b006a1eec7138093015a1e8c40d87b10f7a278c750802120aa0164824805d025e005c02d903707fe24cc1f182030b32282c7f4405d992e4e7c02dc4651571016620c81de804301247069040802b0e9402a8f1f0002002c12d8d6301b6317c12e82d1058a091402b8d7512d2056c7028093015a1e8c3f88015036e3cac1018336802b0e9402b80550002002c12e8c5f05a20b144b4815b1b2a096c6b182451e3e036c7028093015a1e8c3d8805900420054019842f0fcd016607a80ff2b4a3a3a00ac055074a015c6ba8f1f0002002c12d8d6301b6091412e8c5f05a20b144b4815b1c0a024c05687a30fe20052010c055074a015c6ba8f1f0002002c12d8d6301b6091412e8c5f05a20b144b4815b1c0a024c05687a30fe2365401486bb002b0cdc10882031f0a168c795400b80020e3c02c8057074a00540108f2b0406012c02a8f1f0016358c06d80351aea016c9888f1f1cc2159c7bf405b802a00041d2839d1eea317c20584031f0a3d9c0c8952880b303ac06780292fcd008692e8000802b000492e8057002a080c1d28055204a0e9402b801504060e3c10890c70002086c02a80eb05b258a402c401580aa0e9402b8d7500020cdc3fa97e700520e74791801500920e3c005821b031a016c16c80cf08261eec2f68e73006a0084730405b80aa034407592ef1cc2159c73c4059998a02848124015871e002c02a83a500ae35d4000801500b203ac02a925d2fce3fa401481b30b4a0cda02cc20324ba3fa200ac055074a325c0008057073a0054108820320aa3fa40db955506462e9c2d1943905f615e200ac055074a35dc3dd90410092015c1b08ea1002a10242019049096240ba00ac0352b91002e02a83a50dfa3ba4000839d18cd000602b83a500aa002c7f180010eb63a82000c05500160e9402b801500ce01ac0008d77192e05dc37e8d95063a0c9418987d520a6412434084e3178d00067f1820901020004057401580b2015c02a83a500163f8c1048081007200541c8839d071e0e243db805b049e35dc37e81251c4e017403095c9018a1eac59989de80c3325c03181431aea02dc0dc8ea080bb03bc02a8c97044627cc82086790ce6036442395c9142e04dc824844300ed016e1c4838f1fc608241bf8747143a289c117805d1fd2016ca3c891d0b6e1f4436c92c10fde22c419b83391066052c2fb405d8c96076c54787e3116650f202dd0551fc608247f4805b28f224743e8859b0fde40dc19b83391aea4e4426d831280b30e74a86400b80ae017410483a50102051c00a839100aa0e2465a83370f6e1fbc3d7805900ce038c06d80d5001601846ca85ed1c0a05dc3648cd680c3305c799400b828e082419b87ed0f360dfc15683210016091c03881b50e06078c14092752521016602b814704120e9404083370fde1f443f6879b0fe600e41bf805525de000402c8321010a049497883f900c201ec7cd81b50396078c2cc85bd26c6088c992807f292901ee0778389020a02642168171085601ecaf295db09a214d203dc5610722015490f800480c335446ee8d8d031206d40e58d6703c657942de947d07fe375202cc057074a018460b86fd00b1018602a8d950bda05dc3048cd680031f44983824f000202b202ec3a500c20e9402a805d00ae0c8418e83251daa01ec7158085982e1bf40c0407b9962051c0c490931f2e579484686091d5205dc6c390910d02123c843405d81aa017437e8e2a80c33c940c681871c56305c7cb405d9fc6036c6c34015802a1bf400a8c1700aa060202ccd63030e359a00ac05900ae005416882cf074a0154030805d024a051c01c8209066e1fd4091807707f21e547748e8c80c3016402b8015048a0e9402a806080b30c8402b8015028e09141d28ed500f601643048ea880f7015c1d28ed5002a051c16982d1059e09141ce814d00ee0fe40058cb100f60cfc37983130372140495f85de80f71fdc4118cb10626)) (q (ReplayFast.packedGroup 6 0x198401a4085810a01320f7c4ed00990086010804c83d7195402641e7890e01320f1c21f0099007600e804c83bf1a6c02641d5858e01320e8c661082d072e5e5804c8057198401541c9ae6a01320dec377009906ee3308706836f284c02641b5a66a01320d9c2c10099066e23a804c83271e3402641918cc2064a0c5c6930099062633081ba830f08d402641839bde0132006c661001905ee438804c82e3245c02641618cc20bda0aecf590099055e838804c829b59940264149a07601320a0c277009904ee3308d0882735e34026413791ca013209ad6f5009904be330964a825b599c026412bac920132093c6612b5d049633093b282374c040264115a6da0132088d31f0099043e2ea804c8217174c02641038efe013207ec651009903be31a804c81d319842f440e18cc2177a06dc78300990366330863c81af1a0c02640d58d0e0132069c6bf03ad03462b085831aa6145c281801301c2034c6de814101a2050406740d38026354c25883131bf604ec6fc81770102377c6d680310206301a068cdfb28b6170464c40cf81c20c02057c021015d031e06380cf02de1c0454e820b1515033e3ba8a9f155a4fa454640c78ed62a8c54893e9156102de2a08756815f1e0cb9e40ab8ede2a6c54993771511029e8218f77031e4642048cb7701220432050c77915ee2b749f48b04813305cc28e4097870a16a2049c2e10689022e1c283b2810b144c276407f898e035a03dc62107b501e635f839480e712841f940718e5a0e2a036c10b04d5019e21a836680c7107c325874b115e4ad429386990d2a1162030c543080d017e152813480b7191c2c4404d809a15240368115009b01c402d8061009a018c02f854100ce2d4a02fc06300bd019e3b9808080c7286c030804d00ce1504031406780c2059402d804d06d22274904922f2ade0d942fc837f0ece586c5cb405b80e2286c026806706b20184a16805b161215040398b1315c65e5c9fe889d2f7229e2039c061009a019c0b293e91625019e033944100e601e4375804d00c21504c04838d0aa22c2203cc04d00c201cc2a08a1b16a501ce038811500bf019c1c88767003e2d4c59180732c36017a039c061009a0f349e78b5880e350b4036cb2700cf0134030806725ae058c07c805316461b4ca078543285a2b8c1c493e525ae059ca2682410066181462c406780ce50b45684067a85a01840268359104a30dc0b2943f00b62c248f7854309662b8a030c061243e019a030c06100cf50b457e4061a4020184031d42d16110186a1697f700c201345938a792e124264325943d15a2058c2c888af0d0a28d4292869126f64f6c5714061809a2c9cb84909915a2058c01a838524b228d202fcba5022a2cfa02ec3bb0002080202dcad106f228d202cc7850192017a02bc389066500d61c782c5006a022a026d42d0ef500d60ba82f6804b1b4c20e402180420094207805900ad008602a8025081e13b40268001006a008416982cd00b60eac96b8081022e1d0c139405b800208043c1867d00aa015c0268025006a103c16982cd05ae0604ad1825709c6106c93596210c6d015e02680550236015c0a6817e80af046c16a82d700ae01e40268001059a01548d8817a80af009402a8b5a809b009414f82cd05ae01342ab805709c619444cb8d37119e513426a4057804a103c14f805700b30fa417a4057804a015408d812306560582026c025053e5e4c113811a806b1dc432740258002008401a96f50bae0b4c16682d700aa009401b804d2bba104c02b855f02da19444d686a31502090c0de966c80af3a1c3a1835e809b015401a80012dea175c84c855f01e100deaed8900804b0b54000802500de576c96b403580aa5bd42768004804b0b5416b83ab09de162ca26402185a60b5401083ab024e0b92010c0010686080200bd3092ade29c200ac96506d608b4395400f9c7a3cf40c69002801714342a9857e80030154042800b0642015c1d2839d00aa0494007801700420c740dc925b00020414af2845d08dd00060058001004a58dc00a802d2b9a11ba012c00100aa096c0bd402180ae01541d2802100160c84092800f002e414c005832500ae01540008321074a3fa410180251f265c04750831309be0604488825b26510096005831d00ae015419083a51fd2080c1c88025020a41240a5904f000a18240988ea109ba05dc25a87bb1aee123c817402580160c941c4805700aa000419083a51fd2080c10d86091d420c4c26f854d122224fa010c05500020e74010811118ce0612010c00f0312035402b814700aa0e940058321024a005c01280211dca3f3c8f08313029a03f418e84e309ba05dc8de8dd523be12d44b091ac804b01541d2805700160c84092800f002e080c7cd8eab218a0414189814d063a138c26e8177216e42f46c6895f096a36bc6774021801e03541d281250042015c0a38001074a0e74a1c80250352159477540258f921f2c3f895b5067e0cf476b86f31de254a416995ae8043003c0c48057028e01541d2800b0642049400b80211faa05dc6ee91e513ce475a010c00b064a0e240a6800104360154ae089112652075412d80291902194a00bc7310e5e325c662814701aa06241018c751a9204140b895e5013234e46028017006a311418984e31a8634842b28bf6802f01b487e400f80aa0e940008e271852) (q (ReplayFast.packedGroup 6 0x29c406993c70a6e026c53985fd115e489c95a88b10ea222cc6bd8a29070608bc325890f122603b441281652856025c39b849505ba0b7c2118421003607243f6880d03ba2b84377865704fa0ad415b813b07c201ac27b85c92492181a09dc4930da64b8c26684f7247d04c629b809b14e6031c6bd8a29121e244c07693cb03920774570409b8a6e026c0b280c7070a496407681b1071e3154a168a2903ae504406d816f15bd026e29b838501da031c04d86432f7a164445988b1108a20cc40480c70c3e0e3c07681b1026211341a197ab055a0b141818a4b0b7e291a098c61f071e034c51481d72e0a5c1c570409ba402026c56d4101a85a2b6a076c537070a040406380ed14e206f430f97bd115e1494a16845b0e72487c12c4101818e0404a168add03ae2b84a3388b31162219c3fd8833026213ec56f862521fe220c9ca833b274a0c243f74131a85a040457081d728ce22c441982c315bd0406a1680ed14e214dc56e80c7093e0402076d42d018e116c0764101898e022c56d40ed818e14dc36d8753115e0d8c51481010d8e1b943a684c301f21a2456d872f0c1e0bb49c582db02c6000c33f868501da29ca080c0c70db61d4c07c88b1106650b40eb80d325ea1a242db8adb18b605a40b681f721fe2b7a07cd42d15b9035e01080fd029903269008ada818f50b439f40bd8da613d4b9188b1116a20cc42e86f70df60cd4100805d0002068c00986670ae102c63c0834f00b9026e06d85cc81071c5c1d0871c80e72d5c7da81951e9d01be7d88f49032a453a02bc3130385013630a8237046618fa020c91f12261ecc105894880674b5c3988057289a4a6c302861700661e24195806e8067015c242838900e601349f285491fda06c4064816702d600cca26860525360ba49e4800d076e0ec41a580b10ae6020c2bc95d3078205440204083866a059c0b593e505d21cc4a0295a308ce02f40c286c50b8a153c1e5868114621b4420e807908a501ce0b3970900ae12141c4800d0202026c021802100e605cc0d58083075a157c76690e92bf6448a039c10100ae059c1c4816b27ca00cc17493c92e121cc403980b18012051a039c0730abd026ea26860500ae0e24398809b01760edc0ad91348137015c242838904020d3417493c902ce05acb8481012c76020c2af80b0811b080401081cb076d01be1c48329042a01ba043c02101b60ee202bc10501f2015c0a78c69010715240b98fed02ea01541c4800d02d606b4a2693e500661c6c3628a31010614141e884b8810715241c482e91fda0034080830500ee0dd40f881db03ae28ec51985bb2ff5015ea31810507120ba47f6873102d651349f2929b0136185c01986f100ae138c47e84710d02017ead1818480af0e24231400d8e620dfca31808d1fda0ba49f292d7289a4a6c120800d0a3e121443c86e5069e041404d8057026209d402f8704801b513412092d706fe4f94174808d001a518c08087310106021c0a3970902ce157c01980738de201cc47e4087818e0dfc9f2944d04824b5c08280330782021a063c37f28c602347f692d701364f94082944d0482176a04dc13b3022026a043d44d0106021caeb409b80420ec2043c37f27ca513412092d7020a00cc04186172536003408097090abe0fbc2384083a89a181494d92d706fe0234006946302021cc435a939b07620584043808301ae031c082809b062a09b4b1c8bc4818f5134a318731011a00341bf810125ae4f94120861705d2031c233970902ce157c01986f104ea0f24039c61100e5032633b9637076102362a48fed01924b5c0ba94632a9e0ba41d68055001a0dfc08097090356059c0f2823500860dd4aaa81b708c60234aa28210846b07940d592d706fe1214231945a83cb5c24080800d06fe4f94a26824125ae059c019855f035a518c1f788ce81930034a31810101920cc4a269709035a157c18283e9119d0326a31837f066201f49f2816b035a58ec05882e925ae0c64182816718d20a341f38032801b06c4006857d01920dfc006814728c60022064c37f001a079407840c786fe002202bd7af0761003602b800c80e71bc403988c6801b0dfc9f2816b25ae059c019944d0192036c3c09463018e07dc1f8800d119d031e0d8837f28c6032406d87811fda0ba496b813b046a0cd4080970927ca059c0b1816b0ae6231c35086d11e2a030406381510c8a0e1c1e5841d2cf201e4a95848d137508d61bf93e528c635b41d8413bb022516c09d83b0819306c4a31837f25ae5cf4aee80c90b05089e33380128447034c39d422182460be210fcb470a6e08ec59e421d9e723e9c0ca843a843752343a341b38d821be2087c1b10365042e087810b00ed072e1d481ca8433146c295421781a61ce2089cc1d0225084e1f283ec83771bfc0dd85fe828f051c1af42099aaa199c7174027804e3e2c8024147928e3ef20a1c6bf0f4104f6bf58ce90411009e0a3813d004e050c6488f1b03723a72108d1991cea06647bd4209aa8e3c3a07dc75f010103de07b84c50ac603ea0c6cd4f0412063472f84471cd508263548f6e84071e040d8800a83ff18ec05f8ce683fb1b1c1cc41e9871e08f20dfc1bf2cde07a4065807683e7130422b80a51859000e24c8002832708c47c382a3284904e66b09555032502be01080fd01b604e2026c0af009901663308058806b) (ReplayFast.packedGroup 6 0x14ec333802e807711fc0d897b501c22d5c29d8bc10b5a170c2df84af01f22eba01bd42d002e15743968009003e02043ac81ab120611fc09f9545007a156c02a81ad0362119c69a97b503da038403b841b07aa01fc130402f9c8e4534230819728b63eba016c45501b1005e004813314050026a1697f7002e00243a6809b048a086a00bc017007e107200bc4e52dee002435f8017034601540168aed15ee523401d402d8de600bc2a2802c805f187c10b88a710ba15bc23e802dad5a006a00bc4e50cb65bdc00483970e5a00bc01b86f30c3e0e5c396801715d61aac09d40178a82059410b889d241200b400b40378de6196c30f80370a82085c452889d114e1f7c422920910ba0f0c2a083970d7e187c1228953129e017c00d801708fa0e4c264844b012a15bc322807b015a129c3d185cb00c9017e32d872d005900de1cb872d16761aac016801a805f00b414c801a805b02fc31d86530d760602004d6f7072e011402f803f03ae00dc27a800900d2019caa2802f005a04241eb83570ff101a60348067872e011402f803f03ae13d400483132fee5084033804f820a5bfa004c397007a002408b877327390026004803f03ad00261c8942100da00241d68037072e011401e872d0dd60704196814507ae183425d82eb0ff2023c027400980da0e5c022803d042600241eb855b0ff101b601e8069021a084c04f83970ac21bac004855b2d2221841d5834b00d900261cd800880db01a401e810d04261d1c1cb855b03b25e743f2846701fe01b40534069872e50843d08397008a06c408b876d03ae13d436b83a7075a0154394874d013600f4375874700e21fe424986f91c1201a41ad824921c901c62158f9d065a0ca435c955517b605d43f24045808a1d52036c3970ff2045c01b86f30a825e6c2c9812503a212bc1444067872e1dcc08b803d072205fc189809080bf0e5c0334037872e025c02f8045006e019e272811680bf0e5cbfb87f90dd2017c9a5811680bf006c1cb80970d7e600c44e9209114a211452193190d3e2b3a01bc037114e217400d80970a8a11f445b404594560de4563403780364fcc04b4035806a001c01b83fd0ac6118201bd14f1e9206647244035a85a01540d681ab0abe10741cb8035006e011408b8d1300be01644d488eb12dd017e0c88ff301c101661cb80ab012e0e0410f4045a85a07fc00d8299012d00de02a827a806b001c0b992ab0659009e2af875f072e27ac09e8163285a009c08b8bad014202fc4f583970ca603cc05280710036150c04b4027800e157c3af8044800f00f40078035000e15cc2af40078046001c01a8027074200dca6180011c7208345f680590c1202ca01bc023006d009e0a395db04ad001e011800702a6576c1d7802701e1001e01a800f004600f4003800101d600cc0e6939b2f3a15ac16480ff0086061428985171c69001e01a800f004600f400387130742010c01981cd0a26027c32980e7060900ee9ba801a804f0e3cad1400780460ec40038bd500b2055414e805e800f008c1d88027006a00f400386ed200a0f7479f870f00b2010c75c8561019d001e0118f6b000e00d401e820d00da010c2b080670aea412c05184b1205600ec2208dd8814757ec74e406d806a008c379870f016a3de402c8eec80cf083400380350046301c3e2879b00ce05642588059030202d44c595a301ce0dbc137829d014642cc6f9908480cf301c3e387af00ce3d343648ec480cf332c033405982ee12c402c4067841a001c76f8eed06de1c3c7698127030a3a94ad1824904de047a02cc45502b500d601a802300b2019caed83110b2d019e036805902be00d401180bb00021604033406d869e0162033c00f007a19c411f4035804600dc007803d0abe008c28a85170a260164033806d1bda00d40008e35044a0342036c5150a26019c28b8539025e0342033c12f02a100d60be84b1029d003e01a92010046003c38781af00b9003e01a800f0ad6008c33a838f001d0166011805c801f00f4900909902da05a439780350d8e133c24c86f30046016498e81bb061a01b40fb80c900020c6c71b800f096205dc03382ef08ce280424189570036258c3178d070319003e2ac84bf030a0f4cad1801b001e122c19f87f10f923db47408de508fa06a202cc34f006b4804011803d0552010c84c95db006a4e6c02c8001002603a474a8d4681d348045e7841901d100d601e9201213205b40b4804300460174a16803d00862f3c154802302be148426c8035082a153c285965a801f003c1048d6a82b736fc00d414f88aa053a00ac01505b60cbc3a396890f5505466a38e610656089a0a7cdad003505363d088250e9104eea46801a82631c24412854a821f43cc9c440c1818204742d3410190f65da42b197ca81f305942a083b506d103b661b982e81931b9430782eb0cea0ca42b594fa818f1e0402e409b812e50b43ae4097afee0e4400d96f709ca025c04d862d0e91026e00f841d119618b43aa40978c5a1de200dc01b012e1d8404d862d0e7d026e04b801b2dee1d8204bc0970362026c2aa810e812f025c04dc01b1819025e0198537012e026c09a8a7101f2187c0b2854108e655bc427942d114e29cc91a8216813714dc04b81b501f211cca16977714e5025ebfb810080d7040c06b401b806650b4076880901da032406381d70262)))) (q (q (ReplayFast.packedGroup 6 0x12435f856101a201dc059920100d2150c9ba83cf00ce4f2c03240778d7e5fc445287df10ce01c4116804f2cb2094c900824b0122527c0b2866300c100a6019838f009200a4038402b8b6e531c0754029800a005c019841d071e012406980d1187a10e4037802b014e1b5c11697f1113a48244518833114a219c39180bb016a024402781650b6a125401485c32cb25abc0e3953505be1084202880a809350ec0248cb4802f005c03ad42d00ed005e00b841c809349741a8402ba402001200bc005240250b401585bf00860e144f888b50f8622bc91392b5002e01d4412816500921d1c3da837d0e8a2004b8287ab28561ffc16e82df084214ba024c049008e068203ac02b0b861c22015c075291a006c021838513e222cc42286212ed211ec18180e5285a190c03c889107ee0aac0154075a85a005c3a34043a85a00cc3d04031a0361bd47ff402f8b9606c42b082b70cce167480c401780660014311801706fe0e141c385ef2e4a22cc4228303055a193400b8033070a1e82015c7b30f6a285a00bc005006650b44f888b30c8648040a689370df1001600b8427243a00cc01780050aae003c0158031285a01dc2a080908063010c78a942d00ea0e143248825115e00d4018879280eb01d45a585410f4d01d6321870d12f6040409840439e2a50b43fc81d701a21504018897b0202152a018c38511a61be2015d42d005e00142ab800f00561fe40eb80d101165c9403c864313b625ec2a5871911b222ca002c017005e001c05193db000a5c24021800f285a2f7429486bd0056075c02280bd01a1005e007801b08fa00bc02180170062475200bc043002e003c00d847d23aa00bc05184311f3a001c007801b08fa010c2a2809b0c860bfc8e78f7500ea026407440758796003c00d847d0086226c77191b9098a027492a85c6802f00bc03a80170063155c0184075801e006c23e804323a900c600d800f0a8a14fc06f80752e4a22cc4229523148616dca258786805f010c00780f3005e010c8f2807d1bba10e407881ab00aa05cc0408013006209343d187b101c2516c7ed40e1a91a010c90f942d0e2210cc07084af23d100be0178043285a10cc070866f23d100be021881323ca003c00391e1006650b407a801b00ea13d401740f5801e5234015804509ea075a079c01b08fa475a03ec07d008603c6813800e80fb010c02a817502f2004c7ea8eef00fa151c8a2407d801e01f435840c1aeb65c7a020c6c70181002600480408057002401540eb801259e2021c009008503a6004909881130024044409980120262073c0091855038e0048428800b002400240df801210fa06cc00926f1034600487b6819f00244e640c98012272a05dc009129102d600489448167002447340ad80122902055c0091689029e0048af4814b00245b440a38012157a050c00914fd027e0048b4e812f00244b94095801225c2048c0091605023e0048aa280ff00245ca407780121d72039c009164101c60048ad680df002451d406d801229b2035c009144901a60048a5a80cf00245284065801229a202fc00911d1016e0048b5e80b300245da404f80122c6201ec009071e058201bc8b310ce03f42138136801f003c01b40178012001c002400f801e50b43bc400f807a005c007942d15ee0e3c027803d15ee0d6408b8824802f00245f3400f801e00f402c801b285a2bdc53a84c7083e192c117801680b350b40048359291a179a027d3fd0256082c00d403d801200f401b8359009e06f4a168117001e2c2c3608021243e2c3c3bc8aed0bce009402d862504462c1c451883303d1013e004803d006e50b4587877903f628ba01ed42d007a1de201fc38f025500f601e806b00122c3c90f8aed0db600dc0078b0b070a4264a33816d02d222c4419803f09e217dc16185b703ee2c1a01fc009243e42640b48499007a0014346954502ea4aaca6983df02e2097a01ec009006e003c01d8b0b27b6129400d8779161e249406f8385074500ee90f80038012000a01bc033285a2b2a007d42d1609000e0078002806b14941b18612805f151429f878a805b151444f93f280530594904922f0a5e009e34e941e803f008408a40198c5615144e04009801204d200bc72305e100260048081302a15741cb8009002e00f43b9875f0ab60064189804f003e60542ae80170ebe08a200fc009007a005cc0a855d072e1dcc3af855b00320c4cbcf817e8033009c68f84672f3a03d407f882f0032007c7878e831e8e3d2407185690225007e0c78e97201e403480880f7202500667a2914d229e452c75f829b08123b2a00bc009002e03ec00b803d003e156c20e800908fe01541cb8081285a00bc01a846700522224016979d02ea05cc00c879d04c21cd4337916722de3d3c8ae80e50ac6074a016c21d00de1bd40394029806a00a4066801708ce00f400f805501c207440fa854f023a12e2014c017006a119c017942d0012007c040803d083a196c23f80550e5a553cad1963b1256087403780290dea01cc2d881d1005900d601780170012007c04087590aba156c23f81b1006900bea1680170012007c04087590aba00f42ad841d0cb611fc02a81ad035606c41cb872d28b6240caa286bd027e00641838037007600fc2db84f901c207444678997005e330c13286630cca006c04b88472292129c02c403f96ae) (ReplayFast.packedGroup 6 0x5dac420942d041e002497840358082487c002942d0d8e141c24b84bb096e048c08e83d5020e004400a8033005e1fe4bde865d115e00d428d4041a43e0014371865f0092014c3638507092e12ec25b812307aa06fc02080b91a621b7a029c0110016006c2a2858d108a548c2db80050d8e141c9394049800a00cc16482c505960124026c5110d8e125c25d93b10442250a024c015000a0d4c1d587f9010100be1c3802e8023004400a8027a85a1d22008c0490066005490f80110c3a1c22008c057243e009cbde88b3108a005432180650cd60ab403380110e4e02fc31d878f009a339a008c0670c86009cbde88b3108a0194335806100ae487c21c805309861fec0258015000a09143a489f705721eb4008878707ea22642ec82e501960482008c22d28fa222cb7483bf29d2206440f84250fb600440f04067804e5ef4459884500ca015c90f84270ff6012c00a800528961e1ca3e888b07b2076ca4687270e9227dc36787ad2f46197c712850f08da032c26b809280cb487c00a85b728961e1c2dc870880c3009c025800503fa0c2a02bc0050096002c01397bd1166211400d81fd2a45014e00a921f0f21009e0068385002a1e4401387a50f9a1e82013c00b098600140068015070a009c3c8404b869e0012024c00b00570014013c5610005005601980270056011c007808b002a14fc00d4047836202c40024015800a1b1c00a85b724e600c62838006802b50b41c297bd115e489c45987e3011652342e887c30ac2059400286e5069e009c29184271e2a0c2c2b3819d033e04a406180152d8658741c780a309a60622015d42d0f41002e002800f03621e0400580050f02001c9ce402984060012013c029006600141c3826f1012009c007402980521b64019942d0056011c00380490062003a024c3170009011e01580290db250b401980050062003c0d884ac805700a436c942d0066148c01580310aa6003a018cc37043100ae05181b1000a001c05187810b0500a6105801b000a00cc1a786e500522b3c4ef838f03f247ac32c92e107e2073c0f980a88053001461b800f0362031a013d42d0a82515c05b801b115e5234292972b279e554428d8d7b1461005e03782b30141001620e8027002e00ac02393fd0036082c018861f000a01241c28029116622c44228833285a06c41c797052e0e480457d4049858a00cc0d8838f2e0a5c340c9969b159d011ea168027083a1b4c018802b0c86005c30f9725116622c44228833008e16441c2804b117e230c30c866906060a542fb80e51431011e0188017000a009c015841d2e4a22c441988b3108a187c019826f036217bc1c78303259a0a52018c053002d00ae00b8053002e009c0238387005200ac156861f1166211418186430cda1f8c14188b11066001400081b10ac2012420e86d300965424032844f0d96408c4328030809350b400b861f008e00ac1568027070e00a445988450066075cb439509060616dc32187e300ae04645664047804e005c0178029115e1494bf8972b0066005c4ef8047285a2cca023c027005e00a44598643285a52340eb801b2ca6275a017c00d070a277a015c0270c86005c30f8005070e00a445988b1115e1f8c42288330a4a5cac20e86d3009200ac7f6948d0036082cb2980610b9e19b42db8065008e00ba030c0170c3e009c1c380291166211445785252e5610740258643009200aca46801b2ca6082c7f687e3000a019402380608097190c15585cb1121011e0258047050a08bc900895880cb50b44944061802e009c1c38029115e1494b9580490056523400d847b087a1104459884500f63fb4bf8841d0da622c4419861f000a06c42b0859d00c21e5c40280650cce224450b83f680cb009c00b861f000a06c463d80c106f501861c380650cce0182032c89102960fda030c6d3070e3e8cb438ff118f616dc44d80c12d962b3a024c027002e0e1c014841d0da622c441988b3108a1f8c3ee86430c3e00140d8856104a20acc43490d313ee0a0c3368205018a16dc2e4844f1fde31fc4318feb2b922e641a38e9303723c2a017c2b5056e15842e486670b3a15d4024802f03620e84920404983621422015c033002e009c1c38029083a22cc42287e30c8600ac2db85bf009250b402bca27146611449424049a85a0db2015c3870c3e0c0cbb4889107ee0adc15a814b081250b446188bf2b9100a6bde8027883a50b400b86bf005200cc002802b01a25fc445288450092006c900809126ea009c05689df08ee02aa013c41f0a865fc444e922f114a05948fb8291004e01ac2f997588093001400b8029005600cc35f80d12fe2229443381b1009e545c1e58c3d08aa568c00384b90b26015a015c13b0052005c0028439005601cc024806124024f2c07140618d7e191403040498d7e00cc90093cb009100ae0148033002e187c39180050b0e19042df802b00ca277c0338895111e211429296870cd2085c138980080cf1afc0d896b3066a111402e40658142190435f8061845e0184900809080c30594030402b8b7e19042c380290066005c30f8723000a167c42b928b0a8621fc334843d240217ec04f822f011d00a600b800503620e3c20e86bf00525c1416281930762076c19a8343274201ca014c017000a1074014802b0035009e0b280271421012604f9375015500ae1c780330056)) (q (ReplayFast.packedGroup 6 0x4002800f0012040c0128017285a13d400a8753116220cc00985b703661bda009c0010026003c0048103004a00543a988af256a0014a1680210292006c98c8749001a03a40b4816d03ee001400b942d001e009c002942d0e89004e000800f001a00240818025002a1d4c4588833000a005ca1680330042050c97a85b70292006c00980e902d205b40fb8acf097a152a00ac005001e005ca1680330fd20e140a18015116220cc97a83490a9500560008385006600143f4837f01fa0084948801f159e0a84b1c818b019603341f88305039d0016000800f0012040c0128017285a00cc01080d3000a1a2400a875325220dfc1c2802f159e5f8cb8281e927161fe40114015800250b4004810301a6005c010800f116222bc419852525ea4fcc00a4005800250b4004810301a6003c0068025002e00cc002802f0ea622bc29293f30036004402288a0800b0004a1680090206034c0128017006600841c78005004607a409584cb1142552444e864720a10016a168033001a00140224027897a1be2011c0010012040c012942d111e223429291f5277a088a00fc0010012040c012803325221d3c567864b03f2277a00ac5b70292006a008c00101de0052006d21f000f005c00f8011001a001c369800f070a1d4c4578525285a1d2435f874126f604ec5164011801a00cc015400d800e007c007808b0086000400380170d7e007c369800f091220cc006808b00660084011943d01da07a44ef400d800e007c007808b002e010c0088163000a00bca2b800c804722bc29280dc800f50b4000800f004614fc00d948d0a82005c00f80330012040c01087a10e8e0e140d986f9000e18a401b4023801e008c02080268047009c00f8033285a2b243fc860b15f1007e073801f006650b4038401f80ea003c2a0803301f250b4068800501425ee444e9797009d005e000800902061072002d42d000900560008021017e339c0c340138f223fdc3d240118da61afc2a0940e80171afc14a912d111e17aca9c40098002002c0108009001e03f408a801b0a8a00440d181ab035a00cc0098015002e007c072847901aa060c2db810b14624c5464282e30072081c1e5889d114e47d442e856d09e2008c036805f09f64bf2011c0ed25220bfc52a401f8a8a00b42b78a3d00da216c42c83850a4a47d49bd868b0ea5005e000812c802b00242758001002a004401981ad0356068c0048021022a006c315800f0a8a002c4ef8017005e0a5c20e40178002004c15782b10a8a029404b809527e600b445188a708f220cc42e80d50ada042c02d84fb159e57249ca4015800200240078021022a006c2a284eb00020084009803301aa16dc0408249262a173456640118022257c00740118002017401083b70016055c0af852101aa537c18792be8017000401080d52836141c011871500b9002600081bd285a00240058748801b0bcc00d400b801a003c005801b0022000403a85d1109e4c6429f803313be018c06b87188023000403a85d1109e30c498c8c610d2a1a3c414802104de00cc3cf87990f4e004c0408007057e22c44198011066a0712008c0010042004c13782950df616dc27d81110be2186c225400d8002002ca16802100ea0dfc006802f040202341a581d502f6004c09c87d9291e256a005c001003d002690f8001037a0004b84802100ea003c0128c5b285a058c3aa81d70f420e143a988b1115e20cc91380090e8e32cc34892f50b6e0352004c00101ad001e03a92910ea650f4a3387770db61f3a002c001007d000e0de80018006000403a4003800e0004a168011008e003c2a0800901ba227490488a50fc6002c3228003000a005c037804f255208ac2db85b900e61b84af586572896076ca0180a704fe065cab740118d86013a005c001000650b40504007800a001c3c08001285a024401d8004800f0014018941b0009000e00a800f00660024000942d01a20044003800b000a236c00180a2802b00cc0048001285a0344002878101010046014800b000a012c01e82cb05920132005c00b00660024000942d01a206c4007847f000a1b1c4a18507092e16dc25b83cb18a628c402d83bd243e0162005c03300120004a1680d10362003c23f8055000a008c00180a321ba446c8b6800b011245ca005c20d029606c400780090002001437980f900fe01a406780c909e60aec9384009800a0d3c3728809001e010400493fd058a08c41c782a70036120423e800b11e20b84a1d810f0c06349c340400b80120b14b82800100150026004921f285a0042004d42d00120004053400b80e6002c0274011800a20240078033000201c405084730121002e0028809001e010425185b900365de498a40098012010400540098022187c0238739113a4824a46801b09860014007800327060022008c6c3285a0004027400981ce0006002800b002200d402080010db65c8c3e988b30d7a2114a468051003500060048001002a2f22020c545027500d60048011002a190ca168033006a16445164035802a0024015d42d15910026005802b00030024000837f000a1b8c00597bd1166211490f86c70a0e020c2db952300365ab4a16800b002a0014019941b0ff20e9c87b40098986487c02080350016006c23e80110a8a187c32180050de600bca3a858d19720c2c0d281a70fbe211420684ff0892) (q (ReplayFast.packedGroup 3 0x24a1680050002000c06981d7240202bc0f1857b0b06024400d85b7014e13c49b386d7109620ccb8e805c8013001400680072e6e000c0078005000e0034000800903360e3c1a581df003a05742c140098f560034002800f000e000403a864b00121c940e4811b06e21d1c30d87550df21b6c2c289fe80130014004801b083e48043a4400f83620012006c0010041002600080af0009001e00080db000b0034a168005014e000400b86d7001e13d40038c5b02da05a40028075285a00240818011003600642db81f701b10046000800500ea50b40198021002205240a080d10b6e0f2c629804e800b0014006942d0eaa) (ReplayFast.packedGroup 2 0x780050002002c043837f001a003c0038005285a0004004801101aa16dc00181ef01a6075c01284f12dbd002e007800d000a001c00080850016079c00d400b801a00440008005001e001c004942d0006075c900862b0da6021419a80d50b0616dc27885171382002c0f580330a861fe2008c00f000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34476 : (runProg 6 (evenMask 217) (s34476,get4 s34476 0) p34476).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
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
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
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
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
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
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h26 h47 h64 h78 h91 h94 h96 h103 h104 h106 h110 h114
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34476 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3598,Z7437,(R u1 Z4 1)⟩,⟨(R u4 Z976 4),Z4698,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1828 4),Z6022,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2739 117),(R Z6914 u47 47),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z167 68),Z3829,Z7537,(R u68 Z167 68)⟩,⟨Z1153,Z5231,Z1153,Z1153⟩,⟨Z2047,Z6306,Z2047,Z2047⟩,⟨Z2907,Z7042,Z2907,Z2907⟩⟩,⟨⟨(R u65 Z421 65),Z4238,(R Z7676 u104 104),(R u65 Z421 65)⟩,⟨(R Z1337 u94 94),(R Z5395 u26 26),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2268 u42 42),(R (R Z6568 u64 64) u94 94),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3086,(R Z7185 u47 47),Z3086,Z3086⟩⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),(R Z4490 u114 114),(R Z7773 u47 47),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨(R u15 Z1567 15),(R Z5695 u114 114),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R (R Z2504 u104 104) u110 110),Z6801,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨(R u96 Z3309 96),(R Z7290 u47 47),(R u96 Z3309 96),(R u96 Z3309 96)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3651,Z7459,(R u65 Z24 65)⟩,⟨(R u68 Z1013 68),Z5069,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1888 53),(R Z6086 u110 110),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2756 53),(R Z6942 u110 110),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3875,Z7586,(R u65 Z213 65)⟩,⟨Z1176,Z5290,Z1176,Z1176⟩,⟨(R u121 Z2123 121),Z6370,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2930 121),(R Z7081 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4285 u26 26),(R Z7701 u110 110),(R u78 Z478 78)⟩,⟨(R u91 Z1384 91),(R Z5411 u26 26),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2293,(R Z6652 u64 64),Z2293,Z2293⟩,⟨Z3104,(R Z7212 u47 47),Z3104,Z3104⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R Z4600 u114 114),(R (R Z7795 u47 47) u64 64),(R (R u15 Z731 15) u47 47)⟩,⟨(R u96 Z1639 96),Z5810,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨Z2639,Z6831,Z2639,Z2639⟩,⟨Z3373,(R Z7340 u47 47),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3729,(R (R Z7478 u64 64) u104 104),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1069 117),Z5114,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1935,Z6162,Z1935,Z1935⟩,⟨(R u53 Z2807 53),Z6990,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z277,(R Z4126 u26 26),(R (R Z7627 u47 47) u110 110),Z277⟩,⟨(R Z1207 u32 32),Z5311,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R u106 Z2188 106) u110 110),Z6442,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u57 Z2948 57),(R Z7132 u94 94),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4307 u26 26),(R (R Z7729 u64 64) u110 110),(R u4 Z557 4)⟩,⟨(R (R Z1420 u26 26) u32 32),Z5556,(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨Z2351,(R (R Z6698 u64 64) u110 110),Z2351,Z2351⟩,⟨Z3183,Z7246,Z3183,Z3183⟩⟩,⟨⟨(R u65 Z854 65),Z4634,(R Z7828 u110 110),(R u65 Z854 65)⟩,⟨(R u65 Z1689 65),(R Z5838 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2673,Z6861,Z2673,Z2673⟩,⟨Z3460,Z7368,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3775,(R Z7509 u47 47),(R u4 Z150 4)⟩,⟨Z1121,Z5177,Z1121,Z1121⟩,⟨(R u103 Z2016 103),Z6234,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2859,Z7014,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z351 4),Z4178,(R (R Z7651 u64 64) u94 94),(R u4 Z351 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5358 u26 26),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2230,(R Z6510 u104 104),Z2230,Z2230⟩,⟨(R u121 Z3027 121),(R Z7161 u104 104),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z595,(R Z4400 u114 114),(R (R Z7754 u94 94) u104 104),Z595⟩,⟨Z1453,Z5577,Z1453,Z1453⟩,⟨Z2454,(R Z6761 u47 47),Z2454,Z2454⟩,⟨Z3258,Z7265,Z3258,Z3258⟩⟩,⟨⟨(R Z938 u27 27),Z4671,(R (R Z7847 u47 47) u64 64),(R Z938 u27 27)⟩,⟨(R Z1788 u39 39),Z5866,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2714 u114 114),Z6884,(R Z2714 u114 114),(R Z2714 u114 114)⟩,⟨Z3539,Z7409,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3620,(R Z7443 u64 64),(R u1 Z9 1)⟩,⟨(R u4 Z984 4),Z4708,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1836 4),Z6034,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2743 117),Z6920,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z171 68),Z3837,(R Z7549 u47 47),(R u68 Z171 68)⟩,⟨Z1157,Z5251,Z1157,Z1157⟩,⟨(R Z2053 u39 39),(R Z6326 u104 104),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R Z2911 u104 104),Z7048,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u65 Z428 65),Z4248,(R Z7681 u64 64),(R u65 Z428 65)⟩,⟨(R u91 Z1368 91),(R Z5399 u26 26),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u106 Z2272 106),Z6602,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3092,Z7189,Z3092,Z3092⟩⟩,⟨⟨(R u15 Z707 15),Z4496,(R (R Z7783 u104 104) u110 110),(R u15 Z707 15)⟩,⟨(R u96 (R u91 Z1580 91) 96),Z5701,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6814 u110 110),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3327,Z7298,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3677,(R Z7464 u110 110),(R u65 Z29 65)⟩,⟨Z1023,(R Z5076 u26 26),Z1023,Z1023⟩,⟨(R u117 Z1903 117),(R Z6100 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2760 53),Z6957,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z225,Z3879,(R Z7595 u94 94),Z225⟩,⟨Z1180,(R Z5298 u114 114),Z1180,Z1180⟩,⟨(R u106 Z2164 106),(R Z6386 u110 110),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2935 121),(R Z7094 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z493,(R (R Z4289 u26 26) u114 114),(R Z7706 u104 104),Z493⟩,⟨(R u91 Z1388 91),(R Z5415 u26 26),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2318 u47 47),(R (R Z6662 u47 47) u104 104),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7224 u47 47),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4607,(R (R Z7805 u47 47) u104 104),(R (R Z784 u14 14) u32 32)⟩,⟨(R u96 Z1649 96),(R Z5817 u114 114),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2658,(R Z6838 u64 64),Z2658,Z2658⟩,⟨Z3380,(R Z7350 u47 47),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3735,(R Z7482 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1087,Z5134,Z1087,Z1087⟩,⟨Z1946,Z6174,Z1946,Z1946⟩,⟨(R u53 Z2819 53),(R Z6996 u94 94),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z304 u39 39),Z4154,(R Z7633 u94 94),(R Z304 u39 39)⟩,⟨(R u96 Z1213 96),(R Z5332 u26 26),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R Z2212 u47 47),(R Z6454 u94 94),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2976 121),(R (R Z7136 u64 64) u94 94),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4311 u26 26),(R Z7733 u94 94),(R u4 Z564 4)⟩,⟨(R u91 Z1424 91),Z5562,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2371 u14 14) u42 42),(R (R Z6708 u47 47) u64 64),(R (R Z2371 u14 14) u42 42),(R (R Z2371 u14 14) u42 42)⟩,⟨(R (R Z3207 u94 94) u110 110),(R Z7252 u94 94),(R (R Z3207 u94 94) u110 110),(R (R Z3207 u94 94) u110 110)⟩⟩,⟨⟨(R Z885 u26 26),Z4644,(R Z7832 u64 64),(R Z885 u26 26)⟩,⟨Z1706,Z5843,Z1706,Z1706⟩,⟨Z2683,(R (R Z6870 u104 104) u110 110),Z2683,Z2683⟩,⟨Z3471,(R Z7386 u104 104),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3784,(R Z7518 u110 110),(R u4 Z155 4)⟩,⟨(R Z1126 u94 94),Z5186,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u103 Z2022 103),Z6262,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2880 u64 64),(R Z7022 u104 104),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z365 68),Z4187,(R Z7657 u47 47),(R u68 Z365 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5362 u26 26),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2236,Z6526,Z2236,Z2236⟩,⟨(R u121 Z3037 121),(R Z7168 u110 110),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4412,(R (R (R Z7758 u64 64) u94 94) u104 104),(R u78 Z632 78)⟩,⟨Z1472,Z5585,Z1472,Z1472⟩,⟨Z2472,Z6779,Z2472,Z2472⟩,⟨Z3263,(R Z7272 u104 104),Z3263,Z3263⟩⟩,⟨⟨(R u91 Z945 91),(R Z4678 u114 114),(R (R Z7852 u47 47) u64 64),(R u91 Z945 91)⟩,⟨(R u103 Z1796 103),Z5954,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2718 u114 114),(R Z6900 u64 64),(R Z2718 u114 114),(R Z2718 u114 114)⟩,⟨Z3548,(R Z7422 u64 64),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3637,(R Z7448 u94 94),(R u1 Z13 1)⟩,⟨(R u4 Z990 4),Z4720,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1853 68),Z6050,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2748 117),(R Z6929 u47 47),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z175,Z3860,(R (R Z7563 u64 64) u110 110),Z175⟩,⟨Z1162,Z5257,Z1162,Z1162⟩,⟨Z2083,(R Z6340 u47 47),Z2083,Z2083⟩,⟨(R u57 Z2918 57),(R Z7065 u47 47),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z440,(R Z4266 u26 26),(R (R Z7686 u47 47) u64 64),Z440⟩,⟨(R u91 Z1373 91),(R (R Z5403 u26 26) u114 114),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2278,Z6622,Z2278,Z2278⟩,⟨Z3096,Z7193,Z3096,Z3096⟩⟩,⟨⟨(R u15 Z713 15),Z4504,(R Z7787 u110 110),(R u15 Z713 15)⟩,⟨(R u96 (R u91 Z1586 91) 96),Z5792,(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2579,Z6820,Z2579,Z2579⟩,⟨Z3341,(R Z7304 u47 47),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3694,(R Z7468 u104 104),(R u65 Z33 65)⟩,⟨(R u117 Z1053 117),(R (R Z5082 u26 26) u114 114),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6114,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2781 117),(R Z6972 u94 94),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z253 u14 14),Z3883,(R Z7604 u64 64),(R Z253 u14 14)⟩,⟨Z1185,(R Z5302 u114 114),Z1185,Z1185⟩,⟨(R u106 Z2177 106),(R Z6400 u64 64),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2940 121),(R Z7114 u110 110),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4296 u26 26),(R Z7715 u47 47),(R u91 Z529 91)⟩,⟨(R u91 Z1392 91),Z5525,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2334,(R Z6674 u110 110),Z2334,Z2334⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7229,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4616,(R (R Z7814 u64 64) u110 110),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5824 u114 114),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2662,(R (R Z6844 u94 94) u110 110),Z2662,Z2662⟩,⟨Z3415,(R Z7357 u94 94),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3741,(R Z7486 u47 47),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1099,Z5164,Z1099,Z1099⟩,⟨Z1969,Z6206,Z1969,Z1969⟩,⟨(R u117 (R u103 Z2835 103) 117),(R (R Z7000 u64 64) u94 94),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨Z334,(R Z4166 u114 114),(R Z7643 u94 94),Z334⟩,⟨(R u96 Z1222 96),(R Z5336 u26 26),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2219,(R Z6470 u104 104),Z2219,Z2219⟩,⟨Z2999,(R Z7144 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z580 68),Z4386,(R (R Z7737 u94 94) u110 110),(R u68 Z580 68)⟩,⟨(R u96 Z1431 96),(R Z5566 u114 114),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2430,(R Z6730 u64 64),Z2430,Z2430⟩,⟨(R Z3233 u64 64),(R (R Z7256 u64 64) u94 94),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z911,(R Z4650 u114 114),(R (R (R Z7837 u47 47) u104 104) u110 110),Z911⟩,⟨(R u106 Z1740 106),(R Z5855 u114 114),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2697,(R Z6874 u110 110),Z2697,Z2697⟩,⟨Z3489,(R (R Z7392 u47 47) u110 110),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3801,(R (R Z7525 u94 94) u104 104),(R u68 Z159 68)⟩,⟨Z1130,(R Z5194 u26 26),Z1130,Z1130⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z6284 u47 47),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R Z2885 u64 64),Z7029,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z377 68),Z4208,(R Z7663 u110 110),(R u68 Z377 68)⟩,⟨(R u121 Z1280 121),(R Z5387 u26 26),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2242,(R Z6542 u94 94),Z2242,Z2242⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7172 u64 64),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z651 u79 79),Z4417,(R (R Z7762 u64 64) u94 94),(R Z651 u79 79)⟩,⟨(R Z1495 u94 94),Z5684,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6788,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨(R u96 Z3299 96),(R (R Z7280 u47 47) u104 104),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨(R u91 Z952 91),(R Z4683 u114 114),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u103 Z1803 103),Z5974,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u53 Z2728 53),Z6905,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3583,Z7426,Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3644,(R Z7455 u104 104),(R u1 Z17 1)⟩,⟨(R u68 Z1006 68),Z4730,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1864 68),Z6070,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2752 117),(R Z6936 u94 94),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3866,(R Z7568 u94 94),(R u65 Z206 65)⟩,⟨Z1167,Z5284,Z1167,Z1167⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6350,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2926 57),(R Z7076 u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4278 u26 26),(R (R Z7693 u94 94) u110 110),(R u106 Z470 106)⟩,⟨(R u91 Z1377 91),(R (R Z5407 u26 26) u114 114),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u106 Z2282 106),(R Z6638 u110 110),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3100,(R Z7198 u110 110),Z3100,Z3100⟩⟩,⟨⟨(R u15 Z722 15),Z4592,(R (R Z7791 u47 47) u110 110),(R u15 Z722 15)⟩,⟨Z1594,Z5801,Z1594,Z1594⟩,⟨Z2613,(R Z6825 u110 110),Z2613,Z2613⟩,⟨Z3355,(R Z7329 u47 47),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3722,(R Z7474 u104 104),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1062 117),(R Z5086 u26 26),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1924,Z6142,Z1924,Z1924⟩,⟨(R u117 Z2788 117),(R Z6979 u47 47),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u78 Z263 78),Z3938,(R (R Z7619 u104 104) u110 110),(R u78 Z263 78)⟩,⟨Z1195,Z5306,Z1195,Z1195⟩,⟨(R (R u106 Z2184 106) u110 110),Z6418,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u121 Z2944 121),(R Z7125 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4303 u26 26),(R (R Z7722 u64 64) u104 104),(R u4 Z548 4)⟩,⟨(R (R (R Z1416 u26 26) u27 27) u32 32),Z5531,(R (R (R Z1416 u26 26) u27 27) u32 32),(R (R (R Z1416 u26 26) u27 27) u32 32)⟩,⟨(R Z2345 u110 110),(R Z6688 u64 64),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z3179 u64 64),(R Z7238 u94 94),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4626 u114 114),(R (R Z7822 u64 64) u104 104),(R u65 Z843 65)⟩,⟨(R u96 Z1657 96),Z5830,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2667,(R Z6853 u47 47),Z2667,Z2667⟩,⟨Z3422,(R Z7364 u104 104),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3758,Z7501,(R u4 Z144 4)⟩,⟨Z1108,Z5170,Z1108,Z1108⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z6222 u47 47),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u117 Z2845 117),(R Z7006 u47 47),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4172,(R Z7647 u94 94),(R u4 Z341 4)⟩,⟨Z1231,(R Z5354 u26 26),Z1231,Z1231⟩,⟨Z2223,Z6486,Z2223,Z2223⟩,⟨(R u57 Z3010 57),(R Z7155 u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4391,(R (R Z7745 u47 47) u94 94),(R u68 Z587 68)⟩,⟨Z1447,(R Z5573 u114 114),Z1447,Z1447⟩,⟨Z2439,Z6750,Z2439,Z2439⟩,⟨Z3243,(R Z7261 u110 110),Z3243,Z3243⟩⟩,⟨⟨(R Z916 u114 114),Z4658,(R (R Z7842 u64 64) u104 104),(R Z916 u114 114)⟩,⟨Z1765,(R Z5862 u114 114),Z1765,Z1765⟩,⟨Z2701,(R Z6879 u110 110),Z2701,Z2701⟩,⟨Z3498,Z7399,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3823,(R Z7529 u94 94),(R u68 Z163 68)⟩,⟨Z1141,(R Z5204 u26 26),Z1141,Z1141⟩,⟨Z2041,Z6298,Z2041,Z2041⟩,⟨Z2898,(R (R Z7033 u64 64) u110 110),Z2898,Z2898⟩⟩,⟨⟨(R u1 Z392 1),Z4227,(R Z7672 u64 64),(R u1 Z392 1)⟩,⟨Z1329,(R (R Z5391 u26 26) u114 114),Z1329,Z1329⟩,⟨Z2259,(R (R Z6558 u47 47) u94 94),Z2259,Z2259⟩,⟨(R Z3074 u64 64),Z7179,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u78 Z689 78),Z4480,(R (R Z7766 u47 47) u94 94),(R u78 Z689 78)⟩,⟨Z1509,Z5689,Z1509,Z1509⟩,⟨Z2499,Z6797,Z2499,Z2499⟩,⟨(R u96 Z3305 96),Z7285,(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩,⟨⟨(R u91 Z961 91),(R Z4692 u114 114),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1818,(R Z6006 u104 104),Z1818,Z1818⟩,⟨(R u53 Z2735 53),Z6910,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3589,(R Z7431 u47 47),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3599,(R Z7438 u104 104),(R u1 Z5 1)⟩,⟨(R u4 Z978 4),Z4700,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1831 4),(R Z6026 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2740 117),Z6915,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z168 68),Z3830,(R Z7538 u64 64),(R u68 Z168 68)⟩,⟨Z1154,Z5232,Z1154,Z1154⟩,⟨Z2050,(R Z6310 u94 94),Z2050,Z2050⟩,⟨(R Z2908 u104 104),(R Z7043 u94 94),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u65 Z422 65),Z4239,(R (R Z7677 u64 64) u104 104),(R u65 Z422 65)⟩,⟨Z1338,(R Z5396 u26 26),Z1338,Z1338⟩,⟨(R u106 Z2269 106),(R Z6589 u47 47),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3088,Z7186,Z3088,Z3088⟩⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),(R Z4491 u114 114),(R Z7779 u47 47),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨Z1568,(R Z5696 u114 114),Z1568,Z1568⟩,⟨(R (R Z2506 u104 104) u110 110),(R Z6803 u47 47),(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,⟨(R u96 Z3310 96),(R (R Z7291 u47 47) u64 64),(R u96 Z3310 96),(R u96 Z3310 96)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3663,(R Z7460 u64 64),(R u65 Z25 65)⟩,⟨(R u68 Z1015 68),Z5071,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1891 53),(R Z6092 u47 47),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2757 53),(R Z6943 u47 47),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3876,(R Z7587 u64 64),(R u65 Z214 65)⟩,⟨Z1177,Z5291,Z1177,Z1177⟩,⟨(R u121 Z2125 121),Z6374,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2932 121),Z7084,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R Z4286 u26 26),(R Z7702 u47 47),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u91 Z1385 91),(R Z5412 u26 26),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2295,(R Z6654 u104 104),Z2295,Z2295⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7213,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z758,Z4602,(R Z7796 u64 64),Z758⟩,⟨(R u96 Z1640 96),Z5812,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2646,(R Z6833 u104 104),Z2646,Z2646⟩,⟨Z3375,Z7341,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3730,(R Z7479 u110 110),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1070,Z5130,Z1070,Z1070⟩,⟨Z1937,(R Z6166 u64 64),Z1937,Z1937⟩,⟨(R u53 Z2808 53),(R Z6991 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z281,(R Z4127 u26 26),(R Z7628 u110 110),Z281⟩,⟨(R Z1208 u32 32),Z5312,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2189,(R Z6446 u64 64),Z2189,Z2189⟩,⟨(R u57 Z2951 57),(R (R Z7133 u94 94) u110 110),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4308 u26 26),(R Z7730 u47 47),(R u4 Z560 4)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z5557,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2356,(R (R Z6700 u64 64) u110 110),Z2356,Z2356⟩,⟨Z3195,(R Z7247 u64 64),Z3195,Z3195⟩⟩,⟨⟨Z859,Z4636,(R (R Z7829 u64 64) u110 110),Z859⟩,⟨(R u65 Z1692 65),(R Z5839 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2677,(R Z6862 u64 64),Z2677,Z2677⟩,⟨Z3465,(R Z7369 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3776,Z7510,(R u4 Z152 4)⟩,⟨(R Z1123 u94 94),(R Z5179 u114 114),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u103 Z2018 103),Z6238,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨Z2869,(R Z7015 u64 64),Z2869,Z2869⟩⟩,⟨⟨(R u4 Z352 4),Z4182,(R Z7654 u104 104),(R u4 Z352 4)⟩,⟨(R u121 Z1268 121),(R Z5359 u26 26),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2233,Z6514,Z2233,Z2233⟩,⟨(R u121 Z3028 121),(R (R Z7162 u64 64) u104 104),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z599,Z4406,(R (R (R Z7755 u94 94) u104 104) u110 110),Z599⟩,⟨Z1469,Z5582,Z1469,Z1469⟩,⟨Z2465,(R Z6763 u64 64),Z2465,Z2465⟩,⟨Z3259,(R Z7266 u104 104),Z3259,Z3259⟩⟩,⟨⟨(R Z941 u27 27),Z4672,(R (R Z7849 u47 47) u110 110),(R Z941 u27 27)⟩,⟨Z1789,Z5867,Z1789,Z1789⟩,⟨(R Z2715 u114 114),Z6892,(R Z2715 u114 114),(R Z2715 u114 114)⟩,⟨Z3540,(R Z7410 u64 64),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3632,(R Z7444 u94 94),(R u1 Z10 1)⟩,⟨(R u4 Z986 4),Z4714,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1837 4),Z6038,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2744 117),(R Z6922 u94 94),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z172 68),Z3854,(R Z7555 u104 104),(R u68 Z172 68)⟩,⟨Z1158,(R Z5252 u114 114),Z1158,Z1158⟩,⟨(R Z2054 u39 39),Z6330,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u57 Z2914 57),(R Z7050 u47 47),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4252,(R (R Z7682 u47 47) u110 110),(R u65 Z430 65)⟩,⟨(R u91 Z1369 91),(R Z5400 u26 26),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2273,(R Z6606 u104 104),Z2273,Z2273⟩,⟨Z3093,Z7190,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z708 15),Z4499,(R (R Z7784 u47 47) u104 104),(R u15 Z708 15)⟩,⟨(R u96 Z1581 96),Z5703,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6816,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3331,(R Z7301 u104 104),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3690,(R Z7465 u47 47),(R u65 Z30 65)⟩,⟨(R u53 Z1027 53),(R Z5079 u26 26),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1905 117),Z6102,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2761 53),(R Z6958 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z228,Z3880,(R (R Z7596 u64 64) u94 94),Z228⟩,⟨Z1181,(R Z5299 u114 114),Z1181,Z1181⟩,⟨(R u106 Z2166 106),(R Z6390 u47 47),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2936 121),(R Z7106 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u15 Z500 15),(R (R Z4290 u26 26) u114 114),(R Z7708 u110 110),(R u15 Z500 15)⟩,⟨(R u91 Z1389 91),(R Z5416 u26 26),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2319 u47 47),(R (R Z6664 u47 47) u104 104),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7226 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4608,(R (R Z7807 u64 64) u104 104),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u96 Z1650 96),Z5819,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2659,(R Z6839 u94 94),Z2659,Z2659⟩,⟨Z3382,(R Z7352 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3737,(R (R Z7483 u47 47) u110 110),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1088,Z5135,Z1088,Z1088⟩,⟨Z1948,Z6186,Z1948,Z1948⟩,⟨(R u53 Z2821 53),(R (R Z6997 u94 94) u110 110),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u103 Z317 103),Z4158,(R Z7640 u47 47),(R u103 Z317 103)⟩,⟨(R u96 Z1216 96),(R Z5333 u26 26),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2214 u47 47),(R Z6456 u94 94),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7139 u104 104),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4312 u26 26),(R Z7734 u94 94),(R u4 Z566 4)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5563,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R (R Z2374 u14 14) u42 42),(R Z6710 u64 64),(R (R Z2374 u14 14) u42 42),(R (R Z2374 u14 14) u42 42)⟩,⟨(R (R Z3209 u94 94) u110 110),(R (R Z7253 u94 94) u110 110),(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩,⟨⟨(R Z888 u26 26),Z4645,(R (R Z7834 u47 47) u104 104),(R Z888 u26 26)⟩,⟨Z1712,Z5852,Z1712,Z1712⟩,⟨Z2684,(R (R Z6871 u47 47) u104 104),Z2684,Z2684⟩,⟨Z3472,(R (R Z7387 u64 64) u104 104),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3787,Z7520,(R u4 Z156 4)⟩,⟨(R Z1127 u94 94),Z5188,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u103 Z2023 103),(R Z6270 u104 104),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R Z2881 u64 64),(R (R Z7023 u104 104) u110 110),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z366 68),Z4188,Z7658,(R u68 Z366 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5382 u26 26),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2238,(R Z6530 u64 64),Z2238,Z2238⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7169 u64 64) u110 110),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u78 Z633 78),Z4413,(R (R Z7759 u94 94) u110 110),(R u78 Z633 78)⟩,⟨Z1473,Z5586,Z1473,Z1473⟩,⟨(R (R Z2475 u47 47) u64 64),Z6781,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨(R u96 Z3294 96),(R Z7274 u110 110),(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨Z947,(R Z4679 u114 114),Z947,Z947⟩,⟨(R u103 Z1797 103),Z5962,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u53 Z2721 53),Z6901,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3550,Z7423,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3639,(R (R Z7449 u94 94) u110 110),(R u1 Z14 1)⟩,⟨(R u68 Z999 68),Z4722,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1854 68),Z6054,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2749 117),Z6930,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3861,(R (R Z7565 u47 47) u64 64),(R u1 Z176 1)⟩,⟨Z1163,Z5278,Z1163,Z1163⟩,⟨(R u57 Z2095 57),Z6342,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2920 57),Z7070,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4267 u26 26),(R Z7687 u64 64),(R (R Z462 u14 14) u42 42)⟩,⟨(R u91 Z1374 91),(R (R Z5404 u26 26) u114 114),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u106 Z2279 106),(R Z6626 u64 64),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3097,Z7195,Z3097,Z3097⟩⟩,⟨⟨(R u15 Z716 15),Z4508,(R Z7788 u47 47),(R u15 Z716 15)⟩,⟨(R u96 Z1588 96),Z5794,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2581,Z6821,Z2581,Z2581⟩,⟨Z3351,(R Z7306 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3696,(R Z7471 u47 47),(R u65 Z34 65)⟩,⟨(R u117 Z1056 117),(R Z5083 u26 26),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6122,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2782 117),Z6973,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z254 u14 14),Z3884,(R Z7609 u47 47),(R Z254 u14 14)⟩,⟨Z1186,Z5303,Z1186,Z1186⟩,⟨(R u106 Z2178 106),Z6402,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2941 121),(R Z7115 u47 47),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4298 u26 26),(R (R Z7719 u104 104) u110 110),(R u91 Z535 91)⟩,⟨(R u91 Z1393 91),(R Z5526 u114 114),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2336,(R Z6680 u47 47),Z2336,Z2336⟩,⟨Z3158,(R Z7234 u110 110),Z3158,Z3158⟩⟩,⟨⟨Z811,Z4620,(R (R Z7816 u47 47) u64 64),Z811⟩,⟨(R u96 (R Z1654 u94 94) 96),(R Z5826 u114 114),(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨Z2663,(R (R Z6845 u47 47) u94 94),Z2663,Z2663⟩,⟨Z3417,(R (R Z7359 u47 47) u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3743,(R (R Z7487 u47 47) u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1100,Z5165,Z1100,Z1100⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z6210 u104 104),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u117 Z2836 117),(R Z7003 u104 104),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4168 u114 114),(R Z7644 u94 94),(R u4 Z335 4)⟩,⟨(R u96 Z1223 96),(R Z5337 u26 26),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2220,(R Z6478 u110 110),Z2220,Z2220⟩,⟨(R u57 Z3000 57),(R Z7149 u47 47),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4387,(R (R Z7738 u47 47) u94 94),(R u68 Z581 68)⟩,⟨(R u96 Z1433 96),Z5568,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u103 Z2432 103),Z6734,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7257,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R Z913 u114 114),(R Z4652 u114 114),(R (R Z7838 u104 104) u110 110),(R Z913 u114 114)⟩,⟨(R u106 Z1743 106),(R Z5856 u114 114),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2698,Z6876,Z2698,Z2698⟩,⟨Z3491,(R Z7395 u47 47),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3803,(R Z7526 u94 94),(R u68 Z160 68)⟩,⟨Z1134,(R Z5196 u26 26),Z1134,Z1134⟩,⟨(R (R u103 Z2027 103) u104 104),Z6286,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2892,(R Z7030 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R Z384 u104 104),Z4220,Z7665,(R Z384 u104 104)⟩,⟨Z1316,(R Z5388 u26 26),Z1316,Z1316⟩,⟨Z2247,(R (R Z6546 u94 94) u104 104),Z2247,Z2247⟩,⟨Z3052,Z7173,Z3052,Z3052⟩⟩,⟨⟨(R u78 Z679 78),Z4419,(R (R (R Z7763 u47 47) u94 94) u110 110),(R u78 Z679 78)⟩,⟨(R Z1496 u94 94),Z5686,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2486,(R Z6789 u110 110),Z2486,Z2486⟩,⟨(R u96 Z3300 96),(R Z7281 u104 104),(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩,⟨⟨(R u91 Z954 91),(R Z4684 u114 114),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1805,Z5982,Z1805,Z1805⟩,⟨(R u53 Z2729 53),Z6906,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3585,(R Z7428 u104 104),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3645,Z7456,(R u1 Z18 1)⟩,⟨(R u68 Z1008 68),Z4732,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1865 u104 104),Z6074,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2753,Z6937,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z207 65),Z3868,(R Z7575 u47 47),(R u65 Z207 65)⟩,⟨Z1169,Z5285,Z1169,Z1169⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6354,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2927 57),Z7077,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4281 u26 26),(R (R Z7694 u47 47) u94 94),(R u78 Z472 78)⟩,⟨(R u91 Z1378 91),(R Z5408 u26 26),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u106 Z2284 106),(R Z6644 u47 47),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3101,(R Z7199 u47 47),Z3101,Z3101⟩⟩,⟨⟨(R (R u15 Z727 15) u47 47),Z4594,(R Z7792 u110 110),(R (R u15 Z727 15) u47 47)⟩,⟨(R u91 Z1597 91),(R Z5805 u114 114),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2623,(R Z6826 u47 47),Z2623,Z2623⟩,⟨Z3357,(R Z7331 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3725,(R (R Z7475 u104 104) u110 110),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1064 117),(R Z5087 u26 26),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1925,(R Z6146 u104 104),Z1925,Z1925⟩,⟨(R u117 Z2789 117),(R Z6981 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u78 Z268 78),Z3970,(R Z7621 u104 104),(R u78 Z268 78)⟩,⟨Z1198,Z5308,Z1198,Z1198⟩,⟨(R (R u106 Z2185 106) u110 110),(R Z6426 u104 104),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u121 Z2945 121),Z7126,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4304 u26 26),(R Z7726 u64 64),(R u4 Z551 4)⟩,⟨(R (R (R Z1417 u26 26) u27 27) u32 32),Z5551,(R (R (R Z1417 u26 26) u27 27) u32 32),(R (R (R Z1417 u26 26) u27 27) u32 32)⟩,⟨(R Z2346 u110 110),(R (R Z6690 u47 47) u110 110),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R Z3180 u64 64),Z7239,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4628 u114 114),(R Z7824 u47 47),(R u65 Z845 65)⟩,⟨(R u96 (R Z1658 u94 94) 96),Z5831,(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨Z2668,(R Z6855 u64 64),Z2668,Z2668⟩,⟨Z3424,Z7365,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3759,(R Z7502 u94 94),(R u4 Z145 4)⟩,⟨Z1114,Z5171,Z1114,Z1114⟩,⟨(R Z1975 u110 110),(R Z6224 u47 47),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7007,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4174,(R (R Z7648 u94 94) u110 110),(R u4 Z345 4)⟩,⟨Z1235,(R Z5355 u26 26),Z1235,Z1235⟩,⟨Z2224,(R Z6490 u64 64),Z2224,Z2224⟩,⟨(R u57 Z3011 57),Z7156,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4392,(R (R Z7747 u64 64) u94 94),(R u68 Z589 68)⟩,⟨Z1448,(R Z5574 u114 114),Z1448,Z1448⟩,⟨(R u103 Z2441 103),Z6755,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3244,(R Z7262 u47 47),Z3244,Z3244⟩⟩,⟨⟨Z917,Z4660,(R (R Z7843 u47 47) u110 110),Z917⟩,⟨Z1773,Z5863,Z1773,Z1773⟩,⟨Z2709,(R (R Z6880 u64 64) u110 110),Z2709,Z2709⟩,⟨Z3505,Z7400,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3826,(R (R Z7530 u64 64) u94 94),(R u68 Z164 68)⟩,⟨Z1146,(R Z5205 u26 26),Z1146,Z1146⟩,⟨Z2042,Z6301,Z2042,Z2042⟩,⟨Z2900,(R (R Z7035 u47 47) u64 64),Z2900,Z2900⟩⟩,⟨⟨(R u1 Z398 1),Z4228,(R Z7673 u104 104),(R u1 Z398 1)⟩,⟨Z1334,(R Z5392 u26 26),Z1334,Z1334⟩,⟨Z2261,(R (R Z6560 u47 47) u94 94),Z2261,Z2261⟩,⟨(R Z3075 u64 64),(R Z7182 u104 104),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4482,(R (R (R Z7767 u47 47) u64 64) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R (R (R Z1521 u14 14) u26 26) u32 32),Z5692,(R (R (R Z1521 u14 14) u26 26) u32 32),(R (R (R Z1521 u14 14) u26 26) u32 32)⟩,⟨(R (R Z2501 u104 104) u110 110),Z6798,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨(R u96 Z3306 96),(R (R Z7287 u47 47) u110 110),(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩,⟨⟨Z966,Z4694,Z966,Z966⟩,⟨(R u4 Z1822 4),(R Z6014 u110 110),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2736 53),(R Z6911 u104 104),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3591,Z7432,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3601,(R Z7441 u47 47),(R u1 Z7 1)⟩,⟨(R u4 Z980 4),Z4702,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1833 4),(R Z6028 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2741 117),(R Z6916 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z169 68),Z3833,(R Z7543 u47 47),(R u68 Z169 68)⟩,⟨Z1155,Z5233,Z1155,Z1155⟩,⟨(R Z2051 u39 39),Z6318,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R Z2909 u104 104),Z7044,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u65 Z424 65),Z4240,(R Z7678 u110 110),(R u65 Z424 65)⟩,⟨(R Z1339 u94 94),(R (R Z5397 u26 26) u114 114),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u106 Z2270 106),(R Z6592 u47 47),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3089,(R Z7187 u64 64),Z3089,Z3089⟩⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),(R Z4492 u114 114),(R Z7781 u64 64),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨(R u15 Z1569 15),Z5698,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6804,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3311,(R Z7292 u64 64),Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3671,Z7461,(R u65 Z26 65)⟩,⟨(R u68 Z1016 68),Z5072,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1893 u39 39),Z6094,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R u53 Z2758 53),Z6944,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3877,(R (R Z7593 u94 94) u110 110),(R u65 Z218 65)⟩,⟨Z1178,Z5296,Z1178,Z1178⟩,⟨(R u121 Z2126 121),(R Z6378 u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2933 121),(R Z7092 u47 47),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4287 u26 26),Z7703,(R u106 Z482 106)⟩,⟨(R u91 Z1386 91),(R Z5413 u26 26),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2304,(R (R Z6658 u104 104) u110 110),Z2304,Z2304⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7214 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u15 Z765 15),Z4604,Z7801,(R u15 Z765 15)⟩,⟨(R u96 Z1641 96),Z5813,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2647,(R Z6835 u110 110),Z2647,Z2647⟩,⟨Z3376,(R Z7342 u64 64),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z88,Z3732,(R Z7480 u47 47),Z88⟩,⟨Z1076,Z5131,Z1076,Z1076⟩,⟨Z1939,(R Z6168 u64 64),Z1939,Z1939⟩,⟨(R u53 Z2810 53),(R Z6992 u94 94),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u15 Z289 15),Z4134,(R (R Z7631 u47 47) u64 64),(R u15 Z289 15)⟩,⟨(R u96 Z1210 96),(R Z5328 u26 26),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2198,(R Z6448 u64 64),Z2198,Z2198⟩,⟨(R u121 Z2973 121),(R (R Z7134 u47 47) u94 94),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4309 u26 26),(R (R Z7731 u47 47) u64 64),(R u4 Z561 4)⟩,⟨(R u91 Z1422 91),Z5558,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2362,(R Z6702 u47 47),Z2362,Z2362⟩,⟨(R Z3205 u110 110),(R Z7248 u94 94),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z864,Z4638,(R Z7830 u47 47),Z864⟩,⟨(R u65 Z1698 65),(R Z5841 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2679,(R Z6865 u110 110),Z2679,Z2679⟩,⟨Z3469,(R Z7380 u47 47),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3778,(R Z7511 u64 64),(R u4 Z153 4)⟩,⟨(R Z1124 u94 94),Z5183,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u103 Z2020 103),Z6246,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2875,Z7020,Z2875,Z2875⟩⟩,⟨⟨(R u4 Z353 4),Z4184,Z7655,(R u4 Z353 4)⟩,⟨(R u121 Z1270 121),(R Z5360 u26 26),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2234,(R Z6518 u110 110),Z2234,Z2234⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7166 u64 64),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u15 Z615 15),Z4407,(R (R (R Z7756 u47 47) u94 94) u104 104),(R u15 Z615 15)⟩,⟨Z1470,Z5583,Z1470,Z1470⟩,⟨Z2467,(R Z6776 u47 47),Z2467,Z2467⟩,⟨Z3260,(R Z7269 u47 47),Z3260,Z3260⟩⟩,⟨⟨(R Z942 u27 27),(R Z4674 u114 114),(R (R (R Z7850 u47 47) u64 64) u110 110),(R Z942 u27 27)⟩,⟨(R u103 Z1792 103),Z5868,(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨(R Z2716 u114 114),(R Z6895 u104 104),(R Z2716 u114 114),(R Z2716 u114 114)⟩,⟨Z3546,(R Z7420 u47 47),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3633,(R Z7446 u94 94),(R u1 Z11 1)⟩,⟨(R u4 Z987 4),Z4716,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1838 4),Z6042,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2745 117),Z6923,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z173 68),Z3858,(R Z7560 u64 64),(R u68 Z173 68)⟩,⟨Z1160,Z5255,Z1160,Z1160⟩,⟨(R Z2055 u39 39),(R Z6334 u110 110),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u57 Z2916 57),Z7051,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4258 u26 26),(R Z7683 u110 110),(R u65 Z431 65)⟩,⟨(R u91 Z1370 91),(R Z5401 u26 26),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2274,(R Z6614 u110 110),Z2274,Z2274⟩,⟨Z3094,Z7191,Z3094,Z3094⟩⟩,⟨⟨(R u15 Z710 15),Z4500,(R Z7785 u104 104),(R u15 Z710 15)⟩,⟨(R u96 Z1583 96),Z5705,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6817 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3333,Z7302,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3691,Z7466,(R u65 Z31 65)⟩,⟨(R u53 Z1032 53),(R Z5080 u26 26),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1907 117),Z6106,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2762 53),(R Z6970 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3881,(R Z7602 u47 47),(R Z249 u14 14)⟩,⟨Z1182,(R Z5300 u114 114),Z1182,Z1182⟩,⟨(R u106 Z2171 106),Z6394,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z2937 121),(R Z7108 u94 94),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u15 Z506 15),(R (R Z4291 u26 26) u114 114),Z7710,(R u15 Z506 15)⟩,⟨(R u91 Z1390 91),(R Z5417 u26 26),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2320,(R Z6666 u104 104),Z2320,Z2320⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7227,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4610,(R Z7811 u64 64),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u96 Z1651 96),Z5822,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2660,(R (R Z6842 u94 94) u104 104),Z2660,Z2660⟩,⟨Z3412,(R Z7353 u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3738,(R Z7484 u110 110),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1090,Z5136,Z1090,Z1090⟩,⟨Z1950,Z6190,Z1950,Z1950⟩,⟨(R u117 Z2833 117),(R (R Z6998 u47 47) u94 94),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u103 Z323 103),Z4162,Z7641,(R u103 Z323 103)⟩,⟨(R u96 Z1217 96),(R (R Z5334 u26 26) u114 114),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R Z2215 u47 47),Z6462,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2979 121),(R Z7142 u47 47),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4376,(R (R Z7735 u94 94) u104 104),(R u68 Z574 68)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5564,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2428,Z6716,Z2428,Z2428⟩,⟨Z3211,(R (R Z7254 u47 47) u94 94),Z3211,Z3211⟩⟩,⟨⟨Z895,Z4647,(R Z7835 u104 104),Z895⟩,⟨(R Z1734 u42 42),(R Z5853 u114 114),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2691,(R Z6872 u104 104),Z2691,Z2691⟩,⟨Z3475,(R Z7389 u47 47),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3789,(R Z7521 u64 64),(R u4 Z157 4)⟩,⟨(R Z1128 u94 94),Z5191,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R u103 Z2024 103) u104 104),Z6274,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R Z2883 u64 64),(R (R Z7026 u64 64) u104 104),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4190 u26 26),(R Z7659 u64 64),(R u68 Z371 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5383 u26 26),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2239,(R Z6532 u64 64),Z2239,Z2239⟩,⟨(R u121 Z3039 121),(R Z7170 u47 47),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z634 78),Z4415,(R (R Z7760 u47 47) u94 94),(R u78 Z634 78)⟩,⟨Z1487,Z5676,Z1487,Z1487⟩,⟨(R (R Z2477 u47 47) u64 64),Z6785,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨(R u96 Z3297 96),(R Z7275 u47 47),(R u96 Z3297 96),(R u96 Z3297 96)⟩⟩,⟨⟨(R u91 Z948 91),(R Z4680 u114 114),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1799,Z5966,Z1799,Z1799⟩,⟨(R u53 Z2724 53),Z6902,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3581,(R Z7424 u94 94),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3641,(R (R Z7450 u47 47) u94 94),(R u1 Z15 1)⟩,⟨(R u68 Z1002 68),Z4724,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1859 68),Z6058,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2750 117),(R Z6931 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3862,(R Z7566 u64 64),(R u1 Z180 1)⟩,⟨Z1165,Z5281,Z1165,Z1165⟩,⟨(R u57 Z2100 57),(R Z6346 u64 64),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2921 57),Z7071,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R (R Z465 u14 14) u26 26) u42 42),(R Z4268 u26 26),(R Z7688 u94 94),(R (R (R Z465 u14 14) u26 26) u42 42)⟩,⟨(R u91 Z1375 91),(R (R Z5405 u26 26) u114 114),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u106 Z2280 106),(R Z6630 u104 104),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3098,(R Z7196 u104 104),Z3098,Z3098⟩⟩,⟨⟨(R u15 Z717 15),Z4512,Z7789,(R u15 Z717 15)⟩,⟨(R u91 Z1590 91),Z5795,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2582,(R Z6823 u104 104),Z2582,Z2582⟩,⟨Z3352,(R Z7317 u47 47),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3716,Z7472,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1058 117),(R Z5084 u26 26),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1914 117),Z6126,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2783 117),(R Z6976 u104 104),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u78 Z256 78),Z3885,(R Z7615 u47 47),(R u78 Z256 78)⟩,⟨Z1189,Z5304,Z1189,Z1189⟩,⟨(R u106 Z2182 106),Z6406,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2942 121),Z7116,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4300 u26 26),(R (R Z7720 u47 47) u104 104),(R Z541 u79 79)⟩,⟨Z1394,Z5529,Z1394,Z1394⟩,⟨(R Z2342 u110 110),Z6682,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3177,(R Z7235 u47 47),Z3177,Z3177⟩⟩,⟨⟨(R u1 Z814 1),Z4622,(R Z7817 u64 64),(R u1 Z814 1)⟩,⟨(R u96 (R Z1655 u94 94) 96),(R Z5827 u114 114),(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨Z2665,(R (R Z6847 u64 64) u94 94),Z2665,Z2665⟩,⟨Z3418,(R Z7360 u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3746,(R Z7488 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1103,Z5167,Z1103,Z1103⟩,⟨(R (R Z1972 u104 104) u110 110),Z6214,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u117 Z2843 117),Z7004,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4170,(R Z7645 u94 94),(R u4 Z339 4)⟩,⟨(R u96 Z1226 96),(R Z5338 u26 26),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2221,(R Z6481 u47 47),Z2221,Z2221⟩,⟨(R u57 Z3001 57),Z7150,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4388,(R Z7739 u94 94),(R u68 Z583 68)⟩,⟨(R u96 Z1438 96),Z5570,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u103 Z2435 103),(R Z6738 u94 94),(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7259 u104 104),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R Z914 u114 114),Z4654,(R (R (R Z7839 u64 64) u104 104) u110 110),(R Z914 u114 114)⟩,⟨(R u106 Z1749 106),(R Z5860 u114 114),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2699,(R Z6877 u64 64),Z2699,Z2699⟩,⟨Z3493,(R (R Z7396 u47 47) u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3805,(R (R Z7527 u94 94) u110 110),(R u68 Z161 68)⟩,⟨Z1135,(R Z5201 u26 26),Z1135,Z1135⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z6292 u64 64),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2894,(R (R Z7031 u47 47) u110 110),Z2894,Z2894⟩⟩,⟨⟨Z387,Z4223,(R Z7666 u64 64),Z387⟩,⟨Z1322,(R Z5389 u26 26),Z1322,Z1322⟩,⟨Z2248,(R Z6550 u94 94),Z2248,Z2248⟩,⟨Z3072,Z7176,Z3072,Z3072⟩⟩,⟨⟨(R u78 Z680 78),Z4420,(R (R Z7764 u94 94) u110 110),(R u78 Z680 78)⟩,⟨(R Z1497 u94 94),(R Z5687 u114 114),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2487,Z6791,Z2487,Z2487⟩,⟨(R u96 Z3303 96),(R (R Z7282 u64 64) u104 104),(R u96 Z3303 96),(R u96 Z3303 96)⟩⟩,⟨⟨Z956,(R Z4686 u114 114),Z956,Z956⟩,⟨(R u103 Z1808 103),(R Z5990 u94 94),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u53 Z2731 53),(R Z6907 u94 94),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3586,Z7429,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3647,(R Z7457 u110 110),(R u65 Z20 65)⟩,⟨(R u68 Z1010 68),(R Z5057 u26 26),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1871,(R Z6078 u104 104),Z1871,Z1871⟩,⟨(R u53 Z2754 53),(R Z6940 u104 104),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3873,Z7576,(R u65 Z208 65)⟩,⟨Z1172,(R Z5286 u114 114),Z1172,Z1172⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6358,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2928 57),(R Z7079 u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z4282 u26 26),(R Z7695 u94 94),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u91 Z1379 91),(R Z5409 u26 26),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2285,Z6646,Z2285,Z2285⟩,⟨Z3102,Z7200,Z3102,Z3102⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),Z4596,(R (R Z7793 u64 64) u110 110),(R (R u15 Z728 15) u47 47)⟩,⟨(R u96 Z1637 96),Z5807,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2634,Z6827,Z2634,Z2634⟩,⟨Z3359,(R Z7333 u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3726,(R (R Z7476 u47 47) u104 104),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1065 117),Z5112,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1926,(R Z6154 u110 110),Z1926,Z1926⟩,⟨(R Z2805 u114 114),(R Z6986 u104 104),(R Z2805 u114 114),(R Z2805 u114 114)⟩⟩,⟨⟨(R u78 Z269 78),Z3971,(R (R Z7622 u64 64) u104 104),(R u78 Z269 78)⟩,⟨(R Z1203 u32 32),Z5309,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 Z2186 106),Z6430,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z2946,(R Z7127 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z554 4),(R Z4305 u26 26),(R (R Z7727 u47 47) u110 110),(R u4 Z554 4)⟩,⟨(R (R Z1418 u26 26) u27 27),Z5552,(R (R Z1418 u26 26) u27 27),(R (R Z1418 u26 26) u27 27)⟩,⟨Z2347,(R (R Z6692 u47 47) u110 110),Z2347,Z2347⟩,⟨(R Z3181 u64 64),(R Z7242 u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u65 Z849 65),Z4630,(R Z7826 u64 64),(R u65 Z849 65)⟩,⟨(R u1 Z1663 1),Z5835,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2669,(R Z6857 u104 104),Z2669,Z2669⟩,⟨Z3425,(R Z7366 u110 110),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3762,Z7503,(R u4 Z146 4)⟩,⟨Z1115,Z5174,Z1115,Z1115⟩,⟨(R (R Z1976 u104 104) u110 110),Z6226,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u117 Z2847 117),(R Z7008 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4175,(R (R Z7649 u47 47) u94 94),(R u4 Z346 4)⟩,⟨(R u57 Z1253 57),(R Z5356 u26 26),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2225,(R Z6492 u64 64),Z2225,Z2225⟩,⟨(R u57 Z3013 57),(R Z7157 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4395,(R Z7752 u94 94),(R u68 Z590 68)⟩,⟨Z1450,(R Z5575 u114 114),Z1450,Z1450⟩,⟨(R u103 Z2444 103),Z6756,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3245,Z7263,Z3245,Z3245⟩⟩,⟨⟨Z924,Z4664,(R Z7844 u110 110),Z924⟩,⟨Z1779,Z5864,Z1779,Z1779⟩,⟨Z2710,(R (R Z6882 u47 47) u64 64),Z2710,Z2710⟩,⟨Z3531,(R Z7405 u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3827,(R Z7533 u104 104),(R u68 Z165 68)⟩,⟨Z1151,(R Z5206 u26 26),Z1151,Z1151⟩,⟨Z2044,Z6302,Z2044,Z2044⟩,⟨Z2903,(R Z7036 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R u65 Z415 65),(R Z4232 u114 114),(R (R Z7674 u104 104) u110 110),(R u65 Z415 65)⟩,⟨(R Z1335 u94 94),(R Z5393 u26 26),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R Z2264 u42 42),(R Z6562 u94 94),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3076,Z7183,Z3076,Z3076⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4484,(R (R Z7768 u64 64) u94 94),(R (R u78 Z700 78) u110 110)⟩,⟨(R (R (R Z1526 u14 14) u26 26) u32 32),(R Z5693 u114 114),(R (R (R Z1526 u14 14) u26 26) u32 32),(R (R (R Z1526 u14 14) u26 26) u32 32)⟩,⟨(R (R Z2502 u104 104) u110 110),Z6799,(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨Z3307,(R Z7288 u110 110),Z3307,Z3307⟩⟩,⟨⟨Z970,Z4695,Z970,Z970⟩,⟨(R u4 Z1825 4),(R Z6018 u47 47),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2737 117),Z6912,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3595,(R Z7433 u64 64),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3613,Z7442,(R u1 Z8 1)⟩,⟨(R u4 Z982 4),Z4704,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1834 4),Z6030,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2742 117),Z6917,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z170 68),Z3835,(R Z7545 u64 64),(R u68 Z170 68)⟩,⟨Z1156,Z5250,Z1156,Z1156⟩,⟨(R Z2052 u39 39),Z6322,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R Z2910 u104 104),(R Z7047 u104 104),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u65 Z427 65),Z4244,Z7680,(R u65 Z427 65)⟩,⟨(R Z1340 u94 94),(R Z5398 u26 26),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u106 Z2271 106),Z6594,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3090,Z7188,Z3090,Z3090⟩⟩,⟨⟨(R u15 Z706 15),Z4494,(R Z7782 u104 104),(R u15 Z706 15)⟩,⟨(R u15 Z1573 15),Z5699,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6805 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3317,(R Z7297 u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3675,(R Z7462 u104 104),(R u65 Z28 65)⟩,⟨Z1018,(R Z5074 u26 26),Z1018,Z1018⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z6098 u64 64),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2759 53),(R Z6945 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3878,(R (R Z7594 u47 47) u94 94),(R u65 Z219 65)⟩,⟨Z1179,Z5297,Z1179,Z1179⟩,⟨(R u121 Z2128 121),Z6382,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2934 121),Z7093,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R Z4288 u26 26),(R Z7704 u64 64),(R u106 (R u78 Z485 78) 106)⟩,⟨(R u91 Z1387 91),(R Z5414 u26 26),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2316 u47 47),(R (R Z6660 u104 104) u110 110),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7220,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u15 Z767 15),Z4606,(R Z7802 u64 64),(R u15 Z767 15)⟩,⟨(R u96 Z1642 96),Z5814,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2649,Z6837,Z2649,Z2649⟩,⟨Z3378,(R Z7343 u94 94),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3733,Z7481,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1081,Z5133,Z1081,Z1081⟩,⟨Z1942,Z6170,Z1942,Z1942⟩,⟨(R u53 Z2817 53),(R (R Z6995 u94 94) u104 104),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u15 Z295 15),Z4143,(R Z7632 u64 64),(R u15 Z295 15)⟩,⟨Z1212,(R Z5331 u26 26),Z1212,Z1212⟩,⟨(R Z2210 u47 47),Z6450,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7135 u94 94),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4310 u26 26),(R Z7732 u64 64),(R u4 Z563 4)⟩,⟨(R u91 Z1423 91),Z5559,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2370 u14 14) u42 42),(R Z6704 u47 47),(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨(R Z3206 u94 94),(R (R Z7251 u94 94) u104 104),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z871,Z4640,(R (R Z7831 u47 47) u64 64),Z871⟩,⟨(R u65 Z1700 65),(R Z5842 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2681,(R Z6869 u104 104),Z2681,Z2681⟩,⟨Z3470,(R (R Z7385 u47 47) u104 104),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3780,(R Z7516 u104 104),(R u4 Z154 4)⟩,⟨Z1125,Z5184,Z1125,Z1125⟩,⟨(R u103 Z2021 103),Z6250,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2878,(R Z7021 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z361 68),Z4185,(R Z7656 u110 110),(R u68 Z361 68)⟩,⟨(R u121 Z1271 121),(R Z5361 u26 26),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2235,(R Z6524 u47 47),Z2235,Z2235⟩,⟨(R u121 Z3036 121),(R (R Z7167 u47 47) u110 110),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4408,(R (R Z7757 u94 94) u104 104),(R u78 Z631 78)⟩,⟨Z1471,Z5584,Z1471,Z1471⟩,⟨Z2469,(R Z6778 u64 64),Z2469,Z2469⟩,⟨Z3261,(R Z7271 u64 64),Z3261,Z3261⟩⟩,⟨⟨Z944,(R Z4676 u114 114),(R (R Z7851 u64 64) u110 110),Z944⟩,⟨Z1793,Z5872,Z1793,Z1793⟩,⟨Z2717,(R Z6898 u47 47),Z2717,Z2717⟩,⟨Z3547,Z7421,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3635,(R (R Z7447 u94 94) u104 104),(R u1 Z12 1)⟩,⟨(R u4 Z989 4),Z4719,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1848 68),Z6046,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2747 117),(R Z6926 u104 104),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3859,(R Z7562 u110 110),(R u68 Z174 68)⟩,⟨Z1161,Z5256,Z1161,Z1161⟩,⟨Z2056,(R Z6338 u47 47),Z2056,Z2056⟩,⟨(R u57 Z2917 57),(R Z7052 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z436,(R Z4265 u26 26),(R (R Z7684 u64 64) u110 110),Z436⟩,⟨(R u91 Z1372 91),(R Z5402 u26 26),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2276,(R Z6618 u47 47),Z2276,Z2276⟩,⟨Z3095,(R Z7192 u94 94),Z3095,Z3095⟩⟩,⟨⟨(R u15 Z711 15),Z4502,(R (R Z7786 u64 64) u104 104),(R u15 Z711 15)⟩,⟨(R u96 (R u91 Z1584 91) 96),Z5707,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2576,(R Z6819 u94 94),Z2576,Z2576⟩,⟨Z3337,(R Z7303 u110 110),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3692,(R Z7467 u64 64),(R u65 Z32 65)⟩,⟨(R u53 Z1038 53),(R Z5081 u26 26),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6110,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2763 53),Z6971,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3882,Z7603,(R Z250 u14 14)⟩,⟨Z1183,(R Z5301 u114 114),Z1183,Z1183⟩,⟨(R u106 Z2176 106),(R Z6398 u64 64),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2938 121),(R Z7112 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4294 u26 26),(R Z7711 u64 64),(R Z517 u27 27)⟩,⟨(R u91 Z1391 91),Z5524,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2321 u47 47),(R (R Z6670 u64 64) u104 104),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7228 u94 94),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z799 78),Z4612,(R (R Z7812 u47 47) u110 110),(R u78 Z799 78)⟩,⟨(R u96 Z1652 96),(R Z5823 u114 114),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2661,(R Z6843 u94 94),Z2661,Z2661⟩,⟨Z3413,(R (R Z7356 u94 94) u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3739,(R (R Z7485 u64 64) u110 110),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1093,Z5137,Z1093,Z1093⟩,⟨Z1957,Z6202,Z1957,Z1957⟩,⟨(R u117 Z2834 117),(R Z6999 u94 94),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z328 u79 79),Z4164,(R Z7642 u64 64),(R Z328 u79 79)⟩,⟨(R u96 Z1219 96),(R Z5335 u26 26),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2216,Z6466,Z2216,Z2216⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7143,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4385,(R Z7736 u94 94),(R u68 Z577 68)⟩,⟨(R u96 (R u91 Z1427 91) 96),Z5565,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨(R u103 Z2429 103),(R Z6725 u104 104),(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7255 u94 94),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z901,Z4648,(R (R Z7836 u64 64) u104 104),Z901⟩,⟨(R Z1738 u42 42),(R Z5854 u114 114),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2692,(R (R Z6873 u64 64) u104 104),Z2692,Z2692⟩,⟨Z3488,(R Z7391 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3799,(R Z7522 u94 94),(R u4 Z158 4)⟩,⟨Z1129,Z5192,Z1129,Z1129⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z6278 u110 110),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R Z2884 u64 64),(R Z7027 u110 110),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4192 u26 26),(R Z7661 u104 104),(R u68 Z372 68)⟩,⟨(R u121 Z1279 121),(R Z5386 u26 26),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2241,(R Z6538 u94 94),Z2241,Z2241⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7171 u47 47) u64 64),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4416,(R Z7761 u94 94),(R u78 Z635 78)⟩,⟨Z1490,Z5683,Z1490,Z1490⟩,⟨(R (R Z2478 u47 47) u64 64),(R Z6787 u104 104),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3298,(R (R Z7279 u104 104) u110 110),Z3298,Z3298⟩⟩,⟨⟨Z950,(R Z4682 u114 114),Z950,Z950⟩,⟨(R u103 Z1802 103),Z5970,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u53 Z2725 53),Z6904,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3582,Z7425,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3642,(R (R Z7452 u64 64) u94 94),(R u1 Z16 1)⟩,⟨(R u68 Z1004 68),Z4728,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1860 68),(R Z6062 u94 94),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2751 117),Z6934,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3863,Z7567,(R u65 Z202 65)⟩,⟨Z1166,Z5283,Z1166,Z1166⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6348 u64 64),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2922 57),(R Z7072 u94 94),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R (R Z466 u14 14) u26 26) u42 42),(R Z4277 u26 26),(R (R Z7691 u94 94) u104 104),(R (R (R Z466 u14 14) u26 26) u42 42)⟩,⟨(R u91 Z1376 91),(R (R Z5406 u26 26) u114 114),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u106 Z2281 106),Z6634,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3099,Z7197,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z719 15),Z4590,(R Z7790 u64 64),(R u15 Z719 15)⟩,⟨(R u91 Z1592 91),Z5798,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2585,Z6824,Z2585,Z2585⟩,⟨Z3353,(R Z7319 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3719,(R Z7473 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1059 117),(R Z5085 u26 26),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1917 117),Z6138,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2787 117),(R Z6978 u110 110),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u78 Z262 78),Z3886,(R Z7617 u64 64),(R u78 Z262 78)⟩,⟨Z1192,Z5305,Z1192,Z1192⟩,⟨(R (R u106 Z2183 106) u110 110),(R Z6410 u94 94),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u121 Z2943 121),(R Z7117 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z546,(R Z4302 u26 26),(R Z7721 u104 104),Z546⟩,⟨(R (R (R Z1415 u26 26) u27 27) u32 32),Z5530,(R (R (R Z1415 u26 26) u27 27) u32 32),(R (R (R Z1415 u26 26) u27 27) u32 32)⟩,⟨(R Z2344 u110 110),(R Z6686 u64 64),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3178,(R Z7237 u64 64),Z3178,Z3178⟩⟩,⟨⟨(R u65 Z840 65),Z4624,(R (R Z7819 u104 104) u110 110),(R u65 Z840 65)⟩,⟨(R u96 (R Z1656 u94 94) 96),Z5828,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨Z2666,(R Z6850 u104 104),Z2666,Z2666⟩,⟨Z3420,(R (R Z7361 u64 64) u94 94),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3756,(R Z7500 u64 64),(R u4 Z143 4)⟩,⟨Z1105,Z5168,Z1105,Z1105⟩,⟨(R Z1973 u104 104),(R Z6218 u110 110),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7005 u110 110),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4171,(R (R Z7646 u94 94) u104 104),(R u4 Z340 4)⟩,⟨(R u96 Z1228 96),(R Z5339 u26 26),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2222,(R Z6484 u47 47),Z2222,Z2222⟩,⟨(R u57 Z3002 57),(R Z7151 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4390,(R (R Z7740 u64 64) u94 94),(R u68 Z586 68)⟩,⟨(R u96 Z1439 96),Z5571,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u103 Z2438 103),(R Z6747 u64 64),(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨(R Z3237 u47 47),Z7260,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R Z915 u114 114),Z4656,(R (R (R Z7841 u47 47) u64 64) u104 104),(R Z915 u114 114)⟩,⟨(R Z1761 u114 114),(R Z5861 u114 114),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2700,(R (R Z6878 u47 47) u110 110),Z2700,Z2700⟩,⟨Z3495,(R Z7397 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3806,(R (R Z7528 u47 47) u94 94),(R u68 Z162 68)⟩,⟨Z1137,(R (R Z5202 u26 26) u114 114),Z1137,Z1137⟩,⟨(R u103 Z2029 103),Z6294,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2896,(R Z7032 u110 110),Z2896,Z2896⟩⟩,⟨⟨(R u1 Z389 1),Z4224,Z7671,(R u1 Z389 1)⟩,⟨Z1328,(R Z5390 u26 26),Z1328,Z1328⟩,⟨Z2250,(R (R Z6554 u94 94) u110 110),Z2250,Z2250⟩,⟨(R Z3073 u64 64),(R Z7178 u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u78 Z683 78),Z4478,(R (R (R Z7765 u64 64) u94 94) u110 110),(R u78 Z683 78)⟩,⟨(R Z1498 u94 94),Z5688,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2490,(R Z6792 u64 64),Z2490,Z2490⟩,⟨Z3304,(R Z7283 u110 110),Z3304,Z3304⟩⟩,⟨⟨(R u91 Z958 91),(R Z4688 u114 114),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1815,Z5998,Z1815,Z1815⟩,⟨(R u53 Z2732 53),Z6908,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3587,(R Z7430 u110 110),Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,(R Z7458 u47 47),(R u65 Z21 65)⟩,⟨(R u68 Z1012 68),Z5061,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1879 53),Z6082,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2755 53),Z6941,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3874,(R Z7577 u64 64),(R u65 Z212 65)⟩,⟨Z1175,Z5289,Z1175,Z1175⟩,⟨(R u121 Z2121 121),(R Z6362 u94 94),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2929 57),Z7080,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4283 u26 26),(R (R Z7696 u64 64) u94 94),(R u106 Z476 106)⟩,⟨(R u91 Z1381 91),(R Z5410 u26 26),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2287,(R Z6650 u64 64),Z2287,Z2287⟩,⟨Z3103,(R Z7201 u64 64),Z3103,Z3103⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R Z4598 u114 114),(R Z7794 u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R u96 Z1638 96),Z5809,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2635,(R Z6828 u64 64),Z2635,Z2635⟩,⟨Z3372,Z7334,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3727,(R Z7477 u104 104),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1067 117),Z5113,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1929,(R Z6158 u47 47),Z1929,Z1929⟩,⟨Z2806,(R Z6989 u47 47),Z2806,Z2806⟩⟩,⟨⟨(R u78 Z274 78),(R Z4125 u26 26),Z7625,(R u78 Z274 78)⟩,⟨(R Z1206 u32 32),Z5310,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z6434 u110 110),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u57 Z2947 57),(R Z7128 u94 94),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4306 u26 26),(R Z7728 u110 110),(R u4 Z555 4)⟩,⟨(R (R Z1419 u27 27) u32 32),Z5555,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2350,(R Z6694 u110 110),Z2350,Z2350⟩,⟨(R Z3182 u64 64),(R Z7245 u47 47),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u65 Z851 65),Z4632,(R (R Z7827 u47 47) u110 110),(R u65 Z851 65)⟩,⟨(R u1 Z1672 1),Z5837,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2671,(R Z6860 u47 47),Z2671,Z2671⟩,⟨Z3427,(R Z7367 u47 47),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3763,Z7507,(R u4 Z147 4)⟩,⟨Z1118,Z5176,Z1118,Z1118⟩,⟨(R u103 Z2014 103),(R Z6232 u64 64),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7010 u104 104),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4176,(R Z7650 u94 94),(R u4 Z347 4)⟩,⟨(R u57 Z1254 57),(R (R Z5357 u26 26) u114 114),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2228,Z6506,Z2228,Z2228⟩,⟨(R u121 Z3026 121),(R (R Z7160 u47 47) u104 104),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4396,(R (R Z7753 u64 64) u94 94),(R u68 Z592 68)⟩,⟨Z1452,(R Z5576 u114 114),Z1452,Z1452⟩,⟨(R Z2450 u79 79),(R Z6758 u104 104),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3247,(R Z7264 u64 64),Z3247,Z3247⟩⟩,⟨⟨Z930,Z4668,(R (R Z7845 u64 64) u110 110),Z930⟩,⟨(R Z1787 u39 39),Z5865,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2713 u114 114),(R Z6883 u64 64),(R Z2713 u114 114),(R Z2713 u114 114)⟩,⟨Z3536,(R Z7407 u110 110),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3828,(R Z7536 u47 47),(R u68 Z166 68)⟩,⟨Z1152,(R Z5207 u26 26),Z1152,Z1152⟩,⟨Z2046,Z6304,Z2046,Z2046⟩,⟨(R Z2906 u104 104),Z7038,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u65 Z418 65),Z4236,(R (R Z7675 u47 47) u104 104),(R u65 Z418 65)⟩,⟨(R Z1336 u94 94),(R Z5394 u26 26),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2266 u42 42),(R (R Z6566 u64 64) u94 94),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3084,(R Z7184 u110 110),Z3084,Z3084⟩⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),Z4488,(R Z7770 u104 104),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,⟨Z1553,(R Z5694 u114 114),Z1553,Z1553⟩,⟨(R Z2503 u110 110),(R Z6800 u104 104),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨(R u96 Z3308 96),(R (R Z7289 u64 64) u110 110),(R u96 Z3308 96),(R u96 Z3308 96)⟩⟩,⟨⟨(R u4 Z973 4),Z4696,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1827 4),(R Z6020 u47 47),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2738 117),(R Z6913 u110 110),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3596,Z7435,Z3596,Z3596⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34476 ok34476)
