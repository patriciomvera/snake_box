import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s37740 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227961) (lf 114359142055956) (lf 90117)) (node (lf 10847144904496058220550) (lf 1144016568994218042) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8486466157489704943750) (lf 8486466139891008454702) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789404841) (lf 1022399588180606988) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1646745) (lf 3408231) (lf 990896377800671264) (lf 1646745)) (node (lf 91277957880799342247591950) (lf 136350046027820) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 53331750412365) (lf 9298194940028278063156) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194343) (lf 15235252284) (lf 16175194343) (lf 16175194343))) (node (node (lf 1812127763) (lf 125354929856612) (lf 8117504242315940200504) (lf 1812127763)) (node (lf 103916265447589) (lf 1135024764445753430) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108004270019068054) (lf 1008908577555447866) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16980582645) (lf 7969822179145682452492) (lf 16980582645) (lf 16980582645))) (node (node (lf 6241394715) (lf 1008905281637974068) (lf 6241394715) (lf 6241394715)) (node (lf 139100906021045) (lf 1144027563506122796) (lf 139100906021045) (lf 139100906021045)) (node (lf 12986944728738600452128) (lf 8486466157483194499150) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 115457101795695841518534718) (lf 7305793436785970806798) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1597575) (lf 3342661) (lf 103364159832086) (lf 1597575)) (node (lf 3825541157) (lf 1144027563976278094) (lf 3825541157) (lf 3825541157)) (node (lf 14027399365) (lf 9298276001523035996206) (lf 14027399365) (lf 14027399365)) (node (lf 909421) (lf 15234875406) (lf 909421) (lf 909421))) (node (node (lf 1155085) (lf 3457393) (lf 770080) (lf 1155085)) (node (lf 8781505959233624260750) (lf 837768497341087796) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 132505178595473) (lf 139650460008506) (lf 132505178595473) (lf 132505178595473)) (node (lf 13577312605488510795824) (lf 639588115048153100) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 810731505810817156) (lf 98964972404780) (lf 936852082894962748) (lf 810731505810817156)) (node (lf 66524279119913) (lf 1144052854421438588) (lf 66524279119913) (lf 66524279119913)) (node (lf 136903762043033) (lf 9371909862027747311674) (lf 136903762043033) (lf 136903762043033)) (node (lf 16712130775) (lf 8560172032700990390284) (lf 16712130775) (lf 16712130775))) (node (node (lf 6241624077) (lf 12482723847) (lf 6241624077) (lf 6241624077)) (node (lf 1144019321196232862) (lf 1135039055815114796) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 57731139018789) (lf 9372026966613175435342) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293449) (lf 8117261028144852451348) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1613957) (lf 3260753) (lf 8117414153830718210074) (lf 1613957)) (node (lf 1400875) (lf 1080989263820882020) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 8855274923874838855732) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958091) (lf 124806918242336) (lf 1958091) (lf 1958091))) (node (node (lf 113810124972175) (lf 3506553) (lf 127554355527716) (lf 113810124972175)) (node (lf 16174686353) (lf 15436333158) (lf 16174686353) (lf 16174686353)) (node (lf 1728707) (lf 138552290541646) (lf 1728707) (lf 1728707)) (node (lf 958563) (lf 7674512144379207122956) (lf 958563) (lf 958563))) (node (node (lf 1677910037) (lf 126450682658821) (lf 118760007204926) (lf 1677910037)) (node (lf 33539064487979) (lf 1080962874132037676) (lf 33539064487979) (lf 33539064487979)) (node (lf 1810525) (lf 1008919572671742028) (lf 1810525) (lf 1810525)) (node (lf 136905641107641) (lf 666610816484802574) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 6509830161) (lf 15033491552) (lf 6509830161) (lf 6509830161)) (node (lf 14161584323) (lf 113261375242286) (lf 14161584323) (lf 14161584323)) (node (lf 57731273252903) (lf 9372026971011221946454) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522845) (lf 90169885884436) (lf 3522845) (lf 3522845)))) (node (node (node (lf 598021) (lf 3277151) (lf 855775192826560544) (lf 598021)) (node (lf 26941055082509) (lf 1144046255673950320) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232104501263) (lf 8486466143189543338036) (lf 52232104501263) (lf 52232104501263)) (node (lf 7315497005) (lf 1022425978204897318) (lf 7315497005) (lf 7315497005))) (node (node (lf 2214731789) (lf 3539327) (lf 103365904662576) (lf 2214731789)) (node (lf 33538661834789) (lf 131951999451212) (lf 33538661834789) (lf 33538661834789)) (node (lf 52232775721031) (lf 131956697071716) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023603) (lf 936825693675978764) (lf 2023603) (lf 2023603))) (node (node (lf 972878684850667668) (lf 1026916381478387758) (lf 118760544075846) (lf 972878684850667668)) (node (lf 855787295844155546) (lf 927843783054671916) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 69825364418639) (lf 1135030259721961548) (lf 69825364418639) (lf 69825364418639)) (node (lf 114852565098911132447113276) (lf 7010510423617259749390) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 29140078370853) (lf 17046683653) (lf 29140078370853) (lf 29140078370853)) (node (lf 56630151028807) (lf 927837185985052718) (lf 56630151028807) (lf 56630151028807)) (node (lf 66528037642343) (lf 9371981942711529554020) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440941) (lf 103364025614356) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 155659) (lf 3391803) (lf 9932881940) (lf 155659)) (node (lf 127005338427555) (lf 125353251864652) (lf 127005338427555) (lf 127005338427555)) (node (lf 5973286983) (lf 9371909855430677545006) (lf 5973286983) (lf 5973286983)) (node (lf 132506789388489) (lf 1022408384273760268) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 2885787659) (lf 3228009) (lf 891820483057057824) (lf 2885787659)) (node (lf 97318524510351) (lf 11678236718) (lf 97318524510351) (lf 97318524510351)) (node (lf 62128917192781) (lf 9298276004821570879540) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114718439) (lf 124807858077766) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161191059) (lf 131951999623280) (lf 12348801080) (lf 14161191059)) (node (lf 134702591025317) (lf 1144037461258649696) (lf 134702591025317) (lf 134702591025317)) (node (lf 1777753) (lf 1135009369000869946) (lf 1777753) (lf 1777753)) (node (lf 16980549813) (lf 8117414146134136815628) (lf 16980549813) (lf 16980549813))) (node (node (lf 4093861901) (lf 1035926879268028468) (lf 4093861901) (lf 4093861901)) (node (lf 69823216705583) (lf 1117010363385823276) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101296856) (lf 9371909873022863589454) (lf 15101296856) (lf 15101296856)) (node (lf 17114710206) (lf 108861181181966) (lf 17114710206) (lf 17114710206)))) (node (node (node (lf 1335443) (lf 3342663) (lf 120956346138646) (lf 1335443)) (node (lf 7046897705) (lf 1026938371845161046) (lf 7046897705) (lf 7046897705)) (node (lf 15638077641) (lf 117659824472116) (lf 15638077641) (lf 15638077641)) (node (lf 909411) (lf 1022418280415428628) (lf 909411) (lf 909411))) (node (node (lf 5167751181) (lf 3359091) (lf 7010555471708161441828) (lf 5167751181)) (node (lf 62125695688721) (lf 1026919681690992692) (lf 62125695688721) (lf 62125695688721)) (node (lf 1008921229322158224) (lf 15301640268) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 132507191877809) (lf 7674485122781442850828) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1252013892092182534) (lf 102258474057733) (lf 118759872987196) (lf 1252013892092182534)) (node (lf 11511308765289616048152) (lf 927837185984806956) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1008925627905540248) (lf 9371954898024021098554) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1144050661371723990) (lf 108861046964236) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 10478164998020239884300) (lf 622599) (lf 10478164998020239884300) (lf 10478164998020239884300)) (node (lf 12685090993) (lf 1144052852273938476) (lf 12685090993) (lf 12685090993)) (node (lf 107598678076771388835266596) (lf 8855446079352376918102) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244303) (lf 828743699054985236) (lf 3244303) (lf 3244303)))) (node (node (node (lf 581639) (lf 3424597) (lf 8117450182627737239578) (lf 581639)) (node (lf 3959775267) (lf 1144039658134208517) (lf 3959775267) (lf 3959775267)) (node (lf 100344827939109294114947140) (lf 1008905279020564532) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1663147) (lf 124809065988128) (lf 1663147) (lf 1663147))) (node (node (lf 113811198697611) (lf 3391869) (lf 103365233573926) (lf 113811198697611)) (node (lf 3557187619) (lf 17046945918) (lf 3557187619) (lf 3557187619)) (node (lf 5570600981) (lf 126458199326806) (lf 5570600981) (lf 5570600981)) (node (lf 974931) (lf 81373255860236) (lf 974931) (lf 974931))) (node (node (lf 2214797333) (lf 136347495268357) (lf 891820484667686980) (lf 2214797333)) (node (lf 94905178124558541550665754) (lf 12482723884) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057741) (lf 1117005965339246668) (lf 68725987057741) (lf 68725987057741)) (node (lf 1121531563521802424) (lf 7305586271203111387150) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 3422855203) (lf 15301927012) (lf 3422855203) (lf 3422855203)) (node (lf 1613893) (lf 126455514972206) (lf 1613893) (lf 1613893)) (node (lf 108203214782563297027211302) (lf 8855464099248444571744) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3326241) (lf 7010555462912068419604) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1187975) (lf 3408225) (lf 972874282441244704) (lf 1187975)) (node (lf 90673421238059478307651620) (lf 1144050653854679160) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912858300615) (lf 9371909858729212428340) (lf 114912858300615) (lf 114912858300615)) (node (lf 138554573168868) (lf 1022420481317765168) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 5436088337) (lf 10604306476) (lf 107763951239216) (lf 5436088337)) (node (lf 31339638464533) (lf 963883580558852174) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151174) (lf 131956831289446) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1108019663920054450) (lf 9395503116) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1270046982567772170) (lf 1116988373152940037) (lf 118761215164496) (lf 1270046982567772170)) (node (lf 33539064504365) (lf 1080966172666970156) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332690051161) (lf 1117018059967332428) (lf 53332690051161) (lf 53332690051161)) (node (lf 139104597410012) (lf 8560081961807954444302) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 88255274378863047984037892) (lf 102259682131973) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821732469624815622) (lf 1080959575597350958) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500738633) (lf 9372063007504822370404) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457327) (lf 8117423157731438084116) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522875) (lf 10066591766) (lf 77978150488493595035746308)) (node (lf 1035923583082487942) (lf 136347495530501) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7047028805) (lf 8486529190285791756334) (lf 7047028805) (lf 7047028805)) (node (lf 136905372803273) (lf 1022431474018287628) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10403029131) (lf 3391851) (lf 990900775847247904) (lf 10403029131)) (node (lf 131403519221903) (lf 963865988372807726) (lf 131403519221903) (lf 131403519221903)) (node (lf 101553310987325458780586000) (lf 113262180548666) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114718383) (lf 1044959922616074328) (lf 17114718383) (lf 17114718383))) (node (node (lf 12013756563) (lf 138549069316101) (lf 8560145037491505184828) (lf 12013756563)) (node (lf 134702322458773) (lf 1144039660281905252) (lf 134702322458773) (lf 134702322458773)) (node (lf 8120967257) (lf 8855364999165921312826) (lf 8120967257) (lf 8120967257)) (node (lf 8523817079) (lf 7305766414088694906892) (lf 8523817079) (lf 8523817079))) (node (node (lf 4093911061) (lf 1116991672560844852) (lf 4093911061) (lf 4093911061)) (node (lf 12819325087) (lf 1135030259721961516) (lf 12819325087) (lf 12819325087)) (node (lf 827491) (lf 9298167932724164952142) (lf 827491) (lf 827491)) (node (lf 3416479) (lf 127552879132686) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1089541) (lf 3457357) (lf 972862187813208090) (lf 1089541)) (node (lf 15637749927) (lf 1117010364392734806) (lf 15637749927) (lf 15637749927)) (node (lf 5167996995) (lf 131953475846196) (lf 5167996995) (lf 5167996995)) (node (lf 811051) (lf 9932922900) (lf 811051) (lf 811051))) (node (node (lf 9664831620) (lf 3506547) (lf 103365099356196) (lf 9664831620)) (node (lf 11216124826914795094032) (lf 1135006072748081204) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1080987069898621072) (lf 16912449612) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 132506789224625) (lf 5682263784414951669772) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 118208171548823) (lf 5100634119) (lf 12617236540) (lf 118208171548823)) (node (lf 136901614280873) (lf 1135002771930857516) (lf 136901614280873) (lf 136901614280873)) (node (lf 1117015867454455960) (lf 9298185936127558189114) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 13872496543863466164280) (lf 118756651761676) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 105014031999119) (lf 13825064967) (lf 105014031999119) (lf 105014031999119)) (node (lf 12752224432) (lf 7600869301964008489006) (lf 12752224432) (lf 12752224432)) (node (lf 128108474179749) (lf 9150611998930776129622) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227927) (lf 936830091722489876) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1630343) (lf 3359063) (lf 118757591285786) (lf 1630343)) (node (lf 11745452171) (lf 1080990363332509798) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114897932) (lf 1135006070465986612) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8389533805) (lf 1859616) (lf 8389533805) (lf 8389533805))) (node (node (lf 7600842263877932630150) (lf 3506557) (lf 104464745218086) (lf 7600842263877932630150)) (node (lf 12148170915) (lf 1080966175754420282) (lf 12148170915) (lf 12148170915)) (node (lf 6241689621) (lf 139652339056726) (lf 6241689621) (lf 6241689621)) (node (lf 679987) (lf 6936669403027247153164) (lf 679987) (lf 679987))) (node (node (lf 5972959257) (lf 139646903238700) (lf 114362363281476) (lf 5972959257)) (node (lf 105016045559987) (lf 15033172012) (lf 105016045559987) (lf 105016045559987)) (node (lf 761933) (lf 1026938369496236108) (lf 761933) (lf 761933)) (node (lf 1024123) (lf 936826793187606542) (lf 1024123) (lf 1024123))) (node (node (lf 12013838499) (lf 16107044871) (lf 12013838499) (lf 12013838499)) (node (lf 97926681079912863791333380) (lf 139649654702126) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266394310) (lf 9150621011627589025888) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3326245) (lf 7969822183543728963604) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1187973) (lf 3514795) (lf 12348489760) (lf 1187973)) (node (lf 90673421238059478307602444) (lf 98966650126380) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 113813078204559) (lf 9298167918430513791028) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584211023) (lf 1022435875017654328) (lf 7584211023) (lf 7584211023))) (node (node (lf 14026940559) (lf 1294341) (lf 120958090969136) (lf 14026940559)) (node (lf 93091568025196665124454420) (lf 1117005967889727566) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311441748119) (lf 136355548954736) (lf 119311441748119) (lf 119311441748119)) (node (lf 991349) (lf 90169349013516) (lf 991349) (lf 991349))) (node (node (lf 10671579275) (lf 12080021509) (lf 120960775323736) (lf 10671579275)) (node (lf 68723570860077) (lf 113254932774956) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690018337) (lf 1135033558256894028) (lf 53332690018337) (lf 53332690018337)) (node (lf 1139544861982818492) (lf 101164599672846) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 125906229469349) (lf 1026922978548154426) (lf 125906229469349) (lf 125906229469349)) (node (lf 118211393151171) (lf 8265069182209072152622) (lf 118211393151171) (lf 118211393151171)) (node (lf 108807751456828358694338600) (lf 9298276032309361573990) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3309873) (lf 8117450179329202356244) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 7969822184643240591382) (lf 1597573)) (node (lf 3288670247) (lf 963883579015348302) (lf 3288670247) (lf 3288670247)) (node (lf 13490512069) (lf 9298194936729743179822) (lf 13490512069) (lf 13490512069)) (node (lf 8855486620552901755048) (lf 15234859020) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11476787339) (lf 3285391) (lf 13959299104) (lf 11476787339)) (node (lf 8781505959783715651750) (lf 1116988375703683118) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709085573321) (lf 126456320278586) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129454063665) (lf 14764761180) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 204821) (lf 139648580960263) (lf 107764756545596) (lf 204821)) (node (lf 9002839869819446395028) (lf 1117024659587399792) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709622509769) (lf 8265105217603160948794) (lf 123709622509769) (lf 123709622509769)) (node (lf 8523800663) (lf 8560145011103226118156) (lf 8523800663) (lf 8523800663))) (node (node (lf 6241624097) (lf 1144013270325116980) (lf 6241624097) (lf 6241624097)) (node (lf 17114325151) (lf 1117019159478976556) (lf 17114325151) (lf 17114325151)) (node (lf 1892579) (lf 9298194954321929224270) (lf 1892579) (lf 1892579)) (node (lf 3178761) (lf 82473304375316) (lf 3178761) (lf 3178761)))) (node (node (node (lf 565253) (lf 3408207) (lf 6936714446720102334490) (lf 565253)) (node (lf 12416589993) (lf 1080987064931844192) (lf 12416589993) (lf 12416589993)) (node (lf 13893197963) (lf 7600896326860307644468) (lf 13893197963) (lf 13893197963)) (node (lf 1941731) (lf 124804636852246) (lf 1941731) (lf 1941731))) (node (node (lf 81605370723237347941498886) (lf 3408249) (lf 107763145932836) (lf 81605370723237347941498886)) (node (lf 11879702673) (lf 13825720398) (lf 11879702673) (lf 11879702673)) (node (lf 679955) (lf 125358150811726) (lf 679955) (lf 679955)) (node (lf 1085498367919390896) (lf 6936642381429482881036) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 963853893275631750) (lf 123151745122309) (lf 107764890763326) (lf 963853893275631750)) (node (lf 1116994424494424216) (lf 98961147199532) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 14765670554) (lf 9372026955618059157562) (lf 14765670554) (lf 14765670554)) (node (lf 136905775456473) (lf 127552744914956) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 104464276209806) (lf 14362001415) (lf 104464276209806) (lf 104464276209806)) (node (lf 4765294659) (lf 8855247898978539700270) (lf 4765294659) (lf 4765294659)) (node (lf 8707908163813707907236) (lf 9298194958719975735382) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3162395) (lf 9932374036) (lf 3162395) (lf 3162395)))) (node (node (node (lf 598023) (lf 3227993) (lf 127553684439066) (lf 598023)) (node (lf 26941055131685) (lf 1144040757645852677) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232238784583) (lf 8855364995867386429492) (lf 52232238784583) (lf 52232238784583)) (node (lf 7315693645) (lf 1022424878559035428) (lf 7315693645) (lf 7315693645))) (node (node (lf 1140973581) (lf 3408255) (lf 11140841510) (lf 1140973581)) (node (lf 837768498751226002) (lf 113260301500492) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 12544308438262711205908) (lf 136354475212896) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 2007251) (lf 84671790792716) (lf 2007251) (lf 2007251))) (node (node (lf 14563877015) (lf 11677319173) (lf 13154107460) (lf 14563877015)) (node (lf 105015911276699) (lf 16643981356) (lf 105015911276699) (lf 105015911276699)) (node (lf 16913268957) (lf 1144031961552699468) (lf 16913268957) (lf 16913268957)) (node (lf 14020088513050675347548) (lf 9529720846) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8338730055520019054755) (lf 16912449541) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125357547602052) (lf 8412553062806469427246) (lf 125357547602052) (lf 125357547602052)) (node (lf 9076870067985174806694) (lf 9372063005305799114848) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309863) (lf 7674692292762348781588) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1253521) (lf 3457381) (lf 12616957984) (lf 1253521)) (node (lf 26941189316623) (lf 113260301500460) (lf 26941189316623) (lf 26941189316623)) (node (lf 1071971074416656526) (lf 9150611980239078457396) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 7449927727) (lf 1022431477239513148) (lf 7449927727) (lf 7449927727))) (node (node (lf 936845489248256140) (lf 102265185673274) (lf 7231979461982978293816) (lf 936845489248256140)) (node (lf 101716973740181) (lf 1026938373388664918) (lf 101716973740181) (lf 101716973740181)) (node (lf 118211661586583) (lf 139654620758136) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389566517) (lf 7674638245168773726220) (lf 8389566517) (lf 8389566517))) (node (node (lf 837756402512576650) (lf 98961147199493) (lf 14764720220) (lf 837756402512576650)) (node (lf 8389107765) (lf 131948912148524) (lf 8389107765) (lf 8389107765)) (node (lf 53332555735073) (lf 1144046255204073548) (lf 53332555735073) (lf 53332555735073)) (node (lf 14093884496544902529118) (lf 8560136005003482988558) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1026919682161262724) (lf 1135009369000722437) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7896134315035445444742) (lf 9150512897748741242926) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835916005) (lf 9372081028500401651824) (lf 136904835916005) (lf 136904835916005)) (node (lf 3473717) (lf 8117459186528457113620) (lf 3473717) (lf 3473717)))))) (node (node (node (node (node (lf 155653) (lf 3277113) (lf 118757188632596) (lf 155653)) (node (lf 10847144907794660253702) (lf 117653516156933) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1646665) (lf 8855401021365870575662) (lf 1646665) (lf 1646665)) (node (lf 136904835915977) (lf 1022401787203895308) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1646761) (lf 3424615) (lf 104459913379872) (lf 1646761)) (node (lf 91277957943850287122169870) (lf 138549069316140) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62127843434573) (lf 9371981916323250487348) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114734831) (lf 15235268670) (lf 17114734831) (lf 17114734831))) (node (node (lf 10134659219) (lf 126454441230341) (lf 114361557975096) (lf 10134659219)) (node (lf 103916265447573) (lf 1144031963700510806) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076770979996205891734) (lf 1026922976333365306) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712114405) (lf 101164465455116) (lf 16712114405) (lf 16712114405))) (node (node (lf 1812111373) (lf 1026919677798285317) (lf 1812111373) (lf 1812111373)) (node (lf 16980091061) (lf 1008923970718318636) (lf 16980091061) (lf 16980091061)) (node (lf 123709890961617) (lf 8855401038958056620110) (lf 123709890961617) (lf 123709890961617)) (node (lf 17114775790) (lf 7674728318260832927758) (lf 17114775790) (lf 17114775790)))) (node (node (node (lf 1204363) (lf 3162439) (lf 104463671476246) (lf 1204363)) (node (lf 7046766629) (lf 1144027564110495822) (lf 7046766629) (lf 7046766629)) (node (lf 14564270277) (lf 102266661453876) (lf 14564270277) (lf 14564270277)) (node (lf 893027) (lf 1022401787740766228) (lf 893027) (lf 893027))) (node (node (lf 5167489035) (lf 3482023) (lf 15570108448) (lf 5167489035)) (node (lf 1450033) (lf 98966650322996) (lf 1450033) (lf 1450033)) (node (lf 132506252353737) (lf 13825065036) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312604388730732592) (lf 6124958620587021942796) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 98966046916740) (lf 360453) (lf 114361826410556) (lf 98966046916740)) (node (lf 66524279119897) (lf 810743593928343596) (lf 66524279119897) (lf 66524279119897)) (node (lf 136904298930377) (lf 8412724206189379584058) (lf 136904298930377) (lf 136904298930377)) (node (lf 17114783975) (lf 107761535320076) (lf 17114783975) (lf 17114783975))) (node (node (lf 10478164998020239933460) (lf 12483354682) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 12819341497) (lf 1144046255204073516) (lf 12819341497) (lf 12819341497)) (node (lf 107598678076773038304280644) (lf 9298276019115222040654) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326217) (lf 693635712783958036) (lf 3326217) (lf 3326217)))) (node (node (node (lf 122887) (lf 3342673) (lf 846761398649716762) (lf 122887)) (node (lf 3154485291) (lf 1117018059967332357) (lf 3154485291) (lf 3154485291)) (node (lf 51132458688525) (lf 9297996781644673400884) (lf 51132458688525) (lf 51132458688525)) (node (lf 1958059) (lf 124807186710560) (lf 1958059) (lf 1958059))) (node (node (lf 113811198713999) (lf 3187075) (lf 96768163708966) (lf 113811198713999)) (node (lf 1080961229026295952) (lf 16107421808) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1728659) (lf 139651802185806) (lf 1728659) (lf 1728659)) (node (lf 958547) (lf 7969660049559096819724) (lf 958547) (lf 958547))) (node (node (lf 2214797335) (lf 126450682658823) (lf 12751454270) (lf 2214797335)) (node (lf 34638576115755) (lf 1116991671687872556) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510321741) (lf 1026933971449659468) (lf 6510321741) (lf 6510321741)) (node (lf 136904835801273) (lf 8559955861018387841038) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1297089471455625232) (lf 15301640197) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 13624729795) (lf 117659421818926) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798918) (lf 9372062999808240975958) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178785) (lf 6494001592850987663380) (lf 3178785) (lf 3178785)))) (node (node (node (lf 598033) (lf 3318163) (lf 11140382752) (lf 598033)) (node (lf 33538393350157) (lf 1135043453861691397) (lf 33538393350157) (lf 33538393350157)) (node (lf 100949364644900102929465414) (lf 8855401024664405458996) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175177957) (lf 1022435873809694758) (lf 16175177957) (lf 16175177957))) (node (node (lf 3288473613) (lf 8925839367) (lf 7231979457584931782704) (lf 3288473613)) (node (lf 29140480991253) (lf 136350046027852) (lf 29140480991253) (lf 29140480991253)) (node (lf 52232775720983) (lf 136354743648356) (lf 52232775720983) (lf 52232775720983)) (node (lf 1859795) (lf 972854491231813644) (lf 1859795) (lf 1859795))) (node (node (lf 1269787) (lf 1035923578652311557) (lf 13288325190) (lf 1269787)) (node (lf 846779546229620890) (lf 963872580610506796) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1576312652513853518) (lf 1144037459110920268) (lf 1576312652513853518) (lf 1576312652513853518)) (node (lf 14020088509751603462204) (lf 8560036925811680657422) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 55528894308389) (lf 17046741118) (lf 55528894308389) (lf 55528894308389)) (node (lf 56630687948871) (lf 963865983540887598) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454243881) (lf 9298240002412830916708) (lf 62129454243881) (lf 62129454243881)) (node (lf 3457325) (lf 7231979442191768993812) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 286731) (lf 3440955) (lf 127553281785876) (lf 286731)) (node (lf 783718705347707014) (lf 126450682920965) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7047028807) (lf 8412724199592309817390) (lf 7047028807) (lf 7047028807)) (node (lf 132506789388457) (lf 1022420478901846028) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 5033271307) (lf 3309929) (lf 936856480001851424) (lf 5033271307)) (node (lf 105015240155303) (lf 837765198806204462) (lf 105015240155303) (lf 105015240155303)) (node (lf 53331750395921) (lf 9372062981116543303732) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040911055) (lf 15235334214) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403111059) (lf 131951999639664) (lf 127555697705016) (lf 10403111059)) (node (lf 134702591025301) (lf 1035953269224816740) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510288983) (lf 1144016568389828666) (lf 6510288983) (lf 6510288983)) (node (lf 16443547829) (lf 846753702068322316) (lf 16443547829) (lf 16443547829))) (node (node (lf 6241345549) (lf 1080962874132037637) (lf 6241345549) (lf 6241345549)) (node (lf 174826577149998) (lf 1135024762163740716) (lf 174826577149998) (lf 174826577149998)) (node (lf 15101296848) (lf 8412724217184495861838) (lf 15101296848) (lf 15101296848)) (node (lf 140204243271870) (lf 114358739402766) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 1597587) (lf 3375437) (lf 10067099670) (lf 1597587)) (node (lf 11342766245) (lf 1035945568885194757) (lf 11342766245) (lf 11342766245)) (node (lf 15638143177) (lf 123157382692916) (lf 15638143177) (lf 15638143177)) (node (lf 909387) (lf 1022420479438716948) (lf 909387) (lf 909387))) (node (node (lf 81000834017446539126980612) (lf 3391859) (lf 96768029491236) (lf 81000834017446539126980612)) (node (lf 62125695672361) (lf 1035926880945750068) (lf 62125695672361) (lf 62125695672361)) (node (lf 1080978823360086160) (lf 15435874380) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 132507057856721) (lf 7969633027961332547596) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10256777027746147745798) (lf 102263507337260) (lf 990895278423507004) (lf 10256777027746147745798)) (node (lf 12416622761) (lf 963865983540641836) (lf 12416622761) (lf 12416622761)) (node (lf 1117015867454570648) (lf 8486529196882861523002) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 2039929) (lf 8117504218126684389388) (lf 2039929) (lf 2039929))) (node (node (lf 87421577519247) (lf 1105996) (lf 87421577519247) (lf 87421577519247)) (node (lf 104466222612656) (lf 98967723868206) (lf 104466222612656) (lf 104466222612656)) (node (lf 134706081112293) (lf 9298167937122211463254) (lf 134706081112293) (lf 134706081112293)) (node (lf 3260687) (lf 846758097832902676) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1171591) (lf 3473749) (lf 107762474844186) (lf 1171591)) (node (lf 90067113590792198824411146) (lf 1144039658604183652) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100344237589254090412032012) (lf 1026919677798481972) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1071986468854513834) (lf 6644547616) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 113811198828687) (lf 3416479) (lf 7231979452087373643814) (lf 113811198828687)) (node (lf 3959840803) (lf 102265185206330) (lf 3959840803) (lf 3959840803)) (node (lf 6241853509) (lf 131955757547606) (lf 6241853509) (lf 6241853509)) (node (lf 974899) (lf 8117243009348296425484) (lf 974899) (lf 974899))) (node (node (lf 3825410069) (lf 136348368306220) (lf 108864805060676) (lf 3825410069)) (node (lf 94905178124558541550600218) (lf 622636) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510321741) (lf 1135020364117164108) (lf 6510321741) (lf 6510321741)) (node (lf 9187586568371679461560) (lf 82472901722126) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 2886000675) (lf 15436128358) (lf 2886000675) (lf 2886000675)) (node (lf 5167980613) (lf 131953073193006) (lf 5167980613) (lf 5167980613)) (node (lf 128108608413863) (lf 9298185957018279116896) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178789) (lf 7305703368091958116372) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1253511) (lf 3440993) (lf 11811553312) (lf 1253511)) (node (lf 90673421184014633310388236) (lf 1144052852743716988) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 114912858300559) (lf 8412724202890844700724) (lf 114912858300559) (lf 114912858300559)) (node (lf 1957999) (lf 1022431476434206768) (lf 1957999) (lf 1957999))) (node (node (lf 5436219409) (lf 95668115906606) (lf 108863462883376) (lf 5436219409)) (node (lf 33538661720085) (lf 1008919576832639054) (lf 33538661720085) (lf 33538661720085)) (node (lf 103367511432038939215151126) (lf 136354877866086) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007157) (lf 6936714439023520940044) (lf 2007157) (lf 2007157))) (node (node (lf 102815008776339) (lf 1116988374025961518) (lf 120960238452816) (lf 102815008776339)) (node (lf 4094124085) (lf 1116994970222805036) (lf 4094124085) (lf 4094124085)) (node (lf 53332690051153) (lf 1135032458745249868) (lf 53332690051153) (lf 53332690051153)) (node (lf 139104597409980) (lf 96766553096206) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 88255274414891845003001860) (lf 102263507484730) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217821735768226848774) (lf 1116988373153185838) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500738601) (lf 9372081021903331885156) (lf 66527500738601) (lf 66527500738601)) (node (lf 3178801) (lf 855765299369590804) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1138821) (lf 3162431) (lf 7305658333195195957270) (lf 1138821)) (node (lf 1035923583015338118) (lf 136348368306252) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5973352521) (lf 9298185929530488422446) (lf 5973352521) (lf 5973352521)) (node (lf 136905372803241) (lf 124803965763596) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11476770955) (lf 3457387) (lf 108857959956512) (lf 11476770955)) (node (lf 105015105904807) (lf 1008901984646594606) (lf 105015105904807) (lf 105015105904807)) (node (lf 101553901283135817486237712) (lf 117660227125306) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16040714415) (lf 14496325720) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161240211) (lf 138549069316103) (lf 104466221613116) (lf 14161240211)) (node (lf 6936804533563976614036) (lf 1117019162029260902) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8120901705) (lf 9150512904345811009594) (lf 8120901705) (lf 8120901705)) (node (lf 8121147495) (lf 7674701295563557027852) (lf 8121147495) (lf 8121147495))) (node (node (lf 6241394709) (lf 1116991671687872519) (lf 6241394709) (lf 6241394709)) (node (lf 17114325179) (lf 1144037459110920236) (lf 17114325179) (lf 17114325179)) (node (lf 843875) (lf 8486529207877977800782) (lf 843875) (lf 843875)) (node (lf 3449251) (lf 675621310113693716) (lf 3449251) (lf 3449251)))) (node (node (node (lf 106501) (lf 3490125) (lf 990876586591125530) (lf 106501)) (node (lf 11879653541) (lf 1144031962157006934) (lf 11879653541) (lf 11879653541)) (node (lf 5167996939) (lf 138550545711156) (lf 5167996939) (lf 5167996939)) (node (lf 614443) (lf 15234924564) (lf 614443) (lf 614443))) (node (node (lf 1171471) (lf 3539315) (lf 7231979450987862016036) (lf 1171471)) (node (lf 11216124826914660876304) (lf 1144013272002838580) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1728595) (lf 17046683724) (lf 1728595) (lf 1728595)) (node (lf 1085498367919587536) (lf 666609712812425228) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 118208171532435) (lf 9060319276) (lf 127555966140476) (lf 118208171532435)) (node (lf 136901614280857) (lf 1144009971319816236) (lf 136901614280857) (lf 136901614280857)) (node (lf 14832787611) (lf 9371972912422530613306) (lf 14832787611) (lf 14832787611)) (node (lf 13872496543863466033208) (lf 990868890144440332) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 855771350710796430) (lf 13825531982) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12752191664) (lf 7896017207143898185774) (lf 12752191664) (lf 12752191664)) (node (lf 134705543946405) (lf 9371972927815693402198) (lf 134705543946405) (lf 134705543946405)) (node (lf 3277079) (lf 972858889278324756) (lf 3277079) (lf 3277079)))) (node (node (node (lf 139271) (lf 3408215) (lf 990876586725834778) (lf 139271)) (node (lf 12550758563) (lf 1117019159478976517) (lf 12550758563) (lf 12550758563)) (node (lf 1695823) (lf 1144013269854945332) (lf 1695823) (lf 1695823)) (node (lf 7584194637) (lf 1022408385884373028) (lf 7584194637) (lf 7584194637))) (node (node (lf 7600842271574581174406) (lf 3539325) (lf 114360350015526) (lf 7600842271574581174406)) (node (lf 12148170899) (lf 1116994972773449786) (lf 12148170899) (lf 12148170899)) (node (lf 7852302357) (lf 125359358771296) (lf 7852302357) (lf 7852302357)) (node (lf 111830139851395718072385586) (lf 7969687071156861091852) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5973155865) (lf 139646432804871) (lf 118760409858116) (lf 5973155865)) (node (lf 105016045559963) (lf 15301640236) (lf 105016045559963) (lf 105016045559963)) (node (lf 1024093) (lf 1080981565829988428) (lf 1024093) (lf 1024093)) (node (lf 1040507) (lf 972855590743441422) (lf 1040507) (lf 1040507))) (node (node (lf 11476983971) (lf 16644087928) (lf 11476983971) (lf 11476983971)) (node (lf 109964384813188) (lf 7600896323561772761134) (lf 109964384813188) (lf 109964384813188)) (node (lf 9076870068535266394278) (lf 9371981940512506298464) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3162407) (lf 101165002326036) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1253509) (lf 3375461) (lf 855787287454646304) (lf 1253509)) (node (lf 1433647) (lf 1294380) (lf 1433647) (lf 1433647)) (node (lf 131405532684431) (lf 9371954894725486215220) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584210991) (lf 15235219512) (lf 7584210991) (lf 7584210991))) (node (node (lf 11879456909) (lf 1294469) (lf 11811930160) (lf 11879456909)) (node (lf 93091568025198314593222676) (lf 1135020366399242318) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804250415303) (lf 138554572243056) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121131061) (lf 7010510422517748121612) (lf 8121131061) (lf 8121131061))) (node (node (lf 12550660251) (lf 12080685108) (lf 1044953867785846872) (lf 12550660251)) (node (lf 8389107771) (lf 117653516156972) (lf 8389107771) (lf 8389107771)) (node (lf 53332689952801) (lf 1144040757645852748) (lf 53332689952801) (lf 53332689952801)) (node (lf 2089087) (lf 7305757407988951777294) (lf 2089087) (lf 2089087))) (node (node (lf 810740302977712260) (lf 1080966174076698682) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 127007486173379) (lf 8412643134799017001006) (lf 127007486173379) (lf 127007486173379)) (node (lf 108807751488355205487591464) (lf 9372063008604333998182) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3375413) (lf 8560172037099036901396) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 101165136543766) (lf 1138823)) (node (lf 3825541159) (lf 1026933971449659397) (lf 3825541159) (lf 3825541159)) (node (lf 14027399367) (lf 9371981913024715604014) (lf 14027399367) (lf 14027399367)) (node (lf 9150634525732254580904) (lf 1022420479036063758) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 13624270987) (lf 3375473) (lf 14496235552) (lf 13624270987)) (node (lf 8781442908838841073806) (lf 1135002774213197870) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 132505178595529) (lf 131953878499386) (lf 132505178595529) (lf 132505178595529)) (node (lf 13577312605488510992464) (lf 127558583386206) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 434197) (lf 139648581034110) (lf 7674737350748855124028) (lf 434197)) (node (lf 9002857884217955877012) (lf 1135039058096914544) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 136904298930391) (lf 8412679170193105797178) (lf 136904298930391) (lf 136904298930391)) (node (lf 7986798679) (lf 104463000387596) (lf 7986798679) (lf 7986798679))) (node (node (lf 4093812749) (lf 1144013270459334708) (lf 4093812749) (lf 4093812749)) (node (lf 105015911243935) (lf 1135033558256893996) (lf 105015911243935) (lf 105015911243935)) (node (lf 1859779) (lf 9371981930616901648462) (lf 1859779) (lf 1859779)) (node (lf 3211529) (lf 693635708623208468) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1155205) (lf 3457359) (lf 90170288537626) (lf 1155205)) (node (lf 15637815465) (lf 1135030259721961477) (lf 15637815465) (lf 15637815465)) (node (lf 1663171) (lf 7896044232040197341236) (lf 1663171) (lf 1663171)) (node (lf 1941707) (lf 124804904779802) (lf 1941707) (lf 1941707))) (node (node (lf 9961593105863934074886) (lf 3424633) (lf 8117504231320823922724) (lf 9961593105863934074886)) (node (lf 16174686383) (lf 14362591318) (lf 16174686383) (lf 16174686383)) (node (lf 1761491) (lf 126457662455886) (lf 1761491) (lf 1761491)) (node (lf 1085498367650955440) (lf 7010429357724455305228) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 963857191877664902) (lf 123154362794028) (lf 891817186132803646) (lf 963857191877664902)) (node (lf 1531963) (lf 927840484519739436) (lf 1531963) (lf 1531963)) (node (lf 14765605018) (lf 9298276008120105762874) (lf 14765605018) (lf 14765605018)) (node (lf 136905775456441) (lf 666610812324053006) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 104464276177038) (lf 15033171973) (lf 104464276177038) (lf 104464276177038)) (node (lf 5033730115) (lf 9297969756748374245422) (lf 5033730115) (lf 5033730115)) (node (lf 9003056068993060733092) (lf 9371981935014948159574) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3440925) (lf 6936714443421567451156) (lf 3440925) (lf 3440925)))) (node (node (node (lf 139269) (lf 3277145) (lf 846766893925957664) (lf 139269)) (node (lf 33538124898341) (lf 1144040758250029158) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535523106831) (lf 9150512901047276126260) (lf 44535523106831) (lf 44535523106831)) (node (lf 7315693613) (lf 1044959919126413348) (lf 7315693613) (lf 7315693613))) (node (node (lf 2214731791) (lf 3441023) (lf 127554489745446) (lf 2214731791)) (node (lf 1482805) (lf 117658348077132) (lf 1482805) (lf 1482805)) (node (lf 12544308438262308438036) (lf 138553498501216) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 2007219) (lf 792710503452639244) (lf 2007219) (lf 2007219))) (node (node (lf 12416393365) (lf 11678031918) (lf 127556503011396) (lf 12416393365)) (node (lf 105015911211163) (lf 16912449580) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690001999) (lf 1026943867054456908) (lf 53332690001999) (lf 53332690001999)) (node (lf 14020088513050675347516) (lf 7010501416418004992014) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1351717) (lf 16912523388) (lf 1351717) (lf 1351717)) (node (lf 125357748953220) (lf 8855274920576303972398) (lf 125357748953220) (lf 125357748953220)) (node (lf 1908841) (lf 9372081019704308629600) (lf 1908841) (lf 1908841)) (node (lf 3162411) (lf 7969840197942238478356) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1384593) (lf 3506533) (lf 882809985133166624) (lf 1384593)) (node (lf 34637904994319) (lf 117658348077100) (lf 34637904994319) (lf 34637904994319)) (node (lf 1071971074416623758) (lf 9371972909123995729972) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8523735119) (lf 972880880249536572) (lf 8523735119) (lf 8523735119))) (node (node (lf 1204243) (lf 113260301967438) (lf 8560145035292481929272) (lf 1204243)) (node (lf 103915996995749) (lf 1035945572643422294) (lf 103915996995749) (lf 103915996995749)) (node (lf 135804116066455) (lf 139654889193596) (lf 135804116066455) (lf 135804116066455)) (node (lf 958565) (lf 96766418878476) (lf 958565) (lf 958565))) (node (node (lf 2214813717) (lf 98964972601396) (lf 127558113624156) (lf 2214813717)) (node (lf 8389107757) (lf 136347495530540) (lf 8389107757) (lf 8389107757)) (node (lf 53332287299617) (lf 1135043453861691468) (lf 53332287299617) (lf 53332287299617)) (node (lf 14093884496544902529086) (lf 103363622961166) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1026919682362613892) (lf 1135009369605242938) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8486430125394151096454) (lf 9298086850338686091310) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608659625) (lf 9372081032898448162936) (lf 128108608659625) (lf 128108608659625)) (node (lf 3506485) (lf 891794096388620308) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 548869) (lf 3309881) (lf 990873288190951444) (lf 548869)) (node (lf 96218610196643) (lf 123154362794060) (lf 96218610196643) (lf 96218610196643)) (node (lf 4899528773) (lf 9150548926545760272430) (lf 4899528773) (lf 4899528773)) (node (lf 136904835915945) (lf 124803965255692) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7379454317793767374980) (lf 3457383) (lf 1044939574134423584) (lf 7379454317793767374980)) (node (lf 91277957943849737030778894) (lf 139648580960300) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62128917192783) (lf 9298239976024551850036) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194319) (lf 15235317828) (lf 16175194319) (lf 16175194319))) (node (node (lf 10403094675) (lf 126454441230343) (lf 118759604551736) (lf 10403094675)) (node (lf 134702859493557) (lf 1080987066475348064) (lf 134702859493557) (lf 134702859493557)) (node (lf 1108004270018969750) (lf 1080966172667117626) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16712114357) (lf 7010609501709550452748) (lf 16712114357) (lf 16712114357))) (node (node (lf 4093861909) (lf 1026919680013271092) (lf 4093861909) (lf 4093861909)) (node (lf 138551150198964) (lf 1035945568885194796) (lf 138551150198964) (lf 138551150198964)) (node (lf 123709823844560) (lf 9150548944137946316878) (lf 123709823844560) (lf 123709823844560)) (node (lf 140204243271870) (lf 882783598598979598) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 1335435) (lf 3227975) (lf 107762206408726) (lf 1335435)) (node (lf 3825606697) (lf 1008923973335646294) (lf 3825606697) (lf 3825606697)) (node (lf 15638012101) (lf 12080218164) (lf 15638012101) (lf 15638012101)) (node (lf 893003) (lf 124804502126612) (lf 893003) (lf 893003))) (node (node (lf 3020038157) (lf 3506545) (lf 7010510435711887654948) (lf 3020038157)) (node (lf 62125695688749) (lf 927840489888661556) (lf 62125695688749) (lf 62125695688749)) (node (lf 132506252353681) (lf 14362001484) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192074449) (lf 6493893502061884063756) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 98966248267908) (lf 1089580) (lf 8117540273311982485564) (lf 98966248267908)) (node (lf 1405154423310975000) (lf 11677319212) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 136904298930329) (lf 8855446063959214129210) (lf 136904298930329) (lf 136904298930329)) (node (lf 17114783959) (lf 8117459182130410602508) (lf 17114783959) (lf 17114783959))) (node (node (lf 10478164998020239933452) (lf 622597) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 12819341489) (lf 1135043453861691436) (lf 12819341489) (lf 12819341489)) (node (lf 107598678076773038304280612) (lf 9372062995410194464846) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244301) (lf 84672327663636) (lf 3244301) (lf 3244301)))) (node (node (node (lf 188423) (lf 3375445) (lf 103364428267546) (lf 188423)) (node (lf 3959791659) (lf 1117018060839911524) (lf 3959791659) (lf 3959791659)) (node (lf 44535388872717) (lf 9371783757939645825076) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859787) (lf 108858295500832) (lf 1859787) (lf 1859787))) (node (node (lf 96217938911371) (lf 3219847) (lf 101166210285606) (lf 96217938911371)) (node (lf 1466419) (lf 16644292728) (lf 1466419) (lf 1466419)) (node (lf 5973368901) (lf 123159664394326) (lf 5973368901) (lf 5973368901)) (node (lf 958515) (lf 8117234002149041668108) (lf 958515) (lf 958515))) (node (node (lf 3825410071) (lf 131948911886341) (lf 127556100358206) (lf 3825410071)) (node (lf 34638576115739) (lf 1135006070465789996) (lf 34638576115739) (lf 34638576115739)) (node (lf 8389402717) (lf 1035941170838618188) (lf 8389402717) (lf 8389402717)) (node (lf 1121531563521933528) (lf 81373390077966) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 2617548835) (lf 15301910628) (lf 2617548835) (lf 2617548835)) (node (lf 14161600707) (lf 123156980039726) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798886) (lf 9372081014206750490710) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244321) (lf 7010510426915794632724) (lf 3244321) (lf 3244321)))) (node (node (node (lf 79791760605869320014184452) (lf 3342687) (lf 882802288551657504) (lf 79791760605869320014184452)) (node (lf 33538124849165) (lf 1144050653250650117) (lf 33538124849165) (lf 33538124849165)) (node (lf 100949364581849158054887438) (lf 9150548929844295155764) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16980517101) (lf 1044959919260631078) (lf 16980517101) (lf 16980517101))) (node (node (lf 5435957261) (lf 1089543) (lf 104465416306736) (lf 5435957261)) (node (lf 33538930286629) (lf 138549069316172) (lf 33538930286629) (lf 33538930286629)) (node (lf 48934106488855) (lf 138553766936676) (lf 48934106488855) (lf 48934106488855)) (node (lf 1859763) (lf 990868890009731084) (lf 1859763) (lf 1859763))) (node (node (lf 3959644179) (lf 1035923580733145134) (lf 127556637229126) (lf 3959644179)) (node (lf 855786745484361882) (lf 1008908577555300396) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1576329145255452758) (lf 1035953265466703948) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 139104664395965) (lf 91268994875406) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 55528894341157) (lf 17046683655) (lf 55528894341157) (lf 55528894341157)) (node (lf 98530627489893313900199942) (lf 1008901980485681198) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642341) (lf 9372026978707803340900) (lf 66528037642341) (lf 66528037642341)) (node (lf 3506477) (lf 7305766418486741418004) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 548875) (lf 3473723) (lf 828744798566613014) (lf 548875)) (node (lf 8486285992611741450374) (lf 131948912148485) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416069) (lf 8855446057362144362542) (lf 5436416069) (lf 5436416069)) (node (lf 136904835899593) (lf 1022421578413490188) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1812062219) (lf 3342697) (lf 13153894432) (lf 1812062219)) (node (lf 97318524477583) (lf 95668115439662) (lf 97318524477583) (lf 97318524477583)) (node (lf 62127843418129) (lf 9372080995515052818484) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040911023) (lf 15235416144) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013723795) (lf 136350046027781) (lf 7674701321951836094524) (lf 12013723795)) (node (lf 103915996881045) (lf 1117018062517633124) (lf 103915996881045) (lf 103915996881045)) (node (lf 8120901719) (lf 8265069188806141919290) (lf 8120901719) (lf 8120901719)) (node (lf 1135043461982748852) (lf 103363488743436) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 6241624091) (lf 1080962875541815348) (lf 6241624091) (lf 6241624091)) (node (lf 174830805049390) (lf 1144031961552699436) (lf 174830805049390) (lf 174830805049390)) (node (lf 15101264080) (lf 8855446074954330406990) (lf 15101264080) (lf 15101264080)) (node (lf 3162371) (lf 118756785979406) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597603) (lf 3391821) (lf 127553416003606) (lf 1597603)) (node (lf 11879653543) (lf 1035945571099918422) (lf 11879653543) (lf 11879653543)) (node (lf 1663051) (lf 125356405981236) (lf 1663051) (lf 1663051)) (node (lf 909355) (lf 936830092997951508) (lf 909355) (lf 909355))) (node (node (lf 79174300680324) (lf 3424627) (lf 101166076067876) (lf 79174300680324)) (node (lf 62125695672337) (lf 1080962877219536948) (lf 62125695672337) (lf 62125695672337)) (node (lf 1080987069898670224) (lf 16107044940) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507057856689) (lf 639588119208902668) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1252047977019793414) (lf 5100634117) (lf 120958896275516) (lf 1252047977019793414)) (node (lf 12416622745) (lf 1008901980485435436) (lf 12416622745) (lf 12416622745)) (node (lf 1117012018962432152) (lf 8855464078357723643962) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 66527500640313) (lf 936825694615896076) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 105014032031895) (lf 13825064965) (lf 105014032031895) (lf 105014032031895)) (node (lf 104466222612656) (lf 6862999539014284247086) (lf 104466222612656) (lf 104466222612656)) (node (lf 130307766132933) (lf 9371954913417183887446) (lf 130307766132933) (lf 130307766132933)) (node (lf 3326223) (lf 855765297221861396) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1237127) (lf 3490133) (lf 891797394923503642) (lf 1237127)) (node (lf 11745452195) (lf 1144039658738401380) (lf 11745452195) (lf 11745452195)) (node (lf 100344827939109294114947084) (lf 1080962874132234292) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941613) (lf 15234482208) (lf 1941613) (lf 1941613))) (node (node (lf 6420178585566483398790) (lf 3441021) (lf 7969849215037097885734) (lf 6420178585566483398790)) (node (lf 3959840787) (lf 927843788423544890) (lf 3959840787) (lf 3959840787)) (node (lf 6241853461) (lf 136353804124246) (lf 6241853461) (lf 6241853461)) (node (lf 811091) (lf 82472767504396) (lf 811091) (lf 811091))) (node (node (lf 5972893717) (lf 138546786959365) (lf 8117504248913009967172) (lf 5972893717)) (node (lf 94905178115550791936065562) (lf 13825065004) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8389402717) (lf 1144027563506122828) (lf 8389402717) (lf 8389402717)) (node (lf 1121531562716496056) (lf 84671925010446) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 11208532131) (lf 16107044869) (lf 11208532131) (lf 11208532131)) (node (lf 6778593349) (lf 136351119769646) (lf 6778593349) (lf 6778593349)) (node (lf 131407143297191) (lf 9371972933313251541088) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227941) (lf 96766955749396) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1384583) (lf 3473761) (lf 855785088431357984) (lf 1384583)) (node (lf 90673421238059478307651596) (lf 1144052852877934716) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 131405666967751) (lf 8486511179185817124916) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584211047) (lf 15235153968) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731956877) (lf 95668115922990) (lf 114361021104176) (lf 9731956877)) (node (lf 93091568025198314593337380) (lf 1026933975342153806) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511405016791359471638) (lf 138553901154406) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8389599349) (lf 7010501415318493364236) (lf 8389599349) (lf 8389599349))) (node (node (lf 10671579283) (lf 1135002772535476270) (lf 13959413840) (lf 10671579283)) (node (lf 68723570860085) (lf 1135009369000722476) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690051105) (lf 1144039658134208588) (lf 53332690051105) (lf 53332690051105)) (node (lf 139104597278908) (lf 7674674275065304383502) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 99517145063587) (lf 1008908580172857402) (lf 99517145063587) (lf 99517145063587)) (node (lf 118211393167559) (lf 1135002771931103278) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642313) (lf 9298240003512342544486) (lf 66528037642313) (lf 66528037642313)) (node (lf 3244337) (lf 8560145015501272629268) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204357) (lf 3244351) (lf 91269531746326) (lf 1204357)) (node (lf 1384489) (lf 138546787221509) (lf 1384489) (lf 1384489)) (node (lf 7047094345) (lf 9371972905825460846638) (lf 7047094345) (lf 7047094345)) (node (lf 9150666052579048063176) (lf 1044959917515800588) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 13624254603) (lf 3506539) (lf 13288128544) (lf 13624254603)) (node (lf 105015105904783) (lf 1035923582410866734) (lf 105015105904783) (lf 105015105904783)) (node (lf 101553901350691461298454544) (lf 123157785346106) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 9372026984762097385646) (lf 15235481688) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1220629) (lf 138549069406332) (lf 7674728343549600366652) (lf 1220629)) (node (lf 9002857885867424759972) (lf 1135033560538775654) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8120901657) (lf 9298086856935755857978) (lf 8120901657) (lf 8120901657)) (node (lf 8121147479) (lf 8117423153333391573004) (lf 8121147479) (lf 8121147479))) (node (node (lf 4093911053) (lf 1135006071070359604) (lf 4093911053) (lf 4093911053)) (node (lf 12819226783) (lf 1080989262411497516) (lf 12819226783) (lf 12819226783)) (node (lf 811075) (lf 9298185947122674466894) (lf 811075) (lf 811075)) (node (lf 3514795) (lf 6789077440436839301140) (lf 3514795) (lf 3514795)))) (node (node (node (lf 172037) (lf 3539277) (lf 84668703834138) (lf 172037)) (node (lf 12416524453) (lf 1026943867054456839) (lf 12416524453) (lf 12416524453)) (node (lf 13893198019) (lf 139650057355316) (lf 13893198019) (lf 13893198019)) (node (lf 109412288176133264657432618) (lf 1022425977131155478) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9961448974183116652550) (lf 3252619) (lf 8560145024297365651492) (lf 9961448974183116652550)) (node (lf 11879702697) (lf 12483543098) (lf 11879702697) (lf 11879702697)) (node (lf 712787) (lf 117661569302606) (lf 712787) (lf 712787)) (node (lf 1085498367919587504) (lf 6051198665889813790732) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 711652314142883974) (lf 113254932512773) (lf 7969876249829001691198) (lf 711652314142883974)) (node (lf 16711622825) (lf 12080021548) (lf 16711622825) (lf 16711622825)) (node (lf 14832722075) (lf 9150666026733141884986) (lf 14832722075) (lf 14832722075)) (node (lf 113643491687329514818043960) (lf 120955675049996) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 87421510402190) (lf 14362001413) (lf 87421510402190) (lf 87421510402190)) (node (lf 12617973936) (lf 8264952088618760306734) (lf 12617973936) (lf 12617973936)) (node (lf 9003074085041039229124) (lf 8855473100950141190230) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3293463) (lf 990873288056242196) (lf 3293463) (lf 3293463)))) (node (node (node (lf 204807) (lf 3424599) (lf 120956614574106) (lf 204807)) (node (lf 12550758539) (lf 1117019160351539302) (lf 12550758539) (lf 12550758539)) (node (lf 44535523139655) (lf 8265069185507607035956) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584194605) (lf 1022418281489170468) (lf 7584194605) (lf 7584194605))) (node (node (lf 7600842271574514024582) (lf 3359103) (lf 118758396592166) (lf 7600842271574514024582)) (node (lf 12550824099) (lf 1135009371282964538) (lf 12550824099) (lf 12550824099)) (node (lf 12544308438262711205956) (lf 126458870415456) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 2023669) (lf 8117261023746805940236) (lf 2023669) (lf 2023669))) (node (node (lf 10268893333) (lf 139647037456428) (lf 120959433146436) (lf 10268893333)) (node (lf 103916399648923) (lf 15435874348) (lf 103916399648923) (lf 103916399648923)) (node (lf 8389369933) (lf 1117010363385823308) (lf 8389369933) (lf 8389369933)) (node (lf 1007675) (lf 990869989521358862) (lf 1007675) (lf 1007675))) (node (node (lf 12013854883) (lf 16643981319) (lf 12013854883) (lf 12013854883)) (node (lf 1026930679425286276) (lf 7896044228741662457902) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8781695141208057757862) (lf 9298240000213807661152) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3227943) (lf 7010609506107596963860) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1384581) (lf 3391845) (lf 990895278289027104) (lf 1384581)) (node (lf 26941189349415) (lf 102265185058860) (lf 26941189349415) (lf 26941189349415)) (node (lf 1071971074416656582) (lf 8486529193584326639668) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 8523735143) (lf 1022424880169648188) (lf 8523735143) (lf 8523735143))) (node (node (lf 14026940557) (lf 1294343) (lf 127555160834096) (lf 14026940557)) (node (lf 103916265447603) (lf 1144027565653999694) (lf 103916265447603) (lf 103916265447603)) (node (lf 119311441649815) (lf 139654083887216) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389566565) (lf 6936768482219049484300) (lf 8389566565) (lf 8389566565))) (node (node (lf 12550627475) (lf 837768490630152197) (lf 14496284760) (lf 12550627475)) (node (lf 4094074925) (lf 123151745384492) (lf 4094074925) (lf 4094074925)) (node (lf 53332555800657) (lf 1117024657037197388) (lf 53332555800657) (lf 53332555800657)) (node (lf 69826975096895) (lf 7674692289463813898254) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1026913085091496068) (lf 1116994970222804997) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 127008023044291) (lf 8486430111093989425198) (lf 127008023044291) (lf 127008023044291)) (node (lf 108807751488355205353373736) (lf 9372081023002843512934) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3391797) (lf 107762072190996) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 7674692293861860409366) (lf 1204359)) (node (lf 7046766631) (lf 1035941170838618117) (lf 7046766631) (lf 7046766631)) (node (lf 14564270279) (lf 9298239972726016966702) (lf 14564270279) (lf 14564270279)) (node (lf 9150666052579047833768) (lf 1022425976594284558) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 11476885643) (lf 3408241) (lf 120952588042272) (lf 11476885643)) (node (lf 8781505959783715651726) (lf 1144009973467955246) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 132506252353743) (lf 136351925076026) (lf 132506252353743) (lf 132506252353743)) (node (lf 13577312605488510992432) (lf 1859678) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 810731505810817156) (lf 95666437472300) (lf 891816086621175868) (lf 810731505810817156)) (node (lf 9002857885867424645268) (lf 1144046257351671920) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709622509721) (lf 8855401027962940342330) (lf 123709622509721) (lf 123709622509721)) (node (lf 17114800375) (lf 7674728317161321299980) (lf 17114800375) (lf 17114800375))) (node (node (lf 6241296397) (lf 12482723845) (lf 6241296397) (lf 6241296397)) (node (lf 140200551866527) (lf 1144040757645852716) (lf 140200551866527) (lf 140200551866527)) (node (lf 1859747) (lf 9150666037728258162766) (lf 1859747) (lf 1859747)) (node (lf 3227913) (lf 6936669407425293664276) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1220741) (lf 3490127) (lf 96767358402586) (lf 1220741)) (node (lf 15637881001) (lf 1035953265466703877) (lf 15637881001) (lf 15637881001)) (node (lf 1663115) (lf 8264979113515059462196) (lf 1663115) (lf 1663115)) (node (lf 1941675) (lf 15234973722) (lf 1941675) (lf 1941675))) (node (node (lf 96216999387275) (lf 3449251) (lf 118758262374436) (lf 96216999387275)) (node (lf 132503030849681) (lf 15033679968) (lf 132503030849681) (lf 132503030849681)) (node (lf 14430134467) (lf 131955220676686) (lf 14430134467) (lf 14430134467)) (node (lf 1085497268139327664) (lf 7231790286609372577804) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 963857191810515078) (lf 125351036813317) (lf 114361960628286) (lf 963857191810515078)) (node (lf 34638710399027) (lf 963869282075574316) (lf 34638710399027) (lf 34638710399027)) (node (lf 120960373571738) (lf 9372062984415078187066) (lf 120960373571738) (lf 120960373571738)) (node (lf 136905775325369) (lf 6493920524759159963662) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 855771350710796430) (lf 15033475168) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 13356277955) (lf 102266258800686) (lf 13356277955) (lf 13356277955)) (node (lf 9003074083391570215076) (lf 9150666042126304673878) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3473693) (lf 7010501419716539875348) (lf 3473693) (lf 3473693)))) (node (node (node (lf 204805) (lf 3162463) (lf 855774093314916384) (lf 204805)) (node (lf 24741897609229) (lf 1135039055815114757) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232238784527) (lf 9298086853637220974644) (lf 52232238784527) (lf 52232238784527)) (node (lf 8389501005) (lf 15235055652) (lf 8389501005) (lf 8389501005))) (node (node (lf 3288473615) (lf 3473791) (lf 101166881374256) (lf 3288473615)) (node (lf 31339638579237) (lf 123155906297932) (lf 31339638579237) (lf 31339638579237)) (node (lf 12544308438262711091220) (lf 139653010145376) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 2023651) (lf 846753699786391564) (lf 2023651) (lf 2023651))) (node (node (lf 14563877013) (lf 11677319175) (lf 114362497499206) (lf 14563877013)) (node (lf 855787295844221098) (lf 17046683692) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 69825498701911) (lf 1035951066443415628) (lf 69825498701911) (lf 69825498701911)) (node (lf 14020088513050675216444) (lf 8560027918612425900046) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 29140078338083) (lf 16912449543) (lf 29140078338083) (lf 29140078338083)) (node (lf 1630279) (lf 9297996778346138517550) (lf 1630279) (lf 1630279)) (node (lf 62129454243941) (lf 8855473108646722584676) (lf 62129454243941) (lf 62129454243941)) (node (lf 3375405) (lf 8117414150532183326740) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1646737) (lf 3539301) (lf 891817184522125344) (lf 1646737)) (node (lf 34637770711055) (lf 125354929586220) (lf 34637770711055) (lf 34637770711055)) (node (lf 1071970524325265550) (lf 8855473082258443518004) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8523735087) (lf 1022435875286089788) (lf 8523735087) (lf 8523735087))) (node (node (lf 1543675923) (lf 117658348478550) (lf 104465953177656) (lf 1543675923)) (node (lf 103915996995733) (lf 1080981568917209174) (lf 103915996995733) (lf 103915996995733)) (node (lf 1108004270019068102) (lf 927843783054819386) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 7852564533) (lf 7010591487311040937996) (lf 7852564533) (lf 7852564533))) (node (node (lf 2214813709) (lf 1008905279020367877) (lf 15570108510) (lf 2214813709)) (node (lf 12685107381) (lf 138546787221548) (lf 12685107381) (lf 12685107381)) (node (lf 12986944728738600517712) (lf 1144050653250650188) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14093884496544902398014) (lf 8560145012202737745934) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1368103) (lf 1135009369739460666) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 9371873826633658515502) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803303) (lf 1022395190134030348) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522869) (lf 108861583835156) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 286727) (lf 3359035) (lf 120956211920916) (lf 286727)) (node (lf 127004935774371) (lf 125351037075461) (lf 127004935774371) (lf 127004935774371)) (node (lf 5436416071) (lf 9298122879135705120814) (lf 5436416071) (lf 5436416071)) (node (lf 136905372803301) (lf 1022407284762116108) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1006739467) (lf 3178857) (lf 12751192096) (lf 1006739467)) (node (lf 97318524510375) (lf 810743601041932334) (lf 97318524510375) (lf 97318524510375)) (node (lf 62127843434513) (lf 9372026952319524274228) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194287) (lf 1022435875957178438) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013707411) (lf 126454441500774) (lf 120958627840056) (lf 12013707411)) (node (lf 101716973625493) (lf 1135030262003892320) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108003719927611542) (lf 1116994970222952506) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16980549861) (lf 7969840193544191967244) (lf 16980549861) (lf 16980549861))) (node (node (lf 6241345557) (lf 1026919677798285319) (lf 6241345557) (lf 6241345557)) (node (lf 1564735) (lf 1080981565829988396) (lf 1564735) (lf 1564735)) (node (lf 123709823844560) (lf 9298122896727891165262) (lf 123709823844560) (lf 123709823844560)) (node (lf 17114775742) (lf 107761669537806) (lf 17114775742) (lf 17114775742)))) (node (node (node (lf 1597579) (lf 3260743) (lf 114359276273686) (lf 1597579)) (node (lf 7046832169) (lf 1026938369496236039) (lf 7046832169) (lf 7046832169)) (node (lf 14564335817) (lf 113261777895476) (lf 14564335817) (lf 14564335817)) (node (lf 892971) (lf 1022407285298987028) (lf 892971) (lf 892971))) (node (node (lf 5167521805) (lf 3539313) (lf 91270471270436) (lf 5167521805)) (node (lf 62125695688745) (lf 1008905283181477940) (lf 62125695688745) (lf 62125695688745)) (node (lf 1080987069898670280) (lf 15033172044) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507192074417) (lf 7010402336126691033100) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1237015) (lf 360455) (lf 8560262131081817030716) (lf 1237015)) (node (lf 1405189058262794264) (lf 95662612267052) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1117015867454570696) (lf 9298167921729048674362) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16577781975) (lf 891789698342109196) (lf 16577781975) (lf 16577781975))) (node (node (lf 10478164998019837231116) (lf 1089612) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 12819308721) (lf 1144050653250650156) (lf 12819308721) (lf 12819308721)) (node (lf 107598382910851810972958756) (lf 9372081009808703979598) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3162383) (lf 792714901499150356) (lf 3162383) (lf 3162383)))) (node (node (node (lf 319495) (lf 3391829) (lf 104463939911706) (lf 319495)) (node (lf 3959808043) (lf 1117018059967332359) (lf 3959808043) (lf 3959808043)) (node (lf 51132458639373) (lf 963869282075770932) (lf 51132458639373) (lf 51132458639373)) (node (lf 1859755) (lf 124807857881120) (lf 1859755) (lf 1859755))) (node (node (lf 113810124955787) (lf 3375485) (lf 7010609516003201613862) (lf 113810124955787)) (node (lf 3959857203) (lf 16912728188) (lf 3959857203) (lf 3959857203)) (node (lf 5973368853) (lf 125358687682646) (lf 5973368853) (lf 5973368853)) (node (lf 974947) (lf 666609716973174796) (lf 974947) (lf 974947))) (node (node (lf 5972893719) (lf 131950321729580) (lf 7674737355146901635140) (lf 5972893719)) (node (lf 94905178124558541550665770) (lf 1144013269854748716) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 794717) (lf 1080977167783411788) (lf 794717) (lf 794717)) (node (lf 1121531563521933496) (lf 6124994650483552600078) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 2885984291) (lf 15301640199) (lf 2885984291) (lf 2885984291)) (node (lf 8338874188302428700867) (lf 125356003328046) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108202919607636519910162470) (lf 8486529217773582450784) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3277089) (lf 6936768486617095995412) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1106053) (lf 3375457) (lf 936845484885409824) (lf 1106053)) (node (lf 90671650296583557193433100) (lf 1144050653720461432) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100949364644900102929465358) (lf 9298122882434240004148) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980484325) (lf 15235072038) (lf 16980484325) (lf 16980484325))) (node (node (lf 3288604689) (lf 10604290092) (lf 7674728336952530599984) (lf 3288604689)) (node (lf 33538930286613) (lf 139648580960332) (lf 33538930286613) (lf 33538930286613)) (node (lf 52232641372183) (lf 139653278580836) (lf 52232641372183) (lf 52232641372183)) (node (lf 1728691) (lf 76972122439692) (lf 1728691) (lf 1728691))) (node (node (lf 3959644171) (lf 1080959577006932014) (lf 972891875030270032) (lf 3959644171)) (node (lf 1548349) (lf 1026922976333217836) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 1080989262411497548) (lf 1843297) (lf 1843297)) (node (lf 139104127525053) (lf 7674638246268285353998) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 88253503491431971867082756) (lf 17046757502) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217785703672605851654) (lf 1026916379263598638) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454227497) (lf 9298276031209849946212) (lf 62129454227497) (lf 62129454227497)) (node (lf 3522861) (lf 7674701299961603538964) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 286739) (lf 3506491) (lf 936831191234117654) (lf 286739)) (node (lf 1035920284480454790) (lf 131950321729612) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5973286981) (lf 9371954891426951331886) (lf 5973286981) (lf 5973286981)) (node (lf 136904835899561) (lf 1022425976460066828) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9597722763) (lf 3359083) (lf 936857579513495584) (lf 9597722763)) (node (lf 105015240155279) (lf 927837191353778222) (lf 105015240155279) (lf 105015240155279)) (node (lf 62128917192721) (lf 12482871354) (lf 62128917192721) (lf 62128917192721)) (node (lf 17114718415) (lf 124809066037336) (lf 17114718415) (lf 17114718415))) (node (node (lf 14161207443) (lf 136350046150776) (lf 7969849227131725791292) (lf 14161207443)) (node (lf 134702859460757) (lf 1135032461027147876) (lf 134702859460757) (lf 134702859460757)) (node (lf 66526963769431) (lf 8412643141396086767674) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023543) (lf 7231979437793722482700) (lf 2023543) (lf 2023543))) (node (node (lf 2214764557) (lf 1116991671687872517) (lf 2214764557) (lf 2214764557)) (node (lf 12819325103) (lf 1080987063388209196) (lf 12819325103) (lf 12819325103)) (node (lf 123709823844560) (lf 9150593980134220103758) (lf 123709823844560) (lf 123709823844560)) (node (lf 3293443) (lf 9530228750) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7158066364012550996100) (lf 3440973) (lf 846761396367786010) (lf 7158066364012550996100)) (node (lf 12416524455) (lf 1117010363385823237) (lf 12416524455) (lf 12416524455)) (node (lf 5302231115) (lf 126455917625396) (lf 5302231115) (lf 5302231115)) (node (lf 811083) (lf 124804502634516) (lf 811083) (lf 811083))) (node (node (lf 9463480452) (lf 3473779) (lf 7010609514903689986084) (lf 9463480452)) (node (lf 11215841098488869093392) (lf 1116991674238566452) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8855446076609906933904) (lf 16643981388) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507057660081) (lf 78074720927756) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 118207768879251) (lf 8926101548) (lf 1044938474623057980) (lf 118207768879251)) (node (lf 16711622837) (lf 1116988373152940076) (lf 16711622837) (lf 16711622837)) (node (lf 9150593986187843141784) (lf 9150611983537613340730) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 13872496543863466164312) (lf 114358605185036) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 105014032031887) (lf 13825515598) (lf 105014032031887) (lf 105014032031887)) (node (lf 12752224440) (lf 810743595539005486) (lf 12752224440) (lf 12752224440)) (node (lf 134705812644037) (lf 8486529212276024311894) (lf 134705812644037) (lf 134705812644037)) (node (lf 3162391) (lf 891794094777696276) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1368199) (lf 3539285) (lf 114359544709146) (lf 1368199)) (node (lf 12550791339) (lf 1080990361923141637) (lf 12550791339) (lf 12550791339)) (node (lf 100344827939107644646129676) (lf 1116991671688069172) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584194661) (lf 127558583386144) (lf 7584194661) (lf 7584194661))) (node (node (lf 7600770206283894702214) (lf 3473789) (lf 8560145025396877279270) (lf 7600770206283894702214)) (node (lf 12550840499) (lf 963872585442574394) (lf 12550840499) (lf 12550840499)) (node (lf 5973254165) (lf 138552827412566) (lf 5973254165) (lf 5973254165)) (node (lf 811059) (lf 693631310576697356) (lf 811059) (lf 811059))) (node (node (lf 3825475609) (lf 138547391594540) (lf 936856480941473860) (lf 3825475609)) (node (lf 94905178124557991190806554) (lf 14362001452) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8389369933) (lf 1008923970718318668) (lf 8389369933) (lf 8389369933)) (node (lf 1121530463204868280) (lf 792711602964267022) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 11476967587) (lf 16107217008) (lf 11476967587) (lf 11476967587)) (node (lf 6778626117) (lf 138550143057966) (lf 6778626117) (lf 6778626117)) (node (lf 135805189808295) (lf 8855473106447699329120) (lf 135805189808295) (lf 135805189808295)) (node (lf 3309861) (lf 7674674278363839266836) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1646727) (lf 3490145) (lf 972878680487821344) (lf 1646727)) (node (lf 90673421238057828838834188) (lf 95668115193900) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912858267791) (lf 8855446060660679245876) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523751535) (lf 1022420481854636088) (lf 8523751535) (lf 8523751535))) (node (node (lf 11879456911) (lf 98966650789940) (lf 118759067680816) (lf 11879456911)) (node (lf 93091568025198314593337364) (lf 1080977170870698062) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441748167) (lf 139653412798566) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121131109) (lf 7231862344203410636812) (lf 8121131109) (lf 8121131109))) (node (node (lf 102815008776331) (lf 1144009971790233646) (lf 127557308317776) (lf 102815008776331)) (node (lf 4094124077) (lf 1144016568389681196) (lf 4094124077) (lf 4094124077)) (node (lf 53332690018385) (lf 1117019159478976588) (lf 53332690018385) (lf 53332690018385)) (node (lf 139104060407996) (lf 8560117990604973473806) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 125906229436579) (lf 1026922976333217797) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023060679) (lf 1144009971320061998) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642281) (lf 9372026979807314968678) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260721) (lf 104463537258516) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 1335429) (lf 3309887) (lf 96767089967126) (lf 1335429)) (node (lf 2751782949) (lf 139646903238732) (lf 2751782949) (lf 2751782949)) (node (lf 7047159881) (lf 8855473078959908634670) (lf 7047159881) (lf 7047159881)) (node (lf 9150666052579048063144) (lf 9396051980) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10403045515) (lf 3539307) (lf 114355518177312) (lf 10403045515)) (node (lf 7010555477762724118670) (lf 1080959578684653614) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 101553901350691461164236816) (lf 125356808634426) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1974385) (lf 14496522328) (lf 1974385) (lf 1974385))) (node (node (lf 3556941843) (lf 139648581017726) (lf 8560172059089269456956) (lf 3556941843)) (node (lf 9002857885867424759956) (lf 1144040759793533030) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103972048137830297584074776) (lf 9371873833230728282170) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8523800679) (lf 855760901323079692) (lf 8523800679) (lf 8523800679))) (node (node (lf 6241394701) (lf 1144013269854748677) (lf 6241394701) (lf 6241394701)) (node (lf 17114325167) (lf 1144039658134208556) (lf 17114325167) (lf 17114325167)) (node (lf 1876195) (lf 9371972923417646891086) (lf 1876195) (lf 1876195)) (node (lf 3383707) (lf 8117243013746342936596) (lf 3383707) (lf 3383707)))) (node (node (node (lf 303109) (lf 3359055) (lf 10335027226) (lf 303109)) (node (lf 15637749925) (lf 1035951066443415557) (lf 15637749925) (lf 15637749925)) (node (lf 1695947) (lf 837768491838160948) (lf 1695947) (lf 1695947)) (node (lf 1958125) (lf 1022435872735952918) (lf 1958125) (lf 1958125))) (node (node (lf 9961593089371192508422) (lf 3375481) (lf 104464611000356) (lf 9961593089371192508422)) (node (lf 132503030849705) (lf 1294412) (lf 132503030849705) (lf 132503030849705)) (node (lf 680003) (lf 123159127523406) (lf 680003) (lf 680003)) (node (lf 8892402629997261095088) (lf 6124985642184786214924) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 7895918115861830975622) (lf 113254932512775) (lf 8560172060188781084734) (lf 7895918115861830975622)) (node (lf 16711622809) (lf 837768490630152236) (lf 16711622809) (lf 16711622809)) (node (lf 14765670602) (lf 9298239979323086733370) (lf 14765670602) (lf 14765670602)) (node (lf 13872496542763149099064) (lf 9396011020) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 104464276209814) (lf 14362386518) (lf 104464276209814) (lf 104464276209814)) (node (lf 1597507) (lf 8412526041208705155118) (lf 1597507) (lf 1597507)) (node (lf 9003074085041039229092) (lf 9150621006130030886998) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3326231) (lf 81370168950804) (lf 3326231) (lf 3326231)))) (node (node (node (lf 335879) (lf 3178841) (lf 10335535130) (lf 335879)) (node (lf 837765199679471754) (lf 1135033558256893957) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 52232238784587) (lf 8486430114392524308532) (lf 52232238784587) (lf 52232238784587)) (node (lf 8389501029) (lf 1022420480512458788) (lf 8389501029) (lf 8389501029))) (node (node (lf 1187857) (lf 3383707) (lf 120957419880486) (lf 1187857)) (node (lf 12550824083) (lf 1144016570537721914) (lf 12550824083) (lf 12550824083)) (node (lf 12544200349672228290580) (lf 131956428636256) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 2007267) (lf 693631314737446924) (lf 2007267) (lf 2007267))) (node (node (lf 12416393367) (lf 810743599364210734) (lf 1044942872669569092) (lf 12416393367)) (node (lf 103916399583387) (lf 16107044908) (lf 103916399583387) (lf 103916399583387)) (node (lf 16980386013) (lf 1135024762163740748) (lf 16980386013) (lf 16980386013)) (node (lf 2072701) (lf 78071634067470) (lf 2072701) (lf 2072701))) (node (node (lf 12013887651) (lf 16644104312) (lf 12013887651) (lf 12013887651)) (node (lf 1026930679425286276) (lf 8264979110216524578862) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076843046387410583718) (lf 9372026976508780085344) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3260711) (lf 7231970434992514236436) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1646725) (lf 3424613) (lf 103360401735712) (lf 1646725)) (node (lf 34637904994343) (lf 10603823148) (lf 34637904994343) (lf 34637904994343)) (node (lf 936862535504150670) (lf 8855464075059188760628) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7449927759) (lf 1022425979681292348) (lf 7449927759) (lf 7449927759))) (node (node (lf 14027202705) (lf 1294471) (lf 103366441533496) (lf 14027202705)) (node (lf 101716973740197) (lf 1008923974879150166) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415255) (lf 138555109113976) (lf 135804250415255) (lf 135804250415255)) (node (lf 1024117) (lf 7231916387398939181068) (lf 1024117) (lf 1024117))) (node (node (lf 12550627467) (lf 837768495663366196) (lf 127557845188696) (lf 12550627467)) (node (lf 68723570810925) (lf 126450682921004) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332555800609) (lf 1135039055815114828) (lf 53332555800609) (lf 53332555800609)) (node (lf 69826438225983) (lf 846754801579950094) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 8412526037914533249156) (lf 1116994971095728186) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023109831) (lf 8855364992568851546158) (lf 127008023109831) (lf 127008023109831)) (node (lf 132506789404901) (lf 9298276037806919712880) (lf 132506789404901) (lf 132506789404901)) (node (lf 3424565) (lf 7674737328758622568468) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335431) (lf 3293509) (lf 8117414151631694954518) (lf 1335431)) (node (lf 3288670245) (lf 1080977167783411719) (lf 3288670245) (lf 3288670245)) (node (lf 15638012103) (lf 9372026949020989390894) (lf 15638012103) (lf 15638012103)) (node (lf 9150666052578913616040) (lf 1022431474152505358) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 13624369291) (lf 3441009) (lf 14764703776) (lf 13624369291)) (node (lf 8781505959783715618958) (lf 12080889908) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 123709085573265) (lf 138550948364346) (lf 123709085573265) (lf 123709085573265)) (node (lf 111225344864161882050265136) (lf 15571116136) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 83572884127876) (lf 98959536521221) (lf 108864268189756) (lf 83572884127876)) (node (lf 1515577) (lf 1135043456143425656) (lf 1515577) (lf 1515577)) (node (lf 136903762043081) (lf 9150548933142830039098) (lf 136903762043081) (lf 136903762043081)) (node (lf 16712130791) (lf 8117450174931155845132) (lf 16712130791) (lf 16712130791))) (node (node (lf 6241624085) (lf 12483338298) (lf 6241624085) (lf 6241624085)) (node (lf 140200551768223) (lf 1117024657037197356) (lf 140200551768223) (lf 140200551768223)) (node (lf 1876069) (lf 9298239990318203011150) (lf 1876069) (lf 1876069)) (node (lf 3260681) (lf 7969687075554907602964) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1351813) (lf 3244369) (lf 101165404979226) (lf 1351813)) (node (lf 8560118009301034123428) (lf 1035953267547095140) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 51132458688581) (lf 8412553066105004310580) (lf 51132458688581) (lf 51132458688581)) (node (lf 1958115) (lf 124805710135328) (lf 1958115) (lf 1958115))) (node (node (lf 96217938927759) (lf 3473785) (lf 120957285662756) (lf 96217938927759)) (node (lf 16174686377) (lf 15302115428) (lf 16174686377) (lf 16174686377)) (node (lf 14430134419) (lf 136353267253326) (lf 14430134419) (lf 14430134419)) (node (lf 974965) (lf 7305577262904345001996) (lf 974965) (lf 974965))) (node (node (lf 1253401) (lf 125353251864620) (lf 8560262132181328658494) (lf 1253401)) (node (lf 34638710399003) (lf 1008905279020367916) (lf 34638710399003) (lf 34638710399003)) (node (lf 14094516378) (lf 9372080998813587701818) (lf 14094516378) (lf 14094516378)) (node (lf 136905641238745) (lf 7969660050658608447502) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 6509830169) (lf 15033171975) (lf 6509830169) (lf 6509830169)) (node (lf 13624713411) (lf 11677564974) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 9298239994716249522262) (lf 1892455) (lf 1892455)) (node (lf 3490077) (lf 8117306064141126238228) (lf 3490077) (lf 3490077)))) (node (node (node (lf 335877) (lf 3244383) (lf 11006148640) (lf 335877)) (node (lf 33538393350181) (lf 1144046255204073477) (lf 33538393350181) (lf 33538393350181)) (node (lf 52232104534087) (lf 8265105214304626065460) (lf 52232104534087) (lf 52232104534087)) (node (lf 8389500973) (lf 1022420480646676518) (lf 8389500973) (lf 8389500973))) (node (node (lf 5435957263) (lf 3506559) (lf 846773493277622320) (lf 5435957263)) (node (lf 31339638579221) (lf 126454441230412) (lf 31339638579221) (lf 31339638579221)) (node (lf 1761367) (lf 126459138850916) (lf 1761367) (lf 1761367)) (node (lf 2023635) (lf 855760899175350284) (lf 2023635) (lf 2023635))) (node (node (lf 14564139161) (lf 837765197128482862) (lf 972886377472131142) (lf 14564139161)) (node (lf 855787295844221082) (lf 102259682132012) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 69825498701903) (lf 1080987063388209228) (lf 69825498701903) (lf 69825498701903)) (node (lf 14020088513050138345532) (lf 90169483231246) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 55528894275619) (lf 16912539772) (lf 55528894275619) (lf 55528894275619)) (node (lf 47834058006599) (lf 9371783754641110941742) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500755045) (lf 9298194966416557129828) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391789) (lf 846758100114833428) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1384601) (lf 3359079) (lf 936853181466918944) (lf 1384601)) (node (lf 91277957943850287122169894) (lf 126454441230380) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1712209) (lf 9150620987438333214772) (lf 1712209) (lf 1712209)) (node (lf 7449731119) (lf 12617277500) (lf 7449731119) (lf 7449731119))) (node (node (lf 3422724115) (lf 123155906617440) (lf 107764488110136) (lf 3422724115)) (node (lf 99517816152213) (lf 1117010365936238678) (lf 99517816152213) (lf 99517816152213)) (node (lf 972895731106496662) (lf 963872580610654266) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 958517) (lf 7674674273965792755724) (lf 958517) (lf 958517))) (node (node (lf 4093911067) (lf 1008905281503756340) (lf 4093911067) (lf 4093911067)) (node (lf 16980091067) (lf 139646433067052) (lf 16980091067) (lf 16980091067)) (node (lf 12986944728738600517664) (lf 1144052852273938508) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 14093884496544365527102) (lf 104463134605326) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10846892702916925472774) (lf 1144016568860000314) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 8486466157489772093574) (lf 8412679163596036030510) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 132506789404873) (lf 1022398488668962828) (lf 132506789404873) (lf 132506789404873)) (node (lf 3178809) (lf 936830092662407188) (lf 3178809) (lf 3178809)))))))
set_option maxRecDepth 524288 in
private def p37740 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49b4403531589de1ba2979c03d007e4bca989c2d90dd14c46470925a90f321e445187f8a61f09a4986c877117a1f82985c6430d714c263f4880ca1f33f8c17490f8a3bf477c369530783ca395a732c2171cc94c16342849d0d654c0e3418784a603235c4038346a5ff1a0c1cc8784a5fb1a042e952fb8ab2468297cc7210a361d1297bc68705761ad297ac5970e06181c2da52f3865e0c62978c8a310f102de02180b6a5df1f1c0e152ed8cea170a3cec8b50f3a0192975c495256f4adc03252e98dea195c2c88319062e076c1b385a50eb64b9e43b88bd11994b960ab8084a5c713d40dd52c783864b1c28b52e190ae1ebe46187aea5bf149404248ab919622ac36952c5a58a1ec296ec36d16c94b6e5a3836d16dd4b6607e812aa5af056409a52d587fa11f2969c52525a3129404252cf993e4b0e9618cfaa59b1c5c67d52cb858e30ca964c6fd115b22f445686d28feb232c3fa4859916a21623d3c8c30f4d4b1e42c92c5916a1f12961c389179d4b061b8836d12414afe2138744a57b0e1c1d952bb8792135295cc84509b14ade3ce88b5107d4ad61d486b4a5671ea43e6c8b50f9929365258a4d01094ac60788084a55f057c04252ad8a361402955c2c1057e0212954c24506e20d2a953c68f086e1e2c952c6df0a6d4a8e39186890f094a86122824903cd49fe93f878490ab22f442a483d90e220f294fc15f04724a7607b8084a537206c40848859146221294cc5410a6d4a5e46a88070ef71d4c3bd86cb068d4a568e388c6a52714fc36f878aa523490c325528f905a4a364658868906f235c41b521f8b26487a945c7170cea1de2944c0ef019d4a1e32286e30a794a161f185c2a50719943b5524d8a96198405491c4a30702a41e7844ea30346041b1918305aa49323dcc8c30f711e7e3cf8064a303192412982552301200645a8800900b218c40252818b96186a3cbc7970fb949fe370835ca4fb19bc3bc527b8d0e1ae2449c8930c6949e63418782a4eb155c93a863b0edd49de0548f36a4eb155c3b692738db214da938c7250f05491e37382d505ae491c29f47918f222322937c4830d4149b63cb88c70eb549ae127838f06c149a60658478a37f05dc21e91bf24cd1dfe3a9877ea4cf09540bb8362a4cb1a14359520f8cf61dfa437c6830f111e563ca886e8ebf01949078328827b042c09e452b8cbe1d7c3bc45278a4e0204295526387261e1a930c1732319141615186a0840b081415044ff8a0a1b7c27f525f887210d4017525d8ea61d64912925b8ea61c5c33a877a8b93164c2e452598b321a2c1fb87270bb1495e32e87638dee1d8a3afd2250ebd4956118822b0b6d494e2cc859d0419223e3cb888f0c6949463b08635118e235c447524f906621c43f2524d85ae492e21e9246a493027c0ba9247887600ba922c88311b5490e2cd859d005d490638c85610ef148fe4678831914620c291ec17306c148ee32a8483247310bc054844ca46f1a7491ac8c911962272919d185113548c6337922f8ea61dea916c5970e0e199c2db522ba10e3fbc0c78f1aa453093c14e5227854a1a82912d21511a9220e45e8882a447090c152827ea443190c1bf835c9123224431a521f87c6172290ec4b509d1486e25d85368ef31d4c3bc521988fe1a6a90bc8d511ae20aa90ac8d7118d1fa645187e8a427082c346820ea4230c9c032920f90061e7e44c879ea41b0ef41fd431d807e08ac0e681f686270c4c36d831c821312ec29c41078212041c374520b859e0d72904c03d0e0a0492903c6e10dce13f28ffc03d02b60212845c5cb083e47fa1eac5970b360f52844d089080e10148455089a11e1034844429385260d6c0e98256a3ff013c8ff5205809e08bc042411d820a0472901c22506494806082815b023947fe107802d07f947f6028841f010947ee8518699213147e6089803b023d47de1a98178815b00ec05651f3809e47ca8fac22b009e0734107428b851647c28f9c20f002e02128f8c04f045a0842411c8c3104547be38e91ed8d220e5c3c251eb83ca0dd43c951e98cce1c1c3b551e7866a0cdc04251e5885202128f1c6f70ea61c6425a91e1a3c21d844638797100e22a41a386310da5478631186270da60d1c8efc8ad117a202a8eec10302451e4e2a883cf0df602a42c885a910ee1e4c8edc7e1105e47668cb91d78c66113a8eac0790a51474e41986350f2a22528e8c4b50a1613a28e7c69308f947360b68171005d472e25d918f0a7e472621d83faa38f235c40344ada34615f2253c4a700fa12b28e2c481085e11328e1c36106be470631e86db0ed546fe373853ea37b0d948ddc64904a609548bfd17f0a7d46e62408580a32f19848cb51b78ea60e2433e82470efe46641a551938b221bf432d9192a36b0dfc1c8876b0c7a0d728d9c2cf063546c60db828f036946be285857ca35b165c2da51ab8c7a1dc28d4c1db054609a28d3c32f062d46962118744a347461443351a18976467e21b8536a33b10dc29f519b8df2197c1bb875aa3332364404c8cb1011465e054826ea32b0b1c1a3519383ca16a28c8c4810af9463e21b918d897614fa8c5c7530cfa090c3bd863511b222464658890a3130e643c45187877a106438183d6a30b235c46a51838a7a1b9c1b151818a7a45fe26084c3005d0f0e1e184008c2f156c21783e308c5185630a80830c2d) (ReplayFast.packedGroup 6 0x1ec240dc8b510491ff640d87fc8fcf206c3f347c190361f02426c871109920ce43888328f7f21c43df48939146224a446c8a3114121de45e88ba8fef22f43fb4849917a2122432c8bd10ed206640c886490432064410488b90322232421c819108520a640c882890c7218c445481790c6205a3f8c8630fe11f6643187d88f9f218c3e7481d918a2072125c8c304951e36461878c90bb230c42e48139186204a3e9c8c30fa51b4e45986d2912b22c436947db915e1b4a3d1c8a90da518d644b86348f43225431a424b8fb6092a032c7a300c91e6e3d080648f331e6c032478f8f320192008c78f0021483e3a9920e868f1d541a3434f8eaa0d3a1a4c75506910d363aa834c8eb31d443ac47618ea21d823c0c7530f0116962c885a48b4f16442d345a98b2216a28f5c66123d5472602891c888d30144234534b80964d2a99bc59b266d4b5e02692d6a5e71c14979528980964a22909c04f24254d8607980aca4ab165c92a520d80a2483209ec04d0279490633d9240852702741495201807a4802845c2312115047601e811ca6bf0244056420b809e082a106c04f0419083e027820e8427013c10943fd80a20ff2200c05108010fee02883fa87f301441fc43ff80a20ffa1e1c05107850846027821083eb00fc0fa40af807602ba0ecc59d03b10f1e2cd83c6824700f4091411f807a047a068c04b01a1035602580d48bb316642ec51dd807a477209bc04d026d04e602681388277013409d40d38096034a066c04b0199033e02580ce816300ec0584121807a048209ac04d0269049601e81248b6f165c2db45bb8b2e16ea2ebc5990bad17562cc85d48ba716642e945d18b3217420f9c03f03e507ee01f81fa83ef00fc0fb41f9807e07e21e9c04107a50f6602083d887af01041eb43db80820f6a8cdc751233516e62cb85b88b7b165c2de446b809611aa00fc03f003d4bd633192f4a4a7013c92943d580820f528c3c041230d4d76131825f1de14d6e1b383b4a6b310dc325478d8f1a00429abc0cd01324d5604d864aa1eb43d4877872d21b90f161fe859b078a1ba29a9c64704aa094c3749351897a12fc017534fa0f2448c2bd9128a69b19d42e2446b81e211ac9a5446988d247229a5c09b019d4d26579856116014d1e38186070e894d1632d81e504d14d0e02884fea1a316442c98dde9eff1c5c38c8db89b573dfc13c90d09b2336442af855d1b0d36466c885611b5516d638191a50b694cfe81e933d82fa3bea99dcfd302f640fa96ac7210a021b643a4474f826214843a750818cfa19d460c4fe9804e10e496a474f8e4213fc280841b078a0fea3a6c74d0daa1d3a78acf151fd2063c8405337883a108c1e352df8a464b7a99ac17b031e3b52995c15902ae1d227d7c5250b193cce7998193032e3b1a799d005031e3cca79dcfb11e76116c7d7401f80da007c0fb53119dbe3eb40ce90809e833ffc7a0845b1ff541262a883cf1fe241240c18f1e92c31a1425086b8900f1a14308849b0d65019e03b8075007e00f4038807313b6019c97b85fd12c2201c1b3933f13130cbc189480780ce4bdc2fe89db00824bd44038705065e4bcc16286e7124a26244e248119022206c98849898cbe01c403a807300ee47cc15d86870ea22624122932b0dea49b63a8926ca6570d1c1a6838702c60a64324853e931301dc03a807100e6258415d83b3072a23e2403c06713b6010497a8925138a01c403a807325ee17f403b91f305761a1c4b085db23de262414c82410c92267c4f189730dea164432f875103ca0b1c2d2932b10ee235c4e588bd100e22a438b88cd069a1b4c3b0816309664c062a0853c93131bd432f92f70bfa1a1c8f78751070e0e5447c8245260226644c48675252d4c0612281e5058e4c04995496185761a1c127838f23e60a62033c9db00824bd401e803f00ce2584382832f25e60c4c1628367266a0e1c996899f2682256a99ac751124a197c4cf8245068e201c46b88c7138a1d4437a933492c3276c033804125ea4cfc99b932d12c2255c4c289771332195c37a928d848e4cf24b0d337265a276c033933f00824bd437c928d0cbe4cec4b089f11496090c99ec38926794cee4ed8067267e4cdc946895b265a4d0c01f81e5216d4a3699d895a91934a34464533ba65a019c99d9343933e4d061c489e2a66f276c033933f266d4cee033933aa67f4b044bb837712554cf633e92978ea24a5a3cbc797100d4cde0339336a6771be43a8804125ea2474495893f232a195c93653398db213c43a448d591ae235492d533792e60e1c3a8804125ea1be44cf89c512b6465432b880711ae231c99ac761265f15544d3406780ce1c1416792f280cf010497a932f138a25cc4ad89250cae07941218377266e09a44ad806700ea005c105803f266a09dc85353378ea21f9c40d88d323354cd601f90b6a667164443987f30b4a0bb42ed831f0e8d4cc637a86570eb71d443ad532f872223ca97ec59925f94cb638e9302a657164443987dd0b4a09a42ed82a30d694ca63fc87e391461f8a71dc1831c751d763a8875ca32b091c8ca53279f72060c77452fd8bfa1c7c97e53259dd2060c81b532383ca42c2990c685093a1ae298fc5fd263b1a0435a531b83ca42aa94bc75b242b485494b483b914620ea98ccfed1e32063c842502fa62e3b740c1902ea62f05ec0c78ed0a4db)) (q (ReplayFast.packedGroup 6 0x3a1c73185c11d2117d63cd88630be952f632f94bb8dee1d6aa5cc6f10dfe322aa5bd3bb0eb952d69a88500a7cf1be49f354b38e2e496c92288a0a9631b843738500a95f091c14152238832488aa56c87711b552ae0e281e6a953057409254a78fc6465aa52d2250ec5528e05481a885930b240ee82f0a943142c08d949f896a1362a4ec5bd03b6465aa4dc0ed0161526633e8780a92f1fdc177549582360bba30bc481249a185c41b882aa9271bb43ae549186f64e7e37b939ea91f190c3c2548d8cb251aaa45cc6f1b9207945c7477d8e221df2a44c10b026d521e68884811a0952163218364a907076c1e485bca90302a4a3fc11b034d51f603c811ea8f7045418f8316a8f31a2c39383f70ba151de0f286fd0b4951d63658780a8e70db445454718dee1d72a14c7090ed5509e1c9837f284e50a43b5546f8e120e0c3b5546d83ca0bb2a24c65d28912e5632b865f172951ae1e785a8a6a70b3c9a9920aa8d30d5437454678eb248943be5465908e2362a31c51b28ad518639386e8a81b1a2ca0653f58e064fd2a23c6f90cbe511a429c84710a5517e38e8786a8bb197c3ac545b87260df43c486432415516638f944ea87f0e3ca1f54578e42513a9e6c6f92799515638e944ea8a7143427554518a1a1352a27c705065e1d22a26c6432809512e0aa8134a893197c5bc544786ee1d82a22c2cf06bd4aa633f92a8a88709541b054418bb6174aa1fc24f280950f61bc86f90eb950ee3118758a8731e8c4635437810650d603f8530a8670a8c18f83b4a6fb1bb49be51a78e0a469aa18c159027550bea178c8506d634daa17c37906e63102a16c7fd0da550ae1178210a85318dc31e927ea84f1b5436d87850c860d72948c17702ea0d6c94854258f2a2302a11c079096150861678316a79712d49e5541f858e0d32a0ec2450695506e349864aa833142418f8732a82f12d426a5415859e1ba295bc6f70a161d74464857e85bf212443b88ad09b20b7c3994493882a08a495b8492a82723643c88758a823195c37a8758a7eb1c7c9fa540f888a23443df81a4a81b0fdc23a540b8d161b6436a83f70ba21cfc27e54098dee1c642859407a7f615faa02c37d2415500e2fc8744a8031ba49ffc3c107a54ff639186890f054ea61c793a8907f206c41f53fb90d2219c3c8918527f31d643108778a7ef176c1ee85d0a7eb17e49f1c5d10bae18dc346925527c6082a9f9c5db27e3142439753efa44a1d6a9f6c68d0ba14fae380871f0bf2199c8f493670b6e0e0c19a93e983a207ca9f3c11b06f2136c3b093e5909a23429f1c1cd0b6d4f861de83f8a6d715249be848126d623429efc75b252a0d229eec6590a161bec25a8543079e135422493db9062212a9ecc2310c3d4f5e29186030e894f5610f87f084a3094405e829ca7a708c410553d1899e40229e7c3dd08e94f361bc8760a797143427453c98cce1c1c3b453c7917a4f1639793c390e222da2dac60d0b694f0618f8314a737199c9cd53bf812e03329dec70126ce10ac3a453bb8f2222e29dcc42f24a14ede08593b582ae04d29d9c49f0b194ec611e8618a75f1bbc2ef8730a75b0a7414f824d041d4eae0ad8120a753093c1ae519583ca46529d3c09701a94e96851909b0e5a41c23f8c79b0fe20ac29d1c5df2667196499953a1a50a45f29cfc65f0ec14e761e79154a7371c1c8d653358e4201fc290874d266a1d229ccc7070cce4e5e2ab8768a72b025c9445393812e033a9c8c63b0ed14e3e0858178a71b1c743c153898e3623749c488daa7170ae415a8084a713221442a88a109d24e1e2ed85090e994e161cb93838d221e229c0c5a326ff1354426887aa6fb15249bdc65d0eb14de639291eca6ef120430b5371848e4dc29bac50d22e94dce21b85570a6d4dc61b98761252a0d2a9b7c68f24e14db62879174a6d71e542be51af8a8a46ba928c751048e0dcc9285369846607ea9b3c7010e8d4d9611d8618a6c700ac09a5357821604d29a6c6f10a221cba159c79b0fe20aca25fc4ff09fa12fc09a53398bb6168a99ac7030c314cce1e785a2a62f195c3b052ed8a1e1cba1a7c247069d4ba611981f2a5b308ec30e52d38e3a4842954c243112511de3208476a54343542e09160a50b44243969174a4470ef41fe489191222202908c68f0f0547de0a79210a3c31e343c751cb8a1a1cba8cac6fd26653fa63a892e88a571d4429548d78ea24782465c04b26ad1d3e035874e918b006c7f448c389464b4a2dac5970b6922f638d9284917701448e547938cc21e4a30bc6770c2d22d62c9934c91671b7c99c48b183264cd2457c191262d22a63aa91949147011496c48a18b264bb244cc0372541225e3aa92a8911319cc9114205849a081243fc09123ed171e2c985c686971d541a545a38b22168a2e1c5930b8507a601b81e883d700dc0f541e7806e079a1e8c03907a102ae01980aa82570114095412d808a04b2094c045025102d602180b48173010c05c40bb808602ea100c047040107fe02381fe8407011c10143e780920f9a1f4c04907d10f9602483e487d701241f5477d8ea61df22e2c5930b891f7e46587de905b232c41648479196211a43ac8cb10e91e8e46b87a290e3235c43f485191ae21423ebc8990fad1fbe44c87ee8f5722643d5484191322102413c899104d209645a88888fab22d43ea47b1916a) (q (ReplayFast.packedGroup 6 0x3722adad1c70fe556ce20995acab63008c05655af828604aaad6c0e7056556ae36e86e30a0156a674f8e950e5a39caad3c0c108f156862cb859d046e07da9c0c659079e4e02acfce85099e3a52a71ce951d1a15ec72852c782b6049295fc5970b3201bc0368618a50303d425852238f3a20927c3c6dd0dae10a495f4f718ac22baa7afc17102da490a747c23503ed3a2637e85a105d938e67448e8f09ca38e27a6c5970b323d2e040807f0c313d1621486b1148f03dc25747718e0e1dc251ac66f0e2248ba029c04500a63d2a4c3c79b100a480a2e7c6370c7a0a722d9c15929c516be0ac84f506231074296405380a601247c485cf09ea3e344c383111e8a28d47c39187077a264c38585af0b663e4251ac3111e8a01247c485cf09ea133c7c64311930e01247c485cf09ea3e3402980471eca4774188830b0e0a1c2c7af8f7113263e1c51a8f9104624a0251ac72d0b42291a4c9c3bd07ad261e0248f890b9e13d47c68f8f00a6011c7b283ef083e106c20c91f51f223e2c7c38f5f0ade16842678f4523ba1c2c2c68a348b9f173c04081390216040c7a68f4502f63d622e7c5cf1f1a01247c480471eca422c7c88987027205547a284cf1f0e0ef41e9498780a600ac0818f45244616cc38583d7130d16ce02980471eca54347b8872d1326133c1748f871ebe16cc1eb522380923e248c38987899e3e1a2e7c0491f12011c7b2908b1f22014c0ac841d027214b40818705230e1d043818f451f0e3dc418e8f5f05d216844c34053808e3d940248f891c42014c0ac84f5083a04e401595130b9e0ff2029c0531eb1016621b847880af13e427d86e880a7011c7b280491f12388402b84f909f61ba4a8981d500a6083c109807f045a08bc09a8055872a0eca029c0491f12388427d84f90dd2137c7c6959f008e3d942e595a11f22014c3968f712a1a0bd417c8f7b03223d12029c05300aa01649634a2790b2209202bcf8d008e3d940248f89144e16fc2e585cf2b42015c7c848258f8a070a02bce212a26567c0238f6500923e24029805500b2015c9118f710e5a04e404081551e8a070c26787c51f0e20941de85f10b3e0f5a911c1572a1a04e4169810f0dd1289e7c680471eca01247c492231f0e569c8fa908b1ebe16ec7c885a1144e143452355a7a116569c0ab874cab4f04e484580290e9a5696117820eab47040c0aa8138ab43172c2e78744ab3f15c47c7559d839a07ca2ebc22d0476175aacdc2d504a60d729e9c5d927a61742accc5bd046e46b2acbc489090a2f82a21c177288556560ae811caa5f1bbca9755678e3a559aac9c0f70761548628887112a4215faac8c6af0d52192aac7c04d009606f28dec173248e46f2ac6d1bb06c546f60b991bca48f1b9c923558b872621baac4d1e7010a184c3a655878a361c842c684a50946479c3a4874d0db217f423484fcab0b1a0cab35429870250a2ac1d3ef0ef11af695586bb8d7a18dc35d48bd8b2622f2ac0c701250555fe3ac957da7761cbaabdc7250f0d5566aac869aaaf30f7423f8474a78f19c42c985e1278d55de43888c6aaeb233c446869aa48f14fc21e9246aae712ec27e557187ee1c9c27e556fa4c205cc3248364aadb1794397556b81220d82ab4c17306bd4f468ac93d122e9559e1c98784aacb236c43b872eaac705cc8ce5561886e11d2aafd52d0e5d4f0e39793c30b855576917862d068d556e398955990ee227aaabc7270ba155562fb86810d65554e28e858caaa31a0c938554f8e5a1352aa6c5a30892552e419887aa34b0f6c21291a4aa9308dc0fd5547884a0f6aaa2d3ab0e91550e2fc874aaa830c7c2848748914b20cc452553f87061db2a9ec66f0ca6122434d553b848a0d1aa9cc5db05461a72a8dc66f0e221794a8d922ea783237446d92f110ee169439881db278154de3708314aa4f549c46e55358aa6545aa99c17523660c540ad811eaa2f1944a8b553190ea2272a64d4c911b554be2f285a2aa5b21d445c48a78fce229aa95c54d06e61d8aa94c5dd0b45549e446869caa4b1b7c3a555238df20db43ad5521a3461de2a8fd2330ef1547625d86e8aa3748cc34d55198a8a545e37b8758a96b1cfc39c86e8825f00a4011812f2969545609c9513821e043437447ad90521eb2a88c179287e0332a87c2d504a60d8aa86c157045e0ce2a85c6ab0d4a192aa84c7430856186c2de94f58e8653d4a83c6630c3554162c186b8aa071c2c2de447b90521eda23bc47708f554062bd9174a9ff03dc25854fd80f214ba950d2a122ed003e094800f03fd53ee20f83fea9f31a441cf8788a9ef14442858b88a9eb1d0c30e54f382164b5aa78d4a9023e14c43828106a46f194491b440b88161e72a77c221006e01140a2879ea9db08f421587430c3d53ae23780d0a9d30f6c1e985290a5a008430792dea9cf044437454e58456082aa71c4f502715386082811ea9bf1d0c19c54dd8a4e181c25854db8e4a1e12a6cc08701712a4e5498a8f0abe2a72067c08f01da033a3bdd185238e1deaa6bc75529aa224c40688dd0ef5535636386cf29a748bca68d199068d48de91b8758a99f1bdc2a2875ca983050ca6081010f521ec409554cd8b620f6aa65c4bb0a01532643b8730a98f188491751dfa3be22a2a62c7330f4622daa61c0dd01b6419aa60c08d016d52fe07480df1e9d080e10c82029cc7) (ReplayFast.packedGroup 6 0x12c0dd56afac1646b420f9598990f046c64352898b2e192c21b843d08764a241e9822b0b794a2614c928905415ab690392d70a0d5666acc861d23595aaeb518083084a07cc2db56a98caa09b2b53d1bb248e0d92b52c0cb03715a8e2de959903e549a634992688737093c1cd8364ad430244057569fa16e099478d55378daa54dab4ed2f1111a169412f869c826f055c09b55398d1a0a64a9c85d2ad37176c34e5699818211daac6c1732b1903569d380d501320d8ab4bc103026d5a5615186baad27195c37a85a4a4971b9c169924b0a7d5a4629c853b09860aa621e802e854f130421d8536850b549c51a82a705522374b4887e9008e010c1425691946a2374978952f11b621dca9385e50e225a3439781531d62200c901568f8d0a11e2b46c5e5299228d2a93c66f0c9e28d42f29526ad171c743c256898c6e1b543c2556b87620ebc151831f2ab7556c34e4eeb81520dd47754093815e024cab5568786ee090c152919b268a5a163f388d2a7df4fbc91752d189464b42956c71d255951cea91929528e55a0e1ca83b0aa770b1c1b4953aaccf08ecb3354e9884653a2a6ec42b29b90be60ad82f8800b012400253c78e364f1a95bc545256d0f1602883c483d3054c0f4564d88365932a0bc6f7282d58b6388962c825f01cc097544b8206512aa84c23d2a11535631494d4a66b020499a402188420082046c0df0119577e20895dea9eb10aca7a53d78e3e4f5a9d7c713275d5a06211852cacdf0564b3751ab870246aa0fbc23503ed246e0aa891aa9bf08f4a6f56138462584ab3fc42307a552ae10b94aaaa5f193ca9748bd8cee22f2aaac6632aa9536606c94d8acfb154ca4854c3846607d2a60c0df298552fe07594bea8931944a244b958ca22e5245ac7171169228e0a088a291431c5c450499381de5302029c04300a5106620c8992ab7f03b4adf43d588460f529f0c41927c111a620d8468a41b1064906567b8d26032c150564b85a6592ab3cc71d24f149fe1c9927eacef10ac29856758dbe14f2957c239255d59ce21486b12ce308ec30f566f89ee04e2748c15b1d2159b620980eb0f1d59ae07a80b0acd3109c2965667a5561872748ce910611598e0d596632ccb1a4c9df566383564e4a0f4c72d064d071610e85a1038a07a2b30c7030b6d4d5607780d129824d5205cc00d0171597e31d8478acbb146c27f54cd884a5332b2dd5b1023d5966079935eacaf03bc9df56558c86192423e564d9e8a0fdcb26561b81ea4d7a1ebc15d2c36047a010c04101ea021401083d6aca71c84283565181e203428f2c23b23c9027e04f809d0c95593e07b823b0d620b0ab26c6b125b1592e168802ea9cb0734a725649877a3a6ab23c0f1095159168bf964382ea00ba1cfc691073e1e12a0bc54f282d59062178448ac7f48d4350563d8db21b7c3a448b389fe1c8445984fcac77106c1fd54fd81b6209214fc07d29f90a5e14f8643052d1dc63338770a357482c38491aa91c323843bf56398aa62c1ab1bc5fd0e9958d62618536ac67490c8c383bd0dd20b540175631919e4bc42d455298c9e54a2b17c6512a4558b637695829b2336446ed562b8d021742b14c6df0db21d12afcc40d07721164afc56278f3e216c28b5625ac1611dab11c3d32c160efc23a54e787f257941fe41138226539ab10c3b92c09587e22c9604ac3b00e4206879eac37007400a815d084e0212af0c41d0109023604695e0ac331c848ea561781ea02b2b0ac47b07d1537e0af94deac27172c1075611ab5e4b140e1560f883e0ff2b06c15f0e8610ac296560b877a10641e95609884614a2b03c7252bb5581620383e4ac0708f40425601828a08a40948327100b20143da55ff810e036405b55fd8c0e198c35a55fb821604e2afcc4e707c9246e08181b1026d245e48d8917010957de3478788abeb0414ae4440b8092102aaf9c015003a0212af8c1d105b14826904811e8613041c08f42f786120bdc37455ef880e116424855ed80f201f42984121824248269048106abd71c8438f83fc83ef0bdc0fb55e9847a186a17cc12105f20c2c37455e7893e4b7aaf2c68b0ba5578e1819200ab3b024c04a864a845708acace55e188b602daaefc3b90b820f9aaeec1af277d52260ac9488abb71a3c3c555d98dda1d6a982c3c107b111ce3319304852311c4239864a85130a24148864a84e30254056426784ce189c13855d7883e172c8e455d5808e574e3cd88050649574603f808307ae00ac09055cf805a00a41eb8081024157361ff840100fa572e01380d0ab93057408f51d580fa4752ae3c23d046a16da002c8270f3e00141f2522381ce488aa60c099051203428f2c0f723c93ac601c840f0f3d3a6e21083d29d230c2c96348af915e3ac40bf8eb89cdf1c2438381f69ccb3a442b88e9a9cab025c9214e2981b65302713ce271caa39bc1758e289c3f036c70f4e5b828203f40944e539ca6399472d55c58f3e1cb44018328ab8705742984e2b82aa040c08f4e27ab8638ac1728e26ab870b9c1748e56ab8303c404780ac9ca7088c10e8e529cb300e401b8e589c2303840748e10ab7b56f4705818f1c5556f60c895bc9d1f006c03480ac860f0c1c74755bf811e0342adec1951bfd56ee3d9812aaa37193ca8d55b9820a048aadbc7a701693a3e2cb859d1d1d373eadb8dc70bca373aadbc5df0bc2)))) (q (q (ReplayFast.packedGroup 6 0xbc2c04c31f07653f6e7ed97030a26145415592231f55601e08d82c7300b0794a3b887990f20bc2c01c50d1fb560065b291eb1a015ffe0b1853eab6b0b1c12281e5069a56d4178569581520f3c32d92f110621f8c99984512dd6176c23f96949f7707941ba8fbaaffb12d42868734a4f711fc41ac2bb24f51cd637884d9109621343f188c1232e5bac0ed82a30b6e0ecc2ed831f0e691f06054811b0cc21bc428985150f8220d436984c508a11f0605487c10fce06a48cb96eb03c2488abfdc71525715fe6163871129a70e2433e824729a55fde04f8178a5731bc425a850d0f464ae216ec5e50c9e1c4437888dd11b65fcc97888770b4a0b7439857f59082200abf9c5e50b221c443a986f111ba236c97888772e7a22b2bf8c0cb0d2649a4324829cafdf0b1c12287110ea6164432d81e50fb61b4c97887e30ffa4a6ca3b934504de0bb41a385eb0bd2038c19183890fe11dbe332876eafdb0d34bf5d1c710e55fa62fb86b4afcf19fc217888e912f0dc444b939eafcb032c0dd57e382365f7ab97c7af07ba5cbabf0c66323595f262a997c8afbf233442484d8a98f531c3ac57ddab7e06e2bedc50d22815f66378851506461cca154c2a7055214da1d5c38507554fcea3c93f32ae15c462c99710afaf177ca3b57d58cea1722b6bc3792dad5f4e163975cafa350dc28057cf858e5f36123834caf9717946e34987844a261abe4c3730eb95f1e38a850d096a215443b84e927ee472aa5ec3712979548e16394392a455f1605f8296af8708b416157b1af623122be0c54f26f55efe25a954eaf7b0efc982853eaf77486c3209270af7344a4899872d21ed51ae32c946aaf6f1c1c2db57b58c824632bd9c0a91df55ec6637848318a95ebe66e955119ad5eb6b3596cf0d715eae0b98108af530f3c78f57a78e4a1ba2b8fc72524360424322843d2e3d5e963328768912f4a5444b56cbadea5b2abd1c2fb0dd13c1e3958527194e3c1c66257a18da2136abcfd1850fb93c1e054850d1e0d5e7601f803d06355e6e33d842f29ad5e660b1918ea8d70c7c1e786f110ca2124a35933303b61cb4189811509b95e5e3688346ad2f0554b4b42cb859a0b2c3c687cb03cd5e56aa383db08421acabc9c72b09be14342939104873705cc1cd54d58ea65352bc8c67d245d5e3e463978da30a28d2b9dc1812e753dc67b88af6aabb19bc32893ee89971794a9784cb0e5d5356a6a86d3115a4a6c46d955ca9ab18c4a6a578b837606dc04b80d0af1344a488c84cf1fc15e1e2118530af0b140427f84bd07f55e0e0bb817524855e0684f9007031e3cd2949c39d02e64a4abbfc3570c955df62fb86b6aef710841ed57798cba356abbad775169d3b3e0cd8eceaeef5afc9e9577594e65dbc5925705acee10acb82577388460f6abb8d1d32c815dbe392839eaedb1c1c33385bca577150c28886f12e16179495d92f10d9222fc39756f5808200fc2de56cbad965bd295dc6f1079e4dfcb8548a5914a1a8239bc6f1109221dc39b87330bb61b2495d91acaed710bcb8956f7896a5bdaa29c4b528a55da646688772d815d9e39784cb0b45553e99983cf2a9d46a68d485b6aecb14348e59749ae921352bb1d59d015d5d8632286e8ac4f105cb13524b85a2492abafd64b0dd15d7637b8751096a5beabadc6310d9e0d1abacc51b2eaf1c84a655755810212aaba9c2092a710f462d083d0aea31c0cb5155258db25492ba7c4150f395d361e79640ae97046c4cc57498bb60f248d65747881e589aba2cb970bba2e72ba1c71f0ba15d062178892a773197433f93b8ae7f11642e1573d8e5e1314a97573b82f61362b9cc04f00a217623ebc1ff0fae1ecab70c66d2dc15cde33685e10e261712b9ac7252ae55cce01c803308a15cc601a803909b55cbe72d84ecae5b178438987308f9320643e4572b8fe6164c38d87a2ad6f5adc34e57298ce21a72b7dc5932df55c9e2418fd92e4b041c0915723886e14ea989c02b005a4c4ab90c4832c815c7e0898178ae3b10dc934571b8cb6168ab8cc2452dd55c5e26a9715909a2252b89c5930cee224ab88c677111d5c3e3938468ae1b058c1a651cb8de2472ab60c6f12d81514625a9450a6b31a4c9ac570b879e54bab84c69308e9472e38a91caae0f229c350570580fe187ab81cfc72d9e3ae240bc64f0bca1a6a3dac8170f695c0633885e50c9e0f3c24196ffaa5e54c6a98869aadfb38ac0db56fb8e3622b23e7c7e9111a09fc34e81fd288100463e78010adf31a2439185d2adef143426c56f5aa065bc42db56f3804e00ac0bc43c187825bc2a29c71528a55bc621283d2addf194c3278d6aada70f3cb6956eda93606e2b75c0a90cc209b2b74c42f089d3f767ee8f09031e41d2b73c66111255b960cd819d20e95b8e0ad94e0a4df19c493756e18bc21a72b6fd1bb248e0d8a6fbcdf71bc6177c6f656dd8bca37c2949c3650c86192494956db8dbe14fab6cc1db2a055b5e08d8fdcadab567405656d38c9e1794a9795310d395b463d18872ad9f03cc05843bf877e0f62b66c6730d395b2e0f7802ead575a8cb5583d2ad930efc1e956c780ca210c24856c583b65b0e38185f927ea4c46b0585ba9e2b3c549888193032e3aeab60c7150a1a1ccab5fc05107ea00bab5ec6410a7d5aee2ee8df4ad73170cb5bc87111355ad6104802ead6717846f056b1809a) (ReplayFast.packedGroup 6 0xdbc05482a5068e1e5cb54555f848e518295cc5992571555e3469556aa6760046915273a4e61da2a4bc11b06d60bba265c6f1099551ee21b96db242151861a392950ec150e634097e8a7c71bc41e79428a78319443a886f10eb21f6c46788cd25e221dcaaf52898bca5bfa4e0c5e52d39004600889c119b60dfc3b783811856048c08d8ca716a2024c1ba913f81523ae24e0c9c1137a0044378913f1856154c1bc811b0eba233442491d3198a55bc55e51d38de25bda89fc37d059e0d7c0b98abca24f19443ac4fdb847247fa783c079058538b616795328bab175427f87288fb71644a1c94108f830fc41e3476f85ae05d41af4735a79a525c46644c78ab214da008d6b5002233749518cd50e263254abd8cc5096a143439a87070cce47a49e4946f06ce15045a88ca7098e30aa39ad6b500223374abd8cc50a1a12d439585270ede335c9518cd50bc21c4c2c98c950eaa1bc46698615227e1cd43d188732e16329a39ac33d058e449c1c18c2a898f091408d8734868b10b4bff42cda35a582c9f141eb8f0e1b543b586370f110046388876f192a1d54b5a8cd70cde4a2466985970e0e199c008836707062d446158245058e046c55e94d3178a329c2a881eb19aa0b34bfe8cc4859b329c66b8655305a1c9c65b84a72e4a10bc241923b1c5a474a008d6b52512334c33387070b2e1dbc66b866f0e2232543b88541194e00441c48bc5157a2d441b782cd1856046c0f58cd50d1a0d149e041eb82360b1c054836f048a2af44dd89bf0eaa1bc42c985e103d61ef43fc88bf0fb6069c17782c90e5e5f6425c84b702ce0c843c685130f8212343c74345994e335cc168727196e129cb9342cdad6a4a246698771192a1c1c333876f19ae00441c48bc516a20dbc55e8ca70a82165c3378711059a0d142638cc51e0e4904b5096a5196d131e6538b5101520dbc55e859719ae27044de89bb137e1d54378872b28c25abc66a85930bc207ac45f87db0e5e131c2848fdb1c5613faa30c68d25726084845c2d124960fd48e6434586de091446e88d910621f8c404923b232e5bac1a68cb703b60a8c0b18437019616dc8c791cf21160a5a166cb5106de2af41c48bc5194e19bc37886cf058a0d141668cd50d1a4ae49e0d7631e0d4ae625d9460859b02a41b785e103d61ef445f81a728f65cb20f5c653111a607434d8cb708fe5c72008cca70ca619bc4dd89bf146a237446c87e310122d44122836f2a76535c8cb96eb068e10c421981c9043e07ac1668010a5131dbc66b8c952d6a1bc432785e525120d9c1c18b51300e30aa944c76f19ae3254b5a82dd146a0e245e28abd194e2d4432797012e16154405483cf196e21ecb8e883308fe114216ec5e50c9e1c4437897f305ba0b146158709278139eebf98a348edf39ec3b796b50cca51bc34b8c950eaa329c6158cd52f5e154416385930e26331408d92b89cf75ad43b7866528de32543788c2b19aa2d44163836902364a246698e7b2ff22f12944c5df0cb6601273dc7070cca51bc34392f7306239ec30484c125120934b554e7b8e0e1994a3782bb0d0e4bdcc1886b93046182423592890a7e0934b7996aa8edf4a8c66e8c952d6a1994a378c2b058e1c443aa86f10e565cf42938cc5096a14343b78541194e0dac08d92b90b2218c473d8cd30eca1cd45a8476f8cca51bc61589bb137e1a5c3b793c906ce334cbf78b50ae7b1994a378c2b058e1c44395973d178a60dc5a85839879e44e2c1bc36929a560d6098978ab06700a40bc573d8cca51bc15d868125ee1804c1985ff306a60b4b9e9820b06b199497b85ff0d020aec35c9735095160ce03c8339076560c633282bb0d0e1ad435c97c5304610a406584a8ae7b1994b9e582d819660b2c0dc1592ced4fde217869b27ee118abe2c07b017e4eb2b9ec68105764bdc35c85cb2f8a12a2b9ac4bb3036463ab5ad73d192a1bc4b5a983119b6331438a886f19ae5cd4be45831ad6a1bc466d8cc519ba12d4286871507122f1455e97c9119a231c42a9185248232dc21b80cb239e0f74276812703755ad666d957b0de21cacb5a89bd1382337466b8711071219443378bc5157a154c3ac88cf118e2214446918524fa60c466a85e10b861a6c23f84592e3a32dac18c7270d1a5d4cc1083f5239a60aab5ac6f10e5626f44e08cdd07122f1455e96b519aa164c33a97c9119e329c2ac91a1196e60745a856b585765ad2c17d37b244a4902c16c69328f20fdcb2a8477053a10a415d94feaea70934ba956b58d0e12ecc1083f50ab214dc0848649087a05b4b5a8298b0431c9c25d850709fa17440989676ae7b1cacc10957b2e796086c108c95304e336ac15c559021160a60b18108b04f1bc466e83732f921c444639185238e48bc316867b06965e6465b5825a5ee608e14b823127595fa633197e8b0431cacb9ec5272e795f6e12397e6ae7b5f6c6625735919e233444288772e6a4a8c66a57358de2178433691cb0b861cbc66283dd0a125cd2aafc6f10bca5cf2a14c5e52abe54ba1c0c381241618f4a14581f8aa202a4b7581a7034a039c08c81c2b03b1d5412296e7885e5b9a9d1c6f12745606e39383f72ae253cc283581984620842ab7c173248e55bac0bc5e10b856056388927cb027213426c58118cb61e82c07d199146960362cc86151d3d4c369869344aecb12d4bb2580b858e)) (q (ReplayFast.packedGroup 6 0x5efe1269358840b032c8c784372e5e1a4cb8e91cf03760934102841b093e04c48f9967aae5f032c21b91cd07e2473a4cec5530de22674a3c8c93096a143437884d52e5e198c64783cf192d5cbea3c8c93096a1bc428684d507921a2cb978c97235a16e436a870b31a55cbea3c8c93096a143437884d5079e323a4d0c22d03a60a1c105499d90922334a2e8b488fab1bc4c7187110a121f5464f98cf0a9e267446788cd0cea19bc978884910ee326464d872f0e665554c728c968fab325438885090faa326c9f19399192d267637898e3192a1c4428489a1133a633c2a7865d119e233446392f1111a212442a8877230a1cbc399922f0bb608a4bdf841531ca325c2398c9b0bc2123464c94790d16324c25a91d3029610dc3c7972f08e963962ed86f10bbe553c64c84b528f2324abdfc387063e1bc44cf89a307660a8c3508c9b08e65b6c64b97bf1925638e64a87110a1226844ce847f093a160c6478c9b0ca619bc37893e3192e4f2464f98cf0a9e233c466909f111a21dc34d86a10e6617bc2f6814f24451f5624e85570b15003e3d887d5001d638629986e8b1bf1c043b458dda11a426c2678fb8b1b713cc23b51db815219848ed5813b0261feac38c509099e61c2c6cc0af2d4209541b158d787e61ca2a0dc24f283546a633194390bee46a2c6ad22d31a708ac2e957d78cb65f5ac06c59730195f2637b97c887a310441e856e5831e5b92c68c49d2d1d07a611481e8825f01ac097577d8cc65df2c00c7193001523637d948cafab1c5cbea58cf8dee5f02999c6fb26655bbe32896eea8ef196ca3b58cd8cca51ba0fbc1d103ed0b7e37982deac670144b1955d5806e5752c65c3952f8937962ef8de4b1930cb41c258c7879e20d497b847f0bb65904aa59332b18b120cbb858c3af1603bc0dd58c186d60dbc5a34f339e6642747db819d1dcd4a962ab92a50ed249cc36a86410f054a9631b863b254a1e0a0f5c39903d562fe09c802301a162f609c8023021603440dc58bb873221bac5cc6410a6d62de36a9278b16b109c25458b386d22ea2c44c081311162c63919210b15f1b543c158a3915a628ac56c233076962ae1c19274b1530a8cb7558a79b1262969268b8cb1472334be4553f8e1254fac50c049008a13b2c4fc84910ee5d92c40d8812821627633396f4b1374a3c2be589996364f8c5875897879e622ac4ac4190ba1624e03c84a8aa5b177c9d1952d269960863459820b103177cc40540d897610dc8d095710b065032c48c67108c9623eb5080af087a4632c46c0cb239d5dc62179770b1171204b20588980f212aaaacc66d0bc25562c43c671090a1a6ac42c66d0d35620e333946eb1034eec9a6587f87324a8ac3ec7250dd2141c90381592a2604d2c3dc6670e0e1444378884910ee5d22c3cc3c90bb64e6ac3bc72530eb0e643c35559aab24d32a5bd4b70e6561ceb6d86bab0e31124c37c47f0b195d26ba4934cb0db091c1a3526f8ca649ba40bc671090a205ac1bc727306d6086c109734b0d7030407c58698ab25c8ac33c4850d41619624486530d41618e337869ab0c3194c5be56e78cf65b9ac2fd47915f146e62af91b8aefb1a04bbe54c7a7f615f245bc8b9116e1e448c294c6b0bb17b43c757418cba5d02c2dc5910cb261663aa867d048e224aa41d483232d615e3aa82450caa224ac2ac163233955b6377956cb0a712cc29f58518a8e15fa6a1c4850912350ac27c3f32399613633d855f2a41612e0c89008b09312742c55847809a04c49685845893a16341da93210d7618eca0694f5847a53d25a0c36f06d62d02c21c50f0af960861fb9820b0830aec02a583f87ba2282c1ec5e1117960ee3329320a323157c8c8583787ee141ac1ac559233d60c62af84850af960b633292f6b04f0f3c23f9640a72314e429d86d92721600633d85610f015bfe33e96feafff0e540db57fd9fc23ee40bf81951f4a4d7c76457f9af26057c2c457ef8c76190435a57e98e4e1a342e957d980f601e419c4f0780fe3c1abdac6bb2f5f58342c657938b1259a42c5571783123ba2b7fc67b17f55bde1d083b0adb7554c2c6851925550fbe2ff87270d020fbc2e8568385765a0aadbc591079e5c5aaabc1b5036e0e54adf54d5951e51e454a508b872a5a924dfc7270a0126ee91d8b6e904b490491d8b6288cb10bc241923b24de1a6c22682270bb6029c0519557055e0f743f595b708c90c8e25d87272572422c27e432180f260d2177c5e111410b76385976480231bc40088387137e26ec16e8367104a0dfc1c18c9516a230ac122953b02360b1c406880b101e1f8c42487f70f7e0bbc17883230642076c0f28cd30e0e199c9e485bd0a820f2426e8513194e02a4b7592230351209600896ff19b6004416e83a3074a0d9c1c386f10e56337438896f7192a5b6c2938cc5096a1434bc994d5213643bc163814f01ce0894192880110495bde1b38387071e2f145a8867d0cbe4fba16ec01105ba5bfc66e42ddadee47a46698ca705ba335c332946f185647ac5a842ddadee00441c382dd14695d963789764ae7b0dd4b93c243054a5baab7bc0112dee5bfe1cc8abcadef336c66e871100220e1cb7b838f178a19f491788d90f2259f45a856f799b61cac64a96db0a4e3314286837322515b6e64a8cdb00220e1cc1356cbaf6a49c2b5ac6632d3b1c2cb654797848e) (q (ReplayFast.packedGroup 6 0x123625a848c8bcf1b6436a85068b9310dc8ce81ab31a260d2246c50b09a910c63a9867b085e224c40688dd28ea0d1a12dc4812ee103fe2e48d7b04b61c1438480ff0ace15742188dbd25f63672218d92d01fe1c1438485670a8a1724c908d49094e12242ac916a8597177458940ff8b921c1438486d901fe60d46c740ff8b921c1407f8cbe8393123422880e30d4103fe232992d0db2467c2a09411119e4bc407f940d32521c1467585dd266664c207fc70519e21c14c988ccd0e0a2b1412d992d08ca633c46792f10cde4ccc2f385c90e0a1b6407f919d197d03fe3828465325a633c46792f113aa096c38c86eb0a9e1d4c25a87db119a21241e784db01fe231c8c2922f291a23443df86570b220b6c0b18173325e1f8c3a983730686224c2198431039200dc3c682cb0f86607a2e4d92d1af6096c23287050ac217246de99231aa9172612d8d7b0cf61194c9686570ea6164438282db0db22e7c29b85412822233c9788831110a608458c92611aea34d41e7842f2e824ccca46964130b609241118415113211643e587d10fa6222c2f9871703fe1722c10c465324664c25cfc705195e10b4232992d0cae1c142a783cf319e648c4678831089e02a45cf5663ad4210640548f229ba319bc36c86d5110a2234450869b07ba11fc23a850708ee5a64b314d7bb25a1194c95825b325219bc38288c7230a1de438c8ccd04b664a433788c7230a1dfc1c3928b119e22343828d7b08ca64c4c9a99231b1e60846e8593588ca193c24486a1054664ce1d98305076164c63828caeb25f1c1464e4d7b84b664a423287051af664b465799238c9e153c1e79923319d64b6382870919ed35ee33784650e161c1438486d90daa64b446e88d925e21e44c97919f0a8250446bd83cf2666176c2ee8df10d1617462e8841922b164be23287050e1264ac6d1592d8e0a1de438c8cbf0e0a64b4a068cccb25b4a2c3828ceab257154ca0859298e0a33c2c10c70530416446337877e963f1214a8c88c9235d096e12d99110e121c1458f59278daa48429dcc5552771649607b84aab24748fcb9059218e12642e36c983484b7154cc8586d52422648423299110e0a1bac3c193fd0cd6648c57186570ea216441e784832e425dc4417883110ca233ca4693330ec2177412d8b98b2471c145785921b2221c1458c59178a9e4ccc9738760ae7f5cfc34d5911ae32642e3828cf8b09f0b0c1d957198daa61d2ab5c395322d1196382870b08ca338a9f9c6d523d9209611485110a8a15f420a8ddc88cb1194c9088c7230a6444388870b0cfa48bc1c383892ad6325a35bc6eb0db24fca232c70b178e50fc3858465072a2afa232c70b0d6e1b64c91990b3222209418f96c1198e1bac38887330a1255c465c830504e632a432e854f319e233c418883b111a2afcb418ce10cde1192412c70b104a645467048258d6e1b5434697393222642c38586510cde648446788c710621f8c41d888d230a5d4c55f86511952153cb8c89f1104a343c21b96a5309e6232412c66f04e61194412571986e60ecc151971916a56486c85870b3241648ec85870b11721e44c90d8cf1951647e328991d8aa61d62c88c6b727fa6442c8dc6512a3164463858ce6afab1ab43255569881a4baa90ac67d048e0e241b992152f91523e02480472fa934ae01a803909b929f61c895688d6f642ca4786b70cfa1c44c888387245e23643c8967d322234ac1c8870b14f9523e69599110722523c3858b10b22334acab5c37d0db60d7c3858173157d34aea4786b732161c2cab58de11a561c4433e8389323248baab5c70b192e1c2cab5948f19cd55ae35b990b0712646492d548f8daa1e0c38587050d06185433586410daa484435b990b0dd61b64670929919be19443ac88cf110a1d442c987130bc245f4abb923704ea32e4449845f0b8537762bf857d029e03a4ae94b678726523ca024785a776633a35bd91116ce1adc3858ce70daa1a443c24b678e161adc1cb8ce68d6f1adc00899112ad60e1cc85870b1bba50fc3758d2b0aa6497432f8b669bbb642c3858ddd32332364934c7912f9137763888a3524b648bc6ee867b1b2610dc24e9269161555ae3858cdf3216154cc88870b157e642c385956b19c2645eb418305322955ae33a87110dd619442f092372ad60a8c18283b2b22b0aec1d946b78d6e64463858bc68d6f6444c8a86eb3216151428899130e261c2c6738675322e1de49fd857d11b6236423f88770f224d343ac85db0c9a338434382bb0d6d645e2b3870b0e12157c2ae8cb925f6331ac8ac70b19bd644638586d53221644e38986510bc255fac88d1ed178d55de32897372aee1d62c87c39106fa55a2c86c8030649642e385870919c9642646e88db25e221dc2655907854a2a0aa64c711299260525fec6710ce62ff2919d233245d64162f085dd1bcd640e040807f0c321d32c80d185300163fe30386bab1fb097422753dd890210bc9ee53978e024e5a265c711099563eec0a98f9891212b29c7c097271d63de23a98f5883a0ff23a5c7210e954a7e33186072bfa4d1c2da86b3253e1d1ab01c4292c0563ce21b988cb1e31a3c8c4549d909620c43f18451089a0f24319949cb1df149c8ba58eda3aa62d2c75c55d31d31c6493e58e7890a19442be88c90eb163961cc945eb1c7032c93491cf09320ff2c69c7110ef1) (ReplayFast.packedGroup 6 0x461456c954f28d648bc368836706fa18b4a308acca4ef195c26f87110ace50342b18ad910c20f3cc67854f1a6a210446788c725e220c48c29333245e17a4315844f0892039424a4beb88ca244c07f87110cf62fac91752199576475c14280ff0e22119438587090dd61b64286855d0ac200449018ae515b2467c2a09411116e231c8e5956d230a176c570922f093a19f435d82bb1519480e2ae80110a1a1c441e78d9d31324d24340849d086e467423a96631505475e07f84650e122b1c56091d7319e2ada8ebc8cf25e24e8c55b45d181fe11942ef87110dd61b6436a85d09e3f14346ce445788ae224a6bdd56b195a35ec6744e7b997a55ac5e04d9d879e633c9f29416943f1c4450f4d8f8bbe4f0a6bdc46501fe177c37586d90daa4e8c9c088730a1221c4c1f84fc9aeb195c388866f0bca34d4a97869d0d3655b4b498731079a087c075851509225fd41924d35ae162b3e97398ce943f177c9e288a08ba352cc92d83dd11b613f443b93f0867b1a1423a428581fe1c44232833d050a19f45f58778850b03fc19e86eb08ca34d414285d12ad61c2c36a8bbf17920f3c34091592a8e625219ec2850ba255ac3848bcf01fe1c4423285910e121bac36c867d067a143425a8a1f071232c43c08659079e237446d9859109210b494c84d4943f1744412c7090db6209219ec5d101fe119438486db067a2096c878c9e867b19f43888591071232c466787810cb22374978985927464ccc2178ced0bb651e4660428581fe119438486d9050a0cf4008830f104a35dc32c83cf0a8660d46cf988b251e4642412c0ff050a0044187833d0e22119438482db0dd61b644238545119a231cc1a93fb109221dc8c28d2b269a1ccc3bc867b143e209219ec28501fe1194488830f8a220042142c56701fe1c4423286eb0db20a1432b90a1061e0cf42848acf0b1645b42a080e9282223344638877230a1ccc3bc814f0cf6070c3e388410e5e17a424a4acf8b06109c8cf8539095601e407a94e11e650cf623280ff050a195c85087110e161c14375858d0b121504a089467119a0e1c43b833d250a0c14185984b22610cf6398917d063e59cc1d9430fb02a19bc2f2891111ba142444692190b190a1636d85d1321e03fc23287090dd62b3c142830f19e660542f2891111ba40246ce92f1099e5c6a142c2db19e644c4c0a89112fe6145419e82852a4d2b3e69b8d7b1cf5188632d92a88ba335d4567862101fe119438486eb0ba239ec78f943f1b1d3c7e38480ff159e1744c0a8b1a9cf734dcc0a85e52fe6532446e88db0da24bc4424954f1a1136f63848cce8ba32b3c310870915aa50fc56787091536119438480ff159e50fc1be8dbd15ca0f3c34087110e161b5433e877911ba4bc499985db0ba136f65678709196203fc3888acf0e1242043bc88dd25e2119436d93a31736636493b4d9d91ba4bc49998b7c9b1f2b3c07f84650e12363c46e8acf01fe1194384867d111a2c6c32785e5320e1a726c7c8dd25e23074b858bec9aeb15446ba4d7bb21260526bacacf0e122b92567c0ff08ca1bac5678d358cae1c442ef928b11ba236c46c92f110ee1e44bb39410959f03fc388862108ca1b6456788cd11b650443bc85410cf619f48cf8d34959f11945678beb91b21e44c954acf90ee03fc38886210daa1de4335867b0cfa2facbe380ff1a6a1adc567943f152134d6566943f151d2fae64c943f15292f4e1f88474973f19ec33e8bd296271b6436a84fc8c431c245638b1301fe188400884650daa195c998962d119a19ac33a867b15722b04be3940d15752c6621b98d093830dbc5ad4341885e616a142c711302a193c3378e7b2d1a546c46e8341044a480c07589c1050a200c3f782ae96270dcc489c709158d24463889815295a55b2310c0ff0e22188423288db11b2237c3c88795108e2442310c91301fe1c4438487790c4219f458c8b132a312cbea6a8a9096332b54a1f8a9a922703fc3888b1911b6236446f87910f2a119448886572a55244643b80ff08ca1c2416d86eb1222244c288934d0e6617a42f585471bb92c663848ac701fe1c443bc86212a562c4e07f82db0dd623443ca88cd10ee1c4447888f50a224d34412873291331c242b3990a8eff48943bf48478cae54623edd54b312d0a0e285949e81ff1f6c38280ff05062e9a1a2c54f2cfa0d144674283b25a1c143ed80ff1afa0dec42340ff88ca64b407f88cf325503fe44c992d01fe1c142a78b1916260a0cab58b2e96331194c9686571062153c1e792f1291a10cc07f86eb06892c4e3828a8093ab20c421798fd2dcd10ce31998fc850711941e78831325a195c07f87050dd61b6c14183891626113c31989d5068b0decb4a42838cfa4bc423293330bb652341e78831325a195c07f870505b61bac36d834508662c4c22782830c665a52589c0a913ab27541be8b6a88670d9c1bd89d485071fa44188451089e11fc3198433085e1aec151828304fe037c05b92b32955275653e8b6a868b1194c9686570b220d1244cc89908ca64b432b80ff0b221c144ea8d0715c655ac5f5834587121bac36c9371068a61624eac7050db60df453e8ae29133154cc96488b81523c7a423c465325a195c38287db0aa61bac3b088cf106203fc1e78ba72d2a02a48eb47dbb16e03fa3e5c84710d1096e1e786590a86096a2f9c61b0d75))))) (q (q (q (ReplayFast.packedGroup 6 0xa94b8396ea97d320cc5f44dd98bee5eda6e1c41b07f9211e38d88469b7b03fc322843d2ebd363ebb0853e9aeb1c5c3c046cd8dbe1e0a102c4c1098618ec10244398872031c23e4625a4da0d32228c6cd0d821b1c36788d688971144312844a9a8f16642cb861a9a8b633c973948c9a6b4a5c69a86c529a134d691786bf252d305e328875a97d316443aa824530212d9e2c88659085e1e82589c65128e5244e11b81f4908f19dc90f47ed88760f1a384c6ff02360bc22f5c68324fd17a62aa865d279917464399185246117261878dd90a16370a232c1b7012e06ea142c0ff007e00f418c4205887a5a720f3c47b025103fe2e881e71b1e03fa0f3c5c9040903fe07f81e70a1a1c5410284650e121bac36a92790bd24f8c6ce82848bd3081436a927901fe079c28687090dd635146a58d470aa6644a2e8c46501fe079c28685e90dd6367458985d0879b156c1e645e98bd2244a1e6c4b50e2a143432b88470a8a233c46688d125e2212442a88770f2a0f3469598a123965b042f58ddc8bd35c6410242859bda2c4c6cf425b8b22096a0f3c28503ce081423287090daa55445b387ed0bd233ca3f6c0ff08ca0a1410295510daa61d45618d35156d0a1614298b704090a1666580ff08ca0a146de45e98ce6193c9b78591193e33043aa82472f7632c42a083cf3189079e0f38d751786554410241e783ce332c10280ff08ca1c249bc8c1d27fa305c2ef889917d117462e88caa83cf079c10287090daa47b45e741e788ca03fc69a82050daa47b45df4007843e0abc3f687cd0f3a001c0f343cd879a17a42d146898d1249c26e8d6bd0f15363ec9382049af74a549984d75a7e608125f5c6d1069d2c4e38a83e30cee363a567c35b2375287e38a92ec93ab19e42e146218b2218823edc6592666150c3ed499d8eaa5f6a182c7130a8a62020e7c1cf04ad0816102870919f6119432b8305040a1bac659991706f62d7244ccacf2665209646698ce86170df41c883ae860b03fc23285e5040a20941858d790bbe37bc2ed8f1f1b8251e41828da0904b1194185865701fe177c1028709104a35cc2a788991ba60c3ca8c8d9d119e36ec418989725f6366a44cc30b08ca03fc2ef8205104a35cc2ed86eb1132366c24e86bb173a0aec1a2824318352266185846501fe177c1028825060a35ca412c30b0ba211942ed820501fe0c1478f8cc328f233423eac24306891dbe35986b501ee12a2385c71527950efe84d81951e610c2e102870919f50c162a7842f08ca0f3c32b80ff28225c0478f88cf119a4bc4418884926664e8c22785db077e119407f9333079e1bac38591530e5a43fc182830b2232066c7fa470b8a1213740c7908c877f081438586d908320efc1ec83db266e1b545898dc12c5636ea382d26911711ade9dd95d88ba3081465985c98d1262ba265c5e50ce60a9491b44c58d160fdcc1b81ab08f9115e32c9826840b081435b42859a6a3292102c2050db6643c3848285193e1b6cc8784650cae64ac2a988cf10623244647842f23062d22142c0ff040a0a14388875308ca164416d86eb098a195c90a97c9119e233446392f1111a21dc8c285c90cde179426593c117d61a6c51a834308ad17262e484650b2239ec656867b303a2d5a2e4c4650b221a5cab58e7b177e19ecc0e8b24898b03fc38884650b221c246608cb10cb25c042178cf32ad62f3c1c4918b16b5081607f871108ca1c1438486d90daa10dc8ce85c90faa20943b784c519e633b4102864f0bca374428088bf0a1255b2262c6d90e0a20943b785c90faa03fc8cf854108a61c4423282db0dd6195ca088beb119e233467492f110ee48542ef85a30e5e2f2c2628d7a840b1b648ce81ad009a1c143b780ff086e1c44232870919e6276c676864f0bca17446e88389117e2f3cab68205061d20962e487d50db2467c2a0845301fe1c44232870905b61bac412850d113233cc9f18cb0913314345f58d9d195920966658beb199d1f5636c8709306a1a1436c870901fe467421b84650e161c14375956b31a212740d784750b1a64cc1ee84190a12287c3ea831102be0ebc1b38825179e32c41c49838904b195c9468bc31b3a2efa3eac43731a2012c24e876f13965b6a2e4c6d9233e150422986db321e03fc23287050e120b6c37586d5104a5044467888517d627542e488990faa1dbc2838c9907ba177c45047d5933a1b6cc8780ff002212743ea8cfe933b119436c919f0a822094a0888cd10ee1b6cc8780ff2396176c2ef899d1931275641286db321e03fc23289d51a3a14346ce8d0497d750444668877119e223497887110bca4d346ba49d588ca1b648cf8541104a50444678657233a10dc36d990f01fe1c143b78c990bbe374464d47d58faa16323b7d4792ae25034c0d98368d6f244c14286b70eee475c07f84650e161c2436c876f13aa2ae4b9a8abb24062ada4eac4650b222adcc6788cf303a29ca3b7c2850d6e475c36a876f13aa50fc55a476f870e09cc47988f7156a0df48df94050ede566c321802f27a65ddc1f98a6f9576158455c49d592260a148eb80ff08ca1c2c38486d9151a195c2df87530b220f3cc67854f119e4bc4a4693330bb629bc4ea8b2f29aa480a45bc38915351ade90c91d7050a03fc38884650dd6244c32b8beb24ee004418785452a3222dc46788cd118e1adc39992f11092) (ReplayFast.packedGroup 6 0x842d183870dba18fc32386390dae0a6410b87470d6a320a2d1c59719ce008436e86d7183e168c3a385db1c9e397c1c1837f16ba30d44cd8ca09cbf33ec2cb8ce70dea195c60f85a31c9e0d9c36e86d700421d1c2ed99171965393e01083b48b47307c2cb8ce7004218fc37286390dae168c3b58cfb19061ad435c951b046e0c545ae93071869168e2cc8cef0b2e339c67c85df301a33e460f863f0c721a5cb4e86b9042e546c10a82371c9e0d9c2cb8ce70dde166467785df13c227940108e6d1ce639747338e511d2a039c0a78e2719f6195c99888cf25e2168c20795d503ca0aca713c5971c4e339a727c3670b3233bc389859719ce1bbc2ef85091cba1cbc45c8791266233ec713c38316ba079461a4c1f983e37964f189e700421b7437285970b3a1b5c6f287470e9229a411d8611058202140fa815d062a389c61a4de58dae18e43b58cfb0b2e0084372859d1d02320c15f8b5d03ea0ddc18a8c3499071664677859719ce553c67c4c1f874a3a0a534c6dd0b2e166436b954b0e8d296e2cc859d045a083a4aac03d0b3a166c04b8105005d0bb61229460842f16642ce8231041d05be96d8d3f31663232010c2171d3e085c31f863902de008435a8cf4804305bc52d8cf5047200840af83390dca29a432383a706ba0a8c36b86390ed6085c18f863f0b2e1acc1608067084e4aac5268a6d12aa5c041764a5b847229a4010815f042e18fc37285970c72166436b832f2f3a379435982c1084e4aac52d8a4c82df29a473e86972bb20cbc6418c1f02de1b5c31c876b1cd2397a641d5d9065e320c2cb86d70c7229a43b58e5f0c8e1b942cc8e4f074e0d74a08836d255234caa08ca691d0139a696d8e809c9f578472783771cd129a610b8e9f1cfa29a41d183a9042e5c1c60f8e1b9cce386c7414e4f854a578260fc5970b32306c60f85dd1829008610b86dd0dae1d140108e4e94d318fc32383a907460a620b7c63f0c8e1b949d4838f07520a62010c59d0b2e085c31c863f0d6a0afc0fa86e52e0e191c1d3835d0dae4a0c35986dd0e8a397474f8a691d02099470c8ce72d1a0cb4010816e9c9f379474f4e478b2e166c1ec4e3f9b9a17746eb4def9c7e391a6f2d5d90b2e16646788de51bdd38fe71f85c11c9d39de73b8e9e9d17195c37a9631282139f62cc859d2b4939e62a38ddb8aa6376a73bce670b823a2a73ad5f3023d397e2cb85992d21396618192c682df3a7c74285a11cb905ae0b5816f2485395e37d96ba9c3709dc73642178b2e339c10b832f2b4230d472e81e516b9085e2cc85970c2a08f4a8d861b01025c2c19c98cd0856107c20186972d7a1674107863f0c8e1b9431c86b912260e9ca71835d042e125c5d4884386e62dba24bc36f06f634fa10bce591c8639f473c8e571cbe39dc0a880e9008e085c03292eb1086116c24b8e1b293639d2500c7e704dd266ea3b97eb2a750bb64cd82ed140138ee71d8e23831e05f47115719847a546a5cbc23b1a8d29a62cb859914d22e5a9ddd3bb0ec15c2e31f863907521ae2b83c63f0c724ad2b46d2db2d1a323296dd2db2e030ddc1b88c44ad7b165c2cc823d2d7939d67058e75088a39e2b5ec4250c355aee32b9916ab3f567c71953bba7764eba35bc6b70e6138ee71d8e24ad671bd49b856ad8b32167415f82bb04195a7631f86390d694c1e1bb930694d32e9c2ef8b9c94b7296c2ef8a68ad235aec6f5568d9bd607945d44c838b2e166463d85dd190559ce33686711b35598e72e8e7305d238cab2fc23124a559062cb859900fa01ec30c562b89122e4aaecc5992bb157862cb85992e895766aec85e50bba37caaecc5970b325acc6f4556b8d3239b2a61c5970b3a530a176c2c70dfa09140f2934526520bb2aa7c5df3019552e3a4842b26c939560858e54aa5b57b4a93c427095d546e2148d46aa33046c64554db82363232a6ac63d0c861ad29a9c0ff2f3a4d4aa68d4d1206e062c77454d18302065c76c419d833a3ee40cb8ec8833b064c0ce54c9884e4b4429852b1884e4ac2a55d05f1dd20984835549f802233620cec19d1dd151d684f916b0ae645e2a35d09f22e215ec8b55467823607947e0541d8c6e597aa06ce191c66063c72853f3807a00ec01f8fc11de2063c82f499586ea26529f8c5790aee45a29f1c30f0e654f4e32e86ed0bc255d49bd53cb8c22184c04253c58daa1b6425c53c39f1611848ae53c18dda644a9bcd16d22c6116c7c752ed80d601bc29450ff886e43fa959c67b31a54aa62ee8c98a53310742138474a52f1a14ab05295854e4734b4852938bfa5d0a947c379182d4a3620e85b309ea00ac1fc528586fe49d28f0c7132a5912e602680510a0d12de57e855d1609029e0538ac283bf2bf42b08aee83471b84b5640a7993605cc053958f139e46f2053c3911935028e08d85e911a21efc0d380a3014e068c4668849119e4bc437b865d079e645ca4693e709ba088c20b81df096e12e40a891e091170f3c445527f879e3fc26e8c17325261b843738dd089cb1384272902aa4ef0144af0526d82364022934c6fb0a8656da90fd18d0c82536a90cc1ad29e5131625d8437098a5cd2901c36f283902e6032879d10521ea405c83e6a3db0dc4122838923af19f469a51bb883612aa8c5c2453151454e08d8ff09e0b063c78250ff8d1e11f273dc80d0d8a61b26eec6530ce6)) (q (ReplayFast.packedGroup 6 0x5b9c4db85db139651e44d74365826a2494131943f12e607946a289a6826b271403a80730a260ce48f988c7238e233c446813504c6249432f91490eae0d9419d8973139654ec1c3839b0bb617dc4e7866f0d3a0a8c1d5439b924a0d94122851304c64b048f988c7238e25cc163834d02c600fc02085bb0b721b6431d853e86cb144c01f804111ca16ec2dc86db0c7a0d944bb839b11dd0d968f988d10f7e24941318377133e269c1c783650a9e058ca4048e5a3e6233443b914904c6274c37687110bb61cbc28691f3119a21dc13189d30dda452438885db0e5e1424467888d026a249432f8073002e267c4e589b7049e0e3c34685f70e4e273c337869d2a720a8cb09829d240e13fc64184be8a2747cc4668877119e223413189250cbe45244e986ed0e2200fc02082db01fe2714a8185bb0cc6176c398872f02a600c447289cf0a2619bc34e82ad130d04d613189250cbe45244e986ed0e2200f401f813511b6236443b879123361d6c1b3837113e2468c398831f2b4b0c4c4b94135826a47ce13189d30dda249432f837b0eb527c64c2943f13e104d64e981352346271209ac8cd10ee233c44688852292098c4e9925b070e4a2c33a89250cbe1bb43888731114204d418f84590d3664544e751a3807e01042ed85e10b7216fe33189ce826b233443b88cf110a452413189d324b60e1c945807100ea01cc03b85bf23e61bb438880150e5e228428483dd09c226dc4d784ff1cd604d28a9c66f0ca2560a131c9a713b638844e989252292098c8f5897284c70f3c3e6803b008201d403b98cd0706187c4e7866f0bca5b4c7908263222d222e01d804122a624844458984a2a700f402091a3079e454a8d1c03d007624fc054811b1d8945be01d80411e72456c222916e898b13148c75191a322468c9594e899d12464aad0c55f2565567e2af867b2b0555ae2f08a3e8d6f1bb417582e90d6d532e33185bca7030e0c4c452c98b224b22818c1e51dd53ece32686570ca25bd45204ee39f663b8c0c19030a61b19443b14b1f8ca22c7a954c7cd149626648f58a16a29f0f3c0548ef6a2934e144f151479d723eac0be8f9c9cd7032cb2a967a9cab1c94a654b1f8ab62c7a71cc3e3243927ee4f887cd13f538864e287cd13b5387e38985e12699385632b865f127d0bb632f82ec9c23164444787dd2689383e37d93809c1b0fec2834e0ba8ee0da498647858f0a472a704c30f322520862a78896902347ac4a847d18ca249723e6c70731391e96408953a838b23f42b088fa8157038c13081c50fa21f3441087a507a200340554e0781de5f0a2e5c231083e172c30c4e0181e2106c23795cb07f537f634c84150fe1304606f961c923752a407f83088f1711fc2c245c18b82453c22d91488b83118422e914687d338dc1e4959e80c7018c72840c5aad6141a031c0631c6e038406d8e6b1c3e38446fe93651d063854704956b1c1e0ee42e080c51c021e2c701810112360fa423d95ae923755ac70784e71c251e2e71b956b1c1e0ee44aa8dff1c26139cb0a88a2818b038470f8e6b1c224d9470a80db1bfa3a0c704956b1c1e17043c5804b1caa03123c5ce370b2e166401f878b147d031670f80e11cd6036c6fe8e831c1238449b28e152ad6383c2e0804b1c6e1b7437186470dca165c2cc8e031c4200f40aa80c51c160d8c64c833f1c1a06c448d84fd256208cc585878b8b42381a062ce21007a4aa470f80e11cd6036c6fe8e831c1238449b28e152ad6383c2e08e372986381c2d083a50dba18fc32386e50b2e1664706836519322c2c062878b1c723042710c0e11c3e380c70f80e102f637fa70fce1f01b65704710556b88de16642cd963aa6cb10a49b24e6d87720f923ebc7d7025139ae0738e6c8f3f101c3cf428f81de0a3a70fc0e901ce387c72f8e6aa5530134954554f8dfa6012730c049008e3982738c14f1ce1387e0748e1e9b9f373c66c52898c9e4a2273bce7714594d962cb85990d624d92aa5c4b509b55046118829a9d0f3a7cab58e8c9d0b1b7437186e50dae363a723c63f0b2e18e42cc8615172e1ae271cc389004138de7238e849c6b38e471b84e109c638d271bce8709ce38da987c081023d4c1e21395c2a5b70574213852e9b9f165c2cc8dcea553040c9214955809625526e1c5990b36370a5c1cb830152353a929c30f0a2d3a0e116828d24a539f645c872e9ce7165c2ce89129cd31964aa6428f851e5772733c1ab277d397e04793609c9f0a8452d829c842f18fc31c96ad042e597c35a4217842e18e497b88351c4f08c4a8d42178dba1b5c73e82169c37177c2ee8cf0990706ac1b24217842e1d1a60fc5db0e8d168e025804f05410f5e34e9235182d00862cb8ce700422d7432d8e1b0b460a8c31c86d70ed651bc1b3837f1c4e30d46509477048a4c3a010c5a313c6279c01086e50dae320ca6182c1183e30d418c83d71bcb1b7436b87470e9205749e543d78b46307c61a94c300421b9436b831919060afc1608cf907ae1ac45cb842b29c6163466e43d78c7e18e435983d72b51307e7278bd10b4633ec5ae82431bca0d9c151859919de165c67380210dba1b5c0f293450fc22194b4997d70bb6307a727c5a30576320e2d1802114d2320a70dc59919de165c67380210dba1b5c2ed85df183f1d1c67c45a38b460e1c2cc859d183e084c70d8bd0983f) (q (ReplayFast.packedGroup 6 0x3bec13290aa92030e0c4804947807a01048fd90691f4e133c832493f800e005c03a820b2df124be431956a923b1bf4a3649019022509c48e87010e3a24bc1c3839907461d1c2ed88ef11f21f34480899b11cd24bea2f8810923b25cc1d5807300ee14c448e83ab002200f408d892b8a22400a48ec7cd148a252c8f58a129133001c12382451239204644c826110212266130889914ce0eac3e68a4b00e201d403b98cd0c3e12c45308a170bca45ba44cc26111322046954895087570eac40888e38cca4e5a2e0c5c11f063e1422c8f809023098400392a512de29844718a1700e201d44a882c3054a20421d5c3ab11c71f34130807500e601c403b92a514990eae13083ab254a299a408c03b0082453a1d5c261254a0eacc6689991022285a1d5c2610f9a00f401d804100ea01dc30f8a610bca0eac7f98f212e96066c1c1911690c717942ef8a50903b199434186b4875709841e78a1687371a1424e956084c324943f582610736207444583ab23e6218a445c98d054a248240ec26107560e6c038800700ea0b0c01d803f111624848558efb04ca43841bf881d12f5222e49287eb04c20eac4318071000e01d4161803f2635218e038800700ea0b0c3e6803d0076290449f82a5103f3f3477d818f20d51e661b582e287370eac13087eb0cfa0e6c01e803f07060c4c18f87990e22273c71089250dde193c2f282a52ab51e661d5889913a5132601f80412dea16ec326969a84ff0ba477e4261875609fc49287eb073600f401d98cd09924fcc1308f0d1d920dfc4b981e505d227ec781838907463c6a264c03b007e4d7213fc27f09920d9c1d59581319a144e039807505cb0b9419c851285cf00f401d803f1f82099476442e5807a00fc17282e71f81144e01e803f215a0bac7e944c9875663344b9427f84fe0eaa171c2c729a509fe3cc8925007a00fc02087cd04fe56049418e7f21623f8488c86eb05c607941e7897a85c71d4c4c28a4505d20b8c38884cf0992531213fc7eb0cfa249412187990f9a0e6c1bf881f130a27ec1c4953b058e2034a6987e90e221c5c13f8a450a2628fa40fc7530fd619f449282430f320dfc01d803f0082196c40f881d03ca38447788441217120763f582430cfa25dc40e96ea903f1fac121867d12f627ac9a2881d87121dec3ee4799b19a0eae4ed839b8f320eac40e839b134e274cbc798ce903b1e6415789a70aaa269c4b986f90736194401f912724ba231c4e591852d8648c44e286c9079e4f9a3f5c00712b51e66003895b133e0e6c328863586e6110a223c11b23a5110e1c4879887771c641dd443f86ee19742c881e50886464c21f9447119e1f8c3f58892887f10fc2238a010c69110e1bb865d10e621f4432888f0fce23341378443288d1fae220826e8fab1a049494799848e475a1e8c3711a690eee2ae87788737273c1cd804125ea1bdc003895b138a269c3ea89248737001c4ad89d30cfa1c441cd922f0712267c1d5c2af124a25cc1bb919b119e1f8c4d3800712b6090c03a8017041600f401d803101525bac13b8eb6873723643c898cf134d0abe01e803f01fe0df48d9425986fa24aa125d27d038f489489341358bb6618a003d2070aa6071c1259149240e1bdc8938007026a23343a9803b0082269c492803101524bcca318f231c2e0b144db84c90e3222b2018c11b12e5001e90387570ab20964038807704961a5c25892070dee452489388cf111a194433781c7026a09cc01d8031007e010416d832f055e453485d91011e561a84c31814b04c2038c2088006855f26f424489a684b3481c3ab85590dee45241259127119e2234328866f038e04d401f804104b2222c38185bb0bb61a6c244811b12fd096608d897a8497071c12582591a8909761e7854f135d096615d8041026a4bd490386f70076046c490898512f60dec1e78793068a02a412c8ef684970abc09a41c7a40e04d496081c7067624941b8825d04960abe19789cf308223ca12ec25d1249092e9038757007a00ec1c283d11d720eec13081e51f8e0aec4c641c7a40e1bdc3ab813500620e6c2a988e3125650fc4908379038e0eac4a3865700ce4f3431d88cd125e21241e780a309b6058cc2941c787364b044979149240e19bc37b875304e600f401d80410a9e197489388cf111a3b247fa8e310882111444986a10112071c125821f01c61fac15743d1807a00ec89f43bb941e04d402092f514110e6e12e92c1073607941dd825d014d0eee09a804125ea27121cdc3bb007a00ec020839b12f60f3c0548ebc8777481c09a82db01fe4bcca1f832f07361b84b3e88cf0e8e4bc42ed933313d509769609149240e19bc32f86f7026a1cac3a9803d007600c40208ec91fea38c4132826104ba3f8460b8fcd119e0ea4442888d11263f4c7dc8c8307761104110814f01c2168420883d1103e20744318799291e17c2960c03d007e3f02903c9db124a04d444c8e2112e647ce8f589a6a3471bec32d9806a2a312248a85183929e1f3449f4d4582362632641c66f0d3927c633298de935f511c9739192930f19848c148e586fe49aa44cc03d007e4e02289c1fd25f90eae09a8041127e4bd44a3439b826a01044f892f513e650fc4c643658e3e17f43a2426382fa05ec7644135826a098c492914913a60d944cf8245297a233c4d392f10b221d4c78f88992746) (ReplayFast.packedGroup 6 0x8d4479c233075923be61b80a9002a3c6a475c375187d239e88991e92b3607e485b969f04be4394b2c91c291331bfca50488b8a860f3c8a6450380a2013425d87210a05218e0a8814f0e651fae028804d0976594a3e6c0510096425c7ab845b21251ed653f8a7907c629ea361d91b244a63aa35bc00704a6590a351c15d2b861a8c39085288d470574a78431981fe0c6233cc30f19b2142c57f45ff8c024c722dfc00723cd16e60039602801b1eac41380b7001a0f9226ec1290f6a0e2a26bc767269d132e03e807b0c3910e600386930e4e0fdc2ec988d0872082492f93510266141a264c03500663aca21fc15d12350eae00397832a390bae38a850f2ad90b96338888d1076120c9fb42af84360c9c402812c84d3195412182a504d1099e05282ad04cd0a16439887d238e1f9c1a6818304dd09861b48245058e079437e865b119e233446387e30fee471c13782f103060d3212ccfe1031e3c32106c0f129d5053600386e10dce12e43e0802e82770e2458b412b828e04aa055c4890906343203bcf1d2d9e439a03ac7010bb617743a2871f193101ce26e86c309ad01c60038085255e08ec3a34067800e03dc8f292af0e8d010633186072cc100fe0a684e324a64b84451403d800e0134972401989ea16cc01583fc802f17fc3594015ad9e0ec2009c15909ea16cc946846f0276042c0dc400784c2278c172932f0082004c00c89d3000e0b1414280ff2f3a0e8c95189cb063e0d9c17286f50cae4eea003c07105ca0dcc003831f00820b941309331119a21dc00a93af13964ff44f140158026274a003c01900260b9402086f5041a0984003803d007e0c4c14286e1002a27fc4af89f704b2005c26589f325fe23e200bc55305c9005600c803f007a0c4c1b382e50082226400a800712b6006414286e1268261d447940159af60d1a009c07100320b9402086f50cae0984003803d007e0cbc9798313058a0d9c44c8013002a25ba009c019065e4bcc37080130d2e01042cf80ff00ea01dc3a393fd0c31004e0388261000e005c4b789671132004a00bc075000e005c00c820b01fe098419792f30dc21d1c03392fd27fa2982033c0410b3e01d403b8619007e006401e832f06260d9c97982c500e2091c17280410dea195c0098015a682154ca3040138156019c31d803f003200f4197831306ce4bcc37386e1058a01c417280410dea195c106801500264cb497f838702f24c04a304071841a267a020c20d133e006401f804100e2540c4e24071924a0abc3f5824705ca00641b8807125e60b140398673054a0bac44e88090f221f7c1a68763031609b2175c01925e61b8419780ff183e1a72038c2e506e21fac003801700ea082c175889d00e201ce2df89c480e3006407f826100e601c403a80770d2e19cc152869d0992176c5268a452df224ba175c2e50f2252ea157c2e5003200fc020864d2a063852106c2af003100c63f188cf0ec500661d589730156001c01e803f087e19e49518031041a1a8c00c896d12ca1944175896b0e26402c35b90c0841b00fc02085bb2d1216e200cc031002e01d400383ab0cf24a8c10687cd003100c61d58679254600c400b804100ea01dc30c861d2d16204631b97508f9b451413e90da8d470eac33c92a3087e00c449782eb14aa177452242eb8cf2517c1d540198cf2004c0388007003203447be801700ea001c1d58679254608340098071003203444b9803d007e3d8c7ae8f4304ee0bac1748f691ef20ea47b745138df2144a33cc3ab073223ca30fd45f19e1144e1b6955e887f00c44e743ab84c200c45308019144210fc467888d142e0984003896f075649ba21fc261006229840558a6b12e600ee37c928e80330984018801914c200ec130800712de0eae15289508077098400c8a1700620064130800700e200ec03a82c32f66254200cc3ab00320b9e1ce8dd08033001c47582e700320a9447343abb1e20054009817928f50b9e01898f11211006601889cf05ca00644b9800705ce0e6447542e78ca20e1ca398393133d006601f80412bb61b5438e8077006201d4391861d0b760064b0383fd05ca3ecc4b986f90d1e4a9c21b854108ea1d6423f88cf111a273c00386a10d4619cc497896a85cb02ac4ed403184c2278cac5803101560e12018c26100620b9c4cc871d05c90b9e055804125ea001c00b807504164bf44ed895b124a27144d389cb0ea2090c33c843e8063274c4b9807305ce01dcaa8852d075600f44db803130050eae0558379132a253a173c26113c50b9697f88ee8157240401e803f01562624038890101565604003807505860b944ab8921111625da055c2e5075601cc01e80770a2602ac4bf89910a6224aa055c51301560b9c40887cd0eae00f403a8077319a187c4a59183127e218c80545138156144c03a80770f9a633430f8071075612c400382c300e614c44e78191128d144e05582e5075601cc01d807712fe2644298851103363cc2055c2e5120200f401f95a51202010488c803b1e1a00fc85883ab0f9a001c038801700ea01dc28998cd0c3e082c16184b1226643248709123088a02aa289c07300ea0ce2172c90100e600fc03a82db12f60b9428990b105d20ce487b451392f60b6c28942e592f60b6c4808073007a01d41728fe092f7204438e89010e021dac31b878292ef240401d803f21c2)))) (q (q (ReplayFast.packedGroup 6 0x169c01e89d880b74ecc460858c807b018401e88f131ca278201ec06100b6041c4e189ad007a26d431589a4918312642df403d8e06146c39087450e9218343078337007a4ecc4d7403d8a3659749d9803c911f176c2e1487d8c0e11ca083c05b020e270a2d4c51b0b51041e0308107248223643c898cf1349209618f874c8fcf0a8c9ad4107936a146c281851b0e42518c38187490e8a183419b8335010a00e471b8033006a163407a8ec9020e4eaa030c78b0fce28bc412806114c921e61c88a60904b61dc48640618b4e298c41286f70ace01740308a110cba153c9bd8d2b119e231c28b8831230a215c73f928b10ba158a412c849119a633c50847e78f16169c5318a110c571bdc43c8849104916a6390957280b716a43c587e710fa1964736887b1066213443988710dea159c01980390a9e113c2258e7f0c56016c02e806100be00e401a8d2b09b6145c364885b1082001424a85dd0b8521f637a86591cda21ec4268879807200d42a7954a8fcf169c4ec45a98f16169c2d489d90cae39b443288cd10f6213437a87e70a8200e401a954b1406518c9e689788fcf195c736887b109a1bd42a98d2b0a1216222d4c78b0b4e298c32b8e6d10ca233443e87e70b52252240bc037006a0db4c0545a98b4e298c01980372336263c2d4837b04dd16a6122824313ea50fc4b445a78b4e28442d393991486155ca9f898f23d625222d3c701006a155c95293c92a7e27c4c6f876d0c9a0d9c1bf85a90b4e27a44bc8a07111e28322d4c037006a247c49e89290dfa0b1c43c85a88b4f00d42d38817132e297c524888f8bba0b1c4c645a78cea1d4c2c98037102e09148cb87e10fba21948e3888f085e23042d485a7131523064c18a1b058e5c34b9145a7806e00e42ee85a6902f25d48f589ee8f1700dc7168a57118228dc2ab878b14a61c04505876d27920d9c51e879312811e2e505881714b22394527866f0e2238b452b88c1146e155c01c93c9147a249494485090f1523967168a57118228dc2ab8037007200d43328769279203fc2a89155200e42fc4b395cf1cdd23062a38a0b102e29644728a531206287438885671c5a295c01c8033006e28ac425884d25e220c4460948d08964d3451e847f0912176c3838667235a293cb059296920700cc01c84812b42485c22548e59c5a295c019803912061ef447283672b02293c244844b105e21941b38e2d14ae00dca4691e91479240e7168a57006600dc01c92f11062112c23f84890902293c50e86650d0a1acc303948d147923960198037007200d40d481a702c625048ed884911ca465c3f28833089615ec03948e59c5a295c1228243193223944b14817902e294c38e98751205205e7168a57254a28dc505854b102e28ae01c8035061e01ca40bce2d14ae4a9451b854b102e0d9c01b80391092476c4a048179c5a295c9528a371eae294c40b8a4f0cca1a0c8f4876b24e228f436a8a0b145648449ee8a1c9eaf38b452b92a5146e1c0438e876b23d2282c9088637147a287493893dd1455205e7168a57254a28dc01c8035102e28f43b885411416194c244830f2e664f6c03948179c5a295c9528a37006600e4377952f0bca21ec43292f11066227c45f8817143e287451591a10a82282c7a1c489089516a601b80390dfa16a2795c2f11e434ca41374efd90921fdcb9886d105e13ade9738e6c9cff00cc01c96e89c5b282c32e8e2d006600dc01c86f70aa61d8446788310fc6113c319826f128139b601b80390dea16a2716c37b1281379691f844e800f001c6f24e21800e4ac20b5c00702d5385e00394c89c2b001c9e54dbd800e36f2708c00724ed382e00396a69c0f001c94a4acf800e2b3a6e8c00730e535ee003972e9a8b001c94f46bd800e1af269ac007308d327600397768647001c1914c1f800e5b6a608c0072dbd2ff600391cc8553001c1544a6b800e55ba533c0072d7d298600391bc94ab001c9254a51800e5632526c00725a1292e003964a948b001cb224a41800e4aba51fc0072ccd288600395e6942f001cb194a13800e4792507c0072b11282600395869403001c7af49ff800e491a4fdc00729d127de003935093e7001c9c549eb800e4a424f1c00725bd230e00388c293b7001c95549d3800e46024e7c00724bd272e0039248938b001c92149bd800e45fa4dbc007240926be00391fc805f001c0174085800e02124d3cbcd071232724cfc6f5262d266626084bb08011dfe3bf8c16932b001c213929c8253051409443cd8de20f323cfc0490f3d00fe209803e8a270b1c2894991859e4d4a0d1c6e70345189e32c974c8867189c219498d8cb6553a44cc54711311ade04e86b69313010c6084985848a382a4bfc6f128a125ee3769576925f1bfc497492186d2248248dc55d123525de2028e6c8033107400c4973851a381a3e0c4bd0f8125be3378bfc92db03fca10496b81fe50524b3c0ff2ba10c5607f8314863703fc18d431781fe0c5a386c0ff0e19259637d98c692bf1becb4a495b8df656da4abc7132ab125468ea94dc929f03fc7f4494b8ea25d024a3c7532dcd24fe07f8e2c925f0b1ca4b492b8dfe5252492c6ef2851248637e95b492371514a0449098aa64f9a480c6532e4123e611292228f3f03a43cf48ef828203f4273800d2b7500fe2b7803e91cf239c88991e911d623bc0f290b703f6) (q (ReplayFast.packedGroup 6 0x63346124c75b19a1994ac086852f5a52a40b486b9074a48aa4e4c02b005a0b6246ac1b52ffe03423d2c08300fe14a200fc7a50c0e007c02047a58f4a2d4c178816913e21504ac08367319a23542ab80a9139231ec6e6953b02362034405880f106221243df924d141f22640d38d972f3236ca4e4c9f10aae1c04ac0871d265a1a0caa8921107460e943a498ed12052356b3c8d6c8f4b0bc45a9816913e21504ac08367319a25342ab87a518ea371ca9d811b1aca2034405880f015220c442487bf249a22640d38d932f3236ba3d2d8cd02d20bc45a987a5185921ee99988d510e520ce41985a121f120ce7f682e921f518ae35d86b50d0a62d200fc6650e020f6c8d689f10aae633400f81fb010601ec03f8335141e14a439093668b6f0f6c4f885570cca4bdc0b4872b2b0225342a08001319a1a5c35d86b50d0a16dc254807b00f2035c0788211024a17d41d193672c321d322fad0a520c2433c8658fc51ec2088c2d084110292010c2fa45b78102020c213812504221d341d190cd2196133c7e243db93e2155cc6686652b0216dc916977307b61d3421083a90d7516de2db83a925d21d34016967e8b6f1aec35a84210d0a0f4c254802d00f607ca14ac29508d6192a0b4c94d070e05a417883890b6e18ac2ed89f10a8256041b398cd0cca155c4198e1b16a22d2c53986870576608c3ed80cb169920ce2ed883323463092419c5db266621ec41983cf015247ac225927b175518ae3088607157e2f1c4e48687057637f22dbc9f10a8256041b398cd0cca4bdc5928bab058e1bfc08d8bbf23d62f1c0208e2d27350bc64f885412b020dfc1b398cd1692308c37f811b05e2323c8f58c9700824e6c0ed83c923b621243fb862a85e356041bf98cd18462d243038c9723d6323a0b4c387265a56041bf8ca1070e4cb44f885412b020d9cc6686650e022d7461a811b058e1bfc7368e6f19ce46b42db83c903b60bc43fc8169196539be8f58cb29cdb176c303898d19cd38b61e481db02d21fe41784e1b87122c926fed7c50b7e0eca504c4bb141214fa6dec68500b136b67828fd49aeb129425185bf0e9a1ac41d94a6583ae192a531c4bb2f4d297e12383890695297621d8dbc91931604464876294b30f241e785bd1b990a166e685db142a34a45c98245058e0da432d81e528ee0a144c64a578bba51da529c1f5065662b2527c1911dd10e061c88380949350942be4a438de24f8a377c6ef10ca21dc2d2873103b60c7c18a4a3d86ea28aa51dcba32c562dfa51bcfad032a3aea117c71f25e21fa4a3b9441146e08bc1188746946f07f41058889070e566a517c3cf26fe5232515c2431bb9285650a8a1d8722286eb588a60942b509c5644a119c3654c4a944a0d8aae3372505cf0d2cd6448a503c54331f5280e054811b0aa23b124fcc081284527d681384451d9927be7648445200127a611b823d063126be0ed8318932f194c2449884838f071cc7549918aba4614c744517858e4b220a3c31505a2082a094c1c3258a04a2095c1470a2e4b84095498f8abe4642249c0e90e661cbc43184929317151ca4f491d8b2e1c0c37447d7863e24723c7c701236902d61be8990801f00d40a480e70f1d002e1138dfc8013086400787a9016a002400587d693070574b0440bb88ba02ea4bec389293125e61d6897584660c524b8c71f0bf21c0c3a34969883611bcb234967857216fc1d7494dab0219944a644e98e3e1f542fe83dd0e8a1424274496386fe0e0c620494d8e3e17f498f83a926cd252633a8d74928b21143f986ff023624bcaa084d8927b045418f831692731a1433286b2926b03040dd492d8a225d22491c6810cca192a481c6650d711f9615289848f771284ad347b9885212c2018c65d06f61554018919685e702a441887e32906112a0d4cc69171a09141b48d590352203c3f287fb2a765bac4978387054660220d4cb8d0cce637c634870706d2150408d8d590152155c6d680210f7e20cc42681a70352629c0b1919d09661b7c26084d90b6a5c941e985090ae24f420b4c6610fc620c405491d880bf0a94b66405d815e02c4011947c807b0e4ca269566800300f43dd836712060df44ec80010cbe248a000c33b12e21be4001800100ba017c0198037006a4f3446688d10fee1efc17981a7064e1ffc3dc81689253226437f8962923f1944a5298ea92071eec1b38033006e247c50a892d13d2197c481491f806600dc01c891f125219747458763119e20c43f1844b1cfe113c23f863304de24f449a86070cc64992494c033006e00e401a8a3b13f225a44a6491f923e00cc01b8a3b13f229744a682450ca62524927826e923f00cc01b80390cba1d8c46788310fc6113c319826f127225244a24903848a23943b148178df2205a3ddc36707060dfc01b80390f7627a44ba89290dfe240c8ed47bb806e00e401a891f0dfe0b1c48182f10ff62134039882f0f7600cc01c8035035225e449c8967125925e601b803923b6269248fc033006e00e401a8979123e25f44b4d1db048a21248cb80730fca1efc41981a912cf15ec2254963896a5c524a4c03300723d0a4a0c0f5095524960488178921b62242c34903806e00d477e48e5ad0a09ba460c65d1cfe48fc3b0478b8cae3adc4cf439d873a21ba315d7a105e1169e37d9528820f22f4922924080c303cc161403d8f16) (ReplayFast.packedGroup 6 0x5a61ba90b0803f007c46c880902d254ec5a54169803e23740b482c51696323c97880010e020dfc9d4876b23d232b45df8637195208bc52b8caa82d32d2c0b482db03c632641bf88e707222b7a0f1c01f03c623749788a57191e0dfc8f48ca883c70004682837f03c61b843c78ae083c747a46b391850e020dd415941698002078c0b48cac83c71c7c38086670bf20b320b4c6550e3e007c46e82db0e0205a46818a1506fe19bc3b588e70c6e0e3c5f382a504861f3a0b4c71f003e23743f492f1230a0b6c38081e5056651dc1b385db0ed64d9c31b83350ba607ec0fe8889191e2efc1c790b6803f007c0b492d3196507460e885bc803f05a400f800103c60b1c1b4953b238e07dc6af865504fe496c6ae427f85b61c0438f868b232a09fc6ad42b38cb6465213fc71f04fd07dea9d91c700021c040fb92310d921c3c2a3894483ef54ec40587f710920da416387010a8e046c497870911320c7c0ed81e51aa6359c39086670565078e0b4801f05b600040f181f706fe239c1c88ab683ef3414c758cff24b6131464c41e39a020dfc5028c1102e62b720b4c70102d235040f198011a9e07dc680837f0ed618ec9308adc83ef05a46a0801f03c660046a787210ea600046af86710caa1c041638369048a54ec406880b238e22143fb91951ab6165ca8e93eb1aba24bc38b89492e260c7c22f888f26cd078e6b1871d30ea2b720b4cca3003e0b6c00084a702d2078c00081f71af21c74c3a8ae085671d242de8509079201ca0fbc1f7196509fe2fc98d483ef121433891ef177e1954a9d880d111a489a0b4c00102d207dc50a8d051a1612145658399227907de00081e38abe6444656416999fa0dfc473839115b1007e5ba800116f2007c5b8816916fe157cc8841698e3a61d453b401f803e4b4c5bf401fb1d6496c5b984c516ed0006000958106ce05a4178801f04fe6334612841116950006471827f003e05a4ac098cd129a1c0400081e307461d343a485db0e1e1c7439082b3185630bc61486750aba07dc3c041e3800209fc00f8169319a253499681e30e9a0acc61785db10f50acec668c3483c74cb40f18001003e1964471859105e205a4ac08367319a19944a683a9185e30ac15986b50d0a30d41228c2707b7157c21842b38bb64cb4000801f02d2633443d8c3483ef20cc46e41e38002633459a400184fe007c2c882f10eaa05a44f885412b020d9c3328701058e1bf420881e300020e8c3a687490bb61c3c9998daf10e611fc8e387a3106a22a425a8b2a8003007c1e78e372b020d9c0b482f104fe0b1c33280010d0a10dc3258241068e471c2fa4001803e0f3c0b4827f0b3e00043a695472271000600f83cf2b020d9c0b482f104fe1044471859f13e2150400085db2a8e07dc6d7907b226a15ec49d4001803e167cc66833503f656041d489f104fe05a4395894d0a82000434b85b707b6011c89b907b226a438c8598223082e0544ad641f7803e167cc66833503f656041d48337079e0d9c0b482f104fe1044395894d13e2150400086970bb6551c70a8daf0b8e41ec89a90e32166035c2098151043e0aca0f1c01f079e38dc4f8958106ce05a4178827f0822167c395894d0a82000433286970e021c84281951d0e8a1d248d281f70bb60e8c1d4880720f644d48598daf0b8e438c0a881e32b65201e40383a912c216fa2fac8730fe64ccc49785db10491046163899b2a76176c406880b0e9a4bc43fb831f1d1109fe2fa801f0bb605a4178841104fe3594122850913e21504ac0836712be383c498c80d2f2d09fe2fa85db0cca63344f8801f04fe1644178854116722cec32c933312ca21cc4ce8b2288231044406816905e2007c2fa85db13362d2c419d2f1266510462fa85db003e05a4178899b082209fc4f885412b020d9c33288a90aae20cc5938b290fb62cb2419c99b106a0e5423f8daf14ed171e4cd8049008e24dc4a189310cee171c4408875266510462fa87390c222534ac08665319a27c40b4801f082209fc38083b305760b0441996b12f164cac4ed4833ab02253433298cd13e205a400f841107665b3c99694a9106624ce8418feb031e3c5a419c5f50c2227c42ab88330fd614844ed483384fe1fc457a8b090ab62c0a3f8cf710abe157457445f58bea007c2cf98cd057e07ecac096cf074a05a4bb994a90fe242da315c583316917d64a695810cca63344f88169003e10449b387210d76160c8ea862a8823167cbb994a90e5615040008697066a537c1d183a903f64bdc35d942b2cd6160c31580d701e217d420887f190661fc484285a120f520ce7f685a11fc51fc63f885a1031e3c3a3f8c18f1e31104602390b520ba3ef485490b31eb61044113814904f21fc213fd8cd0cca5604342827f29be4ad213fc6652b021a14bd6801f0b3e5dccc6694a902d224cc35a82bf074a07ec63a8d9310663ef40c7827f1dd9364e836905d05d23eb263acd651266560434286650d6a0e94bd698cd2952007c0b4859f079e5dcc7878fe3031e41ea499c665100e142400f82f102d227c42a0958106ce176c309873918ea11fc25089330cb21bec99983cf1c1e21ccaa686d11b2536be37e82c70cb24ccc1e788732a9a364e8e38633068d24ce00f859105e21d540b489f10a8225343808d65058e266c37e893316ee02142908b73096a1c6c3d189449acb))) (q (ReplayFast.packedGroup 6 0xcec380876d0aae102c00a8001003e31341528baf071e239a220c33b0e021db42ab840b002a110400f88e707222a8a407c71f26cd110650a80750e021db43b5864d00021104054833b0a820f3c053880b8cde1224452844a888301d4380876d0aae102c00a876b0c7a18ec31b91e9000211044c08c6f079e02a4405882f10ca4ccc2d385db18da1c7c60891a526ce5a8478783a71ded202e05489810a8248ec2258c5508fe304423a80592d42106477b828f1e1d11060f2837501522224b508ef526d23baa03ac07523d20054205833b11ce0e4455f42a1871e0ec203ac40b002a47a400082a118ee34b403a8d67048a54ec406880b0fc61fdcb759433125d0a86380876d0aae102c00a91e90ed6203c337894d0542110400f48eb829e23e2220d1e9088223ac4a144418c9a47a41b4824529ae448c50584412ef64462150cc4b187e0a844a1494d8e021db42ab840b23d22534625848918d5253623f87010eda155c00a91e9003e12242418d231b160b1c3cb8abf2e3a302a407c7010eda155c205801523d230b400f8961101e12246e691ef1815203e380876d0aae102c00a876b0c7215048f48001003e25844a691ef1a6637341b4953b0152046c406880b101e20c442487bf2476283a4b0c0150e021db42ab801f08161dac31c91e9054a25844758d330152046c38e97252e05258600a87010eda155c00f82c70f2d25365ec8c1506d2046c38e92112e4a129c7ec49438152282a444d50f06c607e437082d7111252a4aa24937896a5c54aa548f387da6232471d725258e049438f990291130dd40f28fbb207205ec82d483383f6552419a874c8f73102c00a801f16711cee33986710cda2fd232cc19b032a3eda301c1af076117d624f8499010916de2db8edf20e6066c7d645b79b5a064451b44d7aa0245b222fcc0d09062fc2205c32f0e021dac31c91e90002099422f8317081651643a68913046e1864014930e88bf1b84168891326cd102e13295c9067f00a45294265865e54dc189843f289d0056380876b0c7216dc00a832f2a6e0c4c21f874882d32d5c67091eb195904867858fdf031e41da00ac7010eda155c00a407596a60dd463b4015800201d40b48b4102420dbc1c380151696099484c81951e5d09962448b50824320cc1c3812100ea05a400085b7002a47a44fc94ff084e108413290a3032a3ce2132c2a1067e09947918195211909962d0826485430dbc5a94265a17a40ec08e84cf1f8108be13285a116a505a609088330b6e0e1c00a800121623c348998037044605a4a7f84a71112109c20d84210806114c1399129223e4464024907901c2054420580650f5220a4a6c95df1ef60a348644169824244cc1c38701002a3c342db90b123d20004891822f22325dcc3a281690e3e522c66a85dd19a508be22285a1195105a6380876b09ae1db2090c075067620cc380876b0c6e0e1cb4591e9000208ec09094ff0c321c7cb9c8967075e53b42fa934f04fd04861c381210e760eba090c425085210ac2ed80750e021dac31c876d045e048437398e1067e16dc1c3801502d23b64825904f04ca1962090c5db085610a42128833070e08bc380876b0c720204090800110da107c30180750c6e18f431d86e90f726374012802903aa117c150422f80ea0cec41982a3070e00549a791231e1a4464222822e88bf1c043b5863710660a8c03a833b0c7600045a0853f02f206ac23a850127a210c41178cb708be120c8ae47b980de0cec16c8023022226f2178c1951db105a6858833f207501d641983870e021dac31e863b02d20bc403a959b06ba1b8437382d712ce238c20f8425078e1ee2471d59b0e8a4cdc3dcd443005d01d6419838702d20ae415a87010ed60bc42db80150c6e5a2c00088f3066e16fc471847f0f7226542108ca100ea42c4778819520bd01d68f480751e1a3c8c79c85a111d62d4a03ac7010e8a1c7c64c872123d2250c5b28b63126e157403a494384ca446489985a10152340a49bcb5316d217740ca913291c70e1c00a88e310660e1c0b482b90e021dac17888f30b7e18dc31d8001100e4a6449b493ba1463ce40be9058926f0004380876b0c6e0e1cb458833054623cc0b482b905e216fc49b85b7002a19348f4876d0e8a3284387871f193219d449d894307ba25342ee96b70b8525365b48c41206234124a1c7010ed618dc31d847492772d4c69188eb09ad24de380876b0c7618dc20f847491e70e1c1d7488f81fa58020b4c00123d20e1c00a85b7111e23cc0b4893719a633846548c2d091228f249bcbe7176e02a41ba8f0c91e700041c38015106622245a58b5116ae1224471cf2f2246065484c41698e021dac31e838706c216dc0b48173153d223e6118b49192e05a60f2816890db01f44364889ab2653fc436c083058520ce1c383b080eb1c043b6854123d216044368867111a46149458d391a1634cc03a8996904b58a429f48078f9e521c69247cf815634042428cfc8f1f29cc54f8abf23d62ada32dd03d209e1a6482c4659888a2d2a2fac36f0599171e06585ce8b6f0e1c8f485b703f60cd447945b7870e168e19783ae88bf335465b83e3198910c62b9857122d110462b9902685e318f431b85a2859b386c5ae42b3807200dc0198eee84ff337464a8389178908be8f48b4b189234044c28d5a83ef2ad40f1c3891591) (q (ReplayFast.packedGroup 6 0x30ac2448c290a1663ac2ae84ac90cf142cc75855d31f11feea5488e28ff351dc52b85db101e32623dcc5250f2f27cc02a46d387121e5a0b4c015070600040b48c3083f715447074169800205a437f81fb058e1d5403a81d119ea332c6708719096a4f244b88ce90aae164c66b8433939222521a3c11b0dfe0b1c3aa84b50e3221cc4a241698002167c0b441fb802a0dfc0008c9a80eb074400a838300020c7c0fd87b900ea332c618892f0ff6213444c855719ad01d63dc8755002a07ec1d1831f03a20d1c03a86ff058e10cc9518b4f16aa24bc25a972a88672d745a7892f0aae1fcc4c88b5080eb01d41a3c0150746517c3dc8245002a07ec3b385411cb20e8c18f81d107060d9c219892f058e1fe43f987fb0ffa20c48e3884d068e0d340b186d319a2226450646d3858e1d541c486d317862aecb528cb524763292369c11b0dfe12d438c8e310da510ce12285410e0230d46148557086630ac6128c2d31d6122417988dc88671bec25a85410aae30ac61298eb0a1602a451791850865202e6d991eb1ab1169e34985a68fbb16444f847b9802a39641d483a303a20e0c1bf80010f7247bcb4592a328561a3c6118c9b1926046c5de87dd054a2d223eecc991f923f0c13e8f3d192257341f18fca8f7300540fd854103a20e0c1bf800110161ee46228c3b18821f744338557187a1224285855d0af91ee600a837f0002258c3dc8c9a92c700541bf8ca08f73074400a837f1926046c40581fb002a396418f837f06ce266c4b180a90aae1ee44b049c9909a22624cdc719096a1d4c08d86ff12561fcc439ce310f451f768c298eb0aae30f2219c3cf10e61f744159333089610cc34c96a883f7005419a8383279207ec72c89c913362d2c6548c25133b046c0f28fbe933727249e4899b260a00541bf899d273a325a4cec9c927921c043b4899b260a00541d186372d1626749ce8ce6933b27244ce93c90e021da44cd9305002a0e8c72c83a907060e249ce8b53185a2f1c501949b0b9d27c63d191949393005472c93912d4206724cec0151cb20e8c78a96a127210a8601282a0859b0b345a4420f83aa083a4cdc701130b26143b44997ad4203e24c2c63b0a6d26061e289c907f910462089010907b06040bd90048f430b1c61a401f802a0e0c1bf801f186d19fe2c9867f048a1d54330842f303a1e84406883d2a764ddc6144967848612246ee49658e2e1c646644963858e2d224b0c2c7192925361c48cb29287164c67748f981de0212473cfb91f4a05f4764488ba09e22260bd9000881741c4882857b22050b8607783b285b3075c12b82a180460b620e8c40b002a0e0c612840b03a20a8439080150706000438082e1234a22241e7888b0152463cb508f2291170f3c2b384a722a2159c25383cf1c6e258c62c80a90eaa0914240825b1e3a222c33580af0ece5672444c40b002a0e0c616440b8e420b8445282a11112074400a83830e02046c20580a90912239c3a494a90ed5239e0548e590ed5229600a838303f6552419a936688171c0400a83830e420a8420582e128ce32a2444c00105c205a2405c01506fe323a3dcc4890ed73b24b35900083a31c8400a838306fe1c043b587b9187a0744a99476b8ed61ee628d876d8aae16223b5c01507061db4624855105421dac32a82450eaa1c841b380010e020b8463585910df60f3c71b951d058a1ee4262918f18da058cbf695288f73312462a97b10ce25dc23b6c0150eda18ec3b3921a8edb0a843b691eb194d1db600a838306fe334c25d87210e0216d403b891c8ed70a84390801507060dfc000870118de357c8f581d11b911bf6027823101091746804817b2141169e06593ac881752a472c8748854301d408d82e10e422d4c00a83830e0246945a583cf1c6e0a82170c721002a0e0c1bf870103a3165c33385b503a1097ea16870883a3547403bc9c92d560f4c0e84075802a0e0c59a401580ea102c59a825f23d201d45a986fd0e021db42ab87b9081600543b586390a8200041e7811b111217442d386d10d96136c425884525e24614a4682e100ee1c745ae923116ad1746380876d0aae01d43dc91e916a61d4c3aa8a151149169e444811b0e021db42ab80750f7247a45a983cf0dfa102c00a876b0c72150400088e710161644387871f126e2e145c385d10b4d239e444811b0e021db42ab80750f7247a45a983cf04be1bf42c8840b0ed618e42a08a15114a0dac03b870f0e3a24dc5c648a596c62dbc9ee871d24222d82444c11b0e021db42ab80750f7247a45a983cf08161dac31c872110174694150d7251fe9097e03a87010eda155c5a84077a34a5c947eb4075802a01d403b87010eda155c8f5801e80ef102c6128889054201d4380876d0aae102c3b591e9000202a412f807706de202c63981eb11cd202e380800123d2102c3b6855700ea0a8444480a90ed6097c03b836f11f101de6228c3d23de1c7424483cf175a469490882a5094e01da12fc0a90aae19342a088a5187a12241e7844b1416202c417825f10ca5232452c0a923d20dbc1e788a491f3122450548e79416122455348a59e1a5a84bde91189113102c0008c308543000415084418676029a150c7010eda155c22082a30542222403a840b054a22948f58bb4914b110415288890676102c00a848911ce0e3c1c880a914160dd454348898882) (ReplayFast.packedGroup 6 0x1ef661d8c6907122eca3dac1411cb62014192478d81522a023b5c595032a22ba369ccf1091212146a4467f830a06247594595a05e451a004c279001114ae23088ee89b7101c22c88ee826f118409b44d3a6f2117422c8f888893088411290aa87b3157c33d865d06e2091429587630d8e251c46743d18fda00ba1c6d09f03423ba21a3d09f030e3ee2179c7031a890b266ba84a3094a230c2df82bf07650a76329888d10621124c3c869a850b09141e841d181fe5e8a0b3c65f23d905960258e20826f036447740d3884253fa04ec097013a0a72055c0f70d6210a42554077821604da03acf450a3a284a00fc7512a450056378892c80031c04000801506ce0dfc1c181d100ea05948f7871d0e924d9c9de85092952007c0b38387073202ac2cb8667279225c42a08981254a484403b91d512a2034c37480b1096614cc9ff85bd03b60a1416482d91756309c59a8c25185619fc61742d9858e046cc0987088593134c47342858b820a1426a86ff184d0a1642587e315862d346518bc12e7a309a0d4c4b503f502ae380800103a2059438e80750e924d9c9de80aa831700a4011825682d30b643254167a8be059200fc01507060dfc611807502ca1c749b387010e924ef40e88001003e02ae952852927fa3d2a00fc01506fe01d44b881650e3a4d9c30783830e021d24a5493bd23de0744000816723aa0b0c1d98387003e61d408d80ab15a1059e9528164815747544a89875242202c405583ff1d823fdc05487b482cb00541bf83670e0205a443986ff023605940b3818b16de342c32a91eb0152154469986672792155c6948283091252720c5c165002a0dfc0c58551191d062e000801506fe0e0c03a816910e605940b384b5031606a44178c8f0236155c9e482a707b21c043b486390ff63fc4142923b079e280c68796a12e4506a638085570ed218e49e487fb02361bfc43288490352154414284d914061424b35858e83532d7c3fc8d02831705a443986ff0236059c4b18753096a059403a801506fe54cc4b88c9903162584b7d418b82ca00541bf807502d221cc37f811b02ce258ca9989711932164c33385971a0215445b287190ea60e0c3f0882f2e7a48ec5eb8d0d26b22584126893707925d420b3c01506fe05940e88b6310e6046c0b4800119fe47ac0548d1b0b2e199c9e481670482090c5ea8cff0aae4d6425380ab20020174797416782ca074400a837f1a4201d45b1887319fe47ac68d897119321c5c9e486670152154408d816907060d9c00087010aae346424482f282cb21cc08d816903a200541b382c70352195412281650a8215449e481671aa20794490870903163c820b3c16902ce06a438c84b50e0205942a087690c764f242a8865510e61bfc00a83670a6e1b7c3ee8ca882cb1c0400a838300ea21cc0b382c9068e1b7c1c68164868f1d24a54834685931c040e8816910e605940b381a9058e01d416491eb0da6136c3a493bd0aae4f2455f8a290f722ffa26dc6df071b1c042ab898485931c0400a81d110e605940d4811b070600042ab8769279218e431d87fb1aa224844ce81632cea22920d4c16510e6046c0e88015070600040d48b730aa20a163808557054e1da49e483d90c722d4c3fd927e835305940d4939916a506a60b3871910e60b1c3aa811b0dfe2d2c2c88551079e24da0b3c16510e60b1c3aa811b0dfe05a403a81d102ce2e345bf84b50ca615449cc8b530b220f3c49b84db0e1e212c9b392f12671059e0b2887302d201d400a838306ce00040b381a927320084380811b0ff635b42a88557200d06a625a82c702361bfc8f5898d11c6176c4078d7282cf21cc37f81d1002a0e0c0b3416590e61bfc0e8801507061dac0b28b8d02cf06a440541658ed621cc0b48075002a0d9c38087bd02ca0a146e9871b02cd0a1638f8971050a4d9a0b3c4b5058e1d5408d86ff0b26238c3d18dcd0fe6211433393c90e1215040ed8d6314b2136a0b2c7bd048a12d43b58873058e1d5408d86ff00ea074400a83670a8e142c141884b108a213c41891c710a21ff4a9d834d125e1c24164816302ce059401b81e1071a1e8cc5085930b2a1e343ff89910dbe1c7c8ce8d9b249a35ca4c8c7010e561d249de8529027e0c9a1c6c38700ea074400087010e561c3c3a493bd23aa14a403f813f064e0ecc3ff82c3102609cc1c647bd896a1dac43982c70eaa046c37f80751726151c2858283108a2d2c3de870f0e364d9c5ce85db12e207ec5a947bd8f4649a42c98b5312e22e723b5c87302361bfc0b4876b12c61ef45a849638a8e63aca3282828f7b05a43b586550e3212d443986ff00ea00541b387010f7a1c7c4b887dd19a51ef6380801506ce05a4439876b19aa1c6425a82c70eaa046c37f859311c61e8c3f98cd30e12199c9e481db0a8216f41e489368ed70744662899112c601d44b88873023605a40e8801507060d9c0008701048a4f242a0866712ca329424480a905e70bcc3b587bd11ba0494a5494a324fa27e4218499183a22d3a4b1c1d1169e21cc163811b02d201d40e8801506ce258c4c685db0bba4d9c38f8cc892c70744663494585460eca471c591058e1d5438d96d114ad1f7616387550fb921ce00a8383184a00541c18b350aa221cc00a83830152155c15393c907b2162c616966b2f5121ce0b480150706074461a8c250aa2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10ac30c85b107320ed4783992516d2263411f852b16f23d4484b908f1dc2422480781371f6108fe11f85c1090629e41b78acc8b8329dc1b78aca847f2ae4090845d08b23dca0f8c9e9066207c411f45659d9a063c7cc403da8be0e9401e42218442086c853403d86ce144c07f938d0c7e19049fe92d3166a517c8f7871d0ee61a5c000832f007a0e643a394310bb610ac4738e0f02265bcc0bc967f003638ec2b385250aca388c07c8085042a144ca1893fd25a62cd416d872b10e6251c4c28ab90b822a340e187c50f8e2004b0e8329116115962b38947130a1cec2c5853708fe1b9c18c81db1e66229c55c8e1b1682070c3e1885d1676159271dc5591abd38c63d291d50585388600083849c1f06bc9d3494790ca251a591d1d52a4d144e38e8d5f28be0e4c718869723de383c71098e516e20e9c4c293fd074a000414792d31c462cd41c385410a2626342ac85671646070c3e388411c762de40ca819109063d04af78ebe9c7726342958483156d2c8e79d8b230906046c5514e3188464ffcbb9967f0e06033a716c19503223b22710ce0f23de4b4ca2f8399274e357c2a0839300024ff459a83871c42144a711c583094d388600085590b062a346d68743070a0ed2546c4d31645229e5858e21151a0a9413488a70d3d2a3654d854f15193886541854f14ed2cee2738b3b1ff1386e84884611ea92a3e0a481431f31144e56c8a8f154a2b3457986530a25383e2ca800128be0e4c1c24e03a61252ba6ffc6410a7514ae88d852b080a44526fec2390cfd117e3e7824708bd377662a8bf51b93064c6354daf9e72428c0c7900a9b5b31bc0c78c6a9b27428c36990989aeb06647f0419f833e41e26b3c0db01c23aba6b2cf070765357e0ce97809abb063c77d4009a0d63d64808800920c5354e16a802e9aa359641d94d4597ea31bc0cb8c549a8702441aa817897cf2f9c83f4d1ba13231de797818f20010d1e63b8347200e06047d24d0583a6082a61bc17b03224112550ca7106e22a825f8c3a30b2922265fa865b111205ec61b486581ce21925b0c34717e22d8263bc34702f6064c82a4347868e40da473c8e7264a239c0bd818f1db131d60a1814f2035258e81690170d32409a452c963114931ce87690d32206409c7c58be581ba2f925b0d12d02fe41520c4cb61031241d2038c0f300e131be77d8f390d323cba297c06f00d614ba635cc6b1f9931b64fc852e98d7402c34c9000860703fc181874698ab45ac878869922f513468788fcd09a243a2626c4270961312e0008558989303bc0384c3f833a1daa61bcfcd0d32402a445c88b213130be616906a8ed71dac84f48898cb622245fa4c2d9f9a302e0bd903c97eb47ec8354bf1832606640c08f9c85f70bec9f440cd9196033431d802731ed2f9e789818f1fcd203e011880e97cb05140044b71835a5222407c80f03692d865b08b711e1205f48204b6182fe06645b0420fa3ea083c18c4bd994e60a945444bb78c8e393a295cf752242446c80e852b1fb12ed637693c6947b267451e848315d521ce02288729767108cb644b8581062e125d7c2d106312eb603e80790a592e4e215861d170b01fc29648b19f9e063c77f476b91623e840be8ec48cff057c19c45958ed6165433f8ecf1f352de60c881951d812dde1b58379193d2dd671d8e051c4637fc0bd8e0296e3065c0c08ed096d308ec47c4b61832a3b520c4cee5031240ca5a0cecb031e3e5a59dc18f03263c923afc14f0ebd177656085dd157d296603d939283432d0452c8b3b1d6606847da4b5f8de622ac73e4b41968206540c881991d892d067ee8193032e3ae259dc19f2dca3b9252ccedd2dca3eaa4c2c98514b12ce60ac9514966b10741ff4b2dabf606ea594c66f2ce52c9e0ac95fa9647425c7a88461211d2c2e328865530c12a1e3289575150d2b76c8296dd1bbd2a1e37c8c16932300d401c80331d79038e4c880e290e701244394a5993363e4c0a28fa8947b267456e499181ce2642071c99101d6038c7704a37806a00dc0198eb4873f11dc20e8a3685970b2c58685e116150b2e2f282ca819f166c989408f81da023c1cf80ce93e301144f84a378d1e11e423b843507f928160228a0492c7039c4b148a5914a258a507c0e901b63db24c2c1491309229607588a4941b07cc01681cd29cd28160248047202527c602380431e8d135e027822d010910c621884d6905f08a441749c981ca03a477448af915e27ca369c6970da625864b08cd89337052c0a48141201923e602588f89323264407080e91df1264676d80e520cd251e4a38f4f01b23b6a4c6c98d133626424cec489090a2b624cdc0e501be3a824c8cee101b23d424c6c0e101d2036c75441ed83da0c624c2c14f02863e524bcc04b01da02124b1d4c1297e3d9a4b0c5e12f951b4e36985e51a85254611982390631251e07080db1d4924de2bc90ec87af194437683d6925b25943c049218cde618c4b2923291df02f407c42d385a20b4c5258a67078d238e06180f8918705147cc48af8d1a5ce222fc6972b2e117c5f248a581ba3d42439c0431e91219606e80e31d410e7e1cf80d090a3055cafd482f882e5712407c1590271201638191ac8ff7056429747f9865625e2046c45b011a1eb44bb47f3835a512a17fc0ff05fe1ba23f6d0c5043243723f0c2292e9d1f76708842b27d9) (ReplayFast.packedGroup 6 0x21e043808f07aa0abc34b80011aba46843b38693086e0a2402c445f9cfa3f4a043c08f055e0e0ca548dab011e0e0ca5480010d2e0abc6ae83d50ece021c4b982892936117c5d997e92736364c68d8b17293d021e047838329520abc1ea96cf010e28f468d445f855e1a5c04780011aba0ad42159677019a59c40ac87271cdd021e25d82af07aa5b3c4c6808f0eca1a5c0008d5d056a0e0ca5495ed074a137c0dd92e302d65ac40ac86e9010a59dcbc3845f0fba0c4c68d86d3010d31260258c489b5736ac6af4e6d87e200ba2e9c5d31c1931de58b8c769b5759641a3408fa5f6023a6aec86d1e0e14c25a0c0ff0709023e15783a507525b3c04782e116824e549a5853b8ab214ea5a0ce3b02ba38aca7081b6811f0f545a085590af258e40474b41855e0e940dc96cf0ab22d0258bc5732012063c79b4579a8ea15ac84c856d22d915ae2b585792141019e390852100cd1c06328963f2619134e380853087ab1a5c157842729fd0c0e337866d162d0abe15786dd07aa3a1c21383030d2e4a04a0643038606570a1eac697055e0f5436b86390b32134c7a6842b2c824afc04286dd0dca00046ae95f513d20eac1c24d5d8d2e0abc1ea86d70c72166473684d298ab36ac13b827b1ec91eb620387ac85a70b4c95c42af855e31546ae842b0d2e59dcb82807f02b2187439385591cdf1f3c25d87650ece39bc2de4e89a31a463c21e80d08f93070c3e485629cff11b4532814c9cfb063c781408da11a023484a4e6faa3a07449f44e6d800260aa6aecc551aba109c34b95ed0961357662a95ed0a264d7c6ae41bda9364d7c0de451398de144cafa823e8f5b228c00687b2810f3ce48b2915b1f2225dc04387ad016d3776791818f1fe937267fe818f1e5135760568d45812a4632636cd5d1f99315662582ae86070c0ca5445138a262fd2080c1012b5d24669718476920b2464a47890496f32ae42af8ac8855f1a5c1578b791d0e5904943935f16810abe63682af18aa57b49af4c5598aa0abcb3b815d068d31b662a82af2cee05746af487f90fe0eca62acc6d1a8a0abc5fa8c551bba05746e44ddd97ea3154af6965b1b9135166a28c6d855e1a5c8d0952c855f2de439082af097610fc6ee873f068e31b46af4e4f8dda48da3bfc66f0efd261e2a889869af735ec8c748a7a856229a3d0c7a119411eee34287ba8177037c05d405f8caa017a70dc651310d2ede31f8bb69bb319946ec49238b32248a3e0c6df087d10d621a87c09c13194cc48478b899a61c2051c78b0145257e2a8895e80cf109c03343458df60d120e4c653039137fe0ae92089b5b1bc4704400b81d6002a39ac6f90e6935d633693d2993b1c9c64e432381fe0c8a6a1c353076504ee09d8c9898db1ba40898d429727021452589e8855f0abc5c995e302112e4e157815f172659dc29884271bb92e4e5bc82af0e8637725bcc6972342129a157c2af02112dc63b186f72fbd183e381860f0e8d25be11b81d88f9f4ffcb0585068b97108cb11445fa73648b4211943527d10abe15781af07650abec3b95f50d2e137c1b384bb2342486cbd582a70c7610b42538b4126be01f4af6872b0e42637c1d98387035a0e544c2850707f625c422f8c550b960aba22fd6ef12de39e434b84a71bba172c63987cf08be535a5a0d5f51abd0abe8839029055e435a59dc0f12a4d2ce623b93150c8a18fc23c4acd883a0fea0b5c4f7037503761aa816b0dd1000e00195ae801341ac7ac80dd001109e613c8ef2951b4d7c6af488fa0564024884888f22f929de2a9855115c917c620a85f09197269c67c48b1a3ba06da41ec59b0b32191431f98f6853318dc31e8298831b20f40c690350332414a0c6c17f031a427241ed077208606048954699a1be44bc34c9120830f22c441e9035030e3eda41ec83d03263e8a458d053200a05ec84e48a7a9ca084c168831490e759640d047a5aa3e1a8239dc64f0caa2d4a2d8c0f1277d06c6a68909f1e6a05f482a403d8d2e06c443981b1007a05742d88bad2cb516c60d8803d02ba59a434b93fd172631bc5fa95f50a2705f432d44d388560e7eacc861483634e3431f871d087e00f2048c32f0769023e51e916a807b4ff434b808f012200f496995f7286206c4289403d811e50c401e808f07324e0ca188b272fb902460478159073e59a4048839f811e517c9c68b711bfd0a7e3d282c2819b10ac96c408f807a5b3c04740918b16149a047c08f007a4ff434b8091019a526c28940cd811e00f40668bad26bd033604780910d2e388c9fe8b931111024601e808f019a4d7c1a3408fa5a600f438e808f27fa2cd414f86970122388c1898ab881234e34320803d28be0a7c1c9853b012258d40bc431389a64f0c9bc429f807a0e64a7c95f72b7e06ea0cfc19f1aea3ee20cfc193033d033614f80f50b1500f601e873b24221b7c34b80cd0626467a066d3fd007a16c49c2873b24221b74347839f175a033239dc03d0e761a5c439d385170a2eb4161473ba7fa00f434b8527175a2e4c39d8313047d1ceebc997550b1517063c387890dbe62e214ac295119504de09b87868b6300f4a7c8bad073257dcbc58159317914ae12c90788a270e7c189c4270b0631b211fcdad17e904de3c486e1290900f6289832f271a144c07f803d0e3a517c31f8b3925a64ff48f78b350d2e0c4c3a3896d046e)) (q (ReplayFast.packedGroup 6 0x2cfc5b081891c56555a5c1d723161106360c68a03866635747038b9114060b4461e8e2b167e5a8489591251e12407c2718b8298bf046c62f4d5d86662af2584c7f11611352e000949e97232e441bd837316c92e465c8836f1a4d31ee32b977898e3065c83c4c3da34e527a611c9612c712cfe2a985511ac10dde104967a86d32cfc1b4837725b92cfe6388c3d06e22cfa1b4cb9106d2349a60ac2c70c49304e0a781432031128624d84a123fd0d3e1c4834e871b0e340ca81991e6930360cf909f0322401a5fbc437094d2fbe5bb8c22811725943bc4089811602244494a118cda28425dbc50b1b8920be0a9882e971f14442858c0496ff21b4a7f41d7839e095c0eb831496731c4428894c6962f108420d83c695df197c6c94ad18d620ed2556c37b166d2a5e14d83a0916f22dc56a4a3d8e323312501d5b92d4206824b0c17313a5145e3aa85168f97150c288898e8aeb1f2c2be45698aea51aa199c56912610976199825c92bf38543a2494d8102624a498d09f22e215c48bc4577820a5fda2bad3f1213615d484c45698ad242842bb91748ad315a42b6909a83db0cac0f642d381fe12ec16949178c76190435c491596fe183c685490b9b9e603247fd49b015e59ac04a8478830f3ccc9af818691db402479b818f214107b616881ec91c3415c8bc8181214121ee43d8fb71dce060c81a427b9af212046d0427984f209dc13d8ea284f309e4753489797de2534685487b90f63e8c0be8ec690f7063c0bd8ed69007636c59c45f3855e17ca3edc63f0c72391c35946218d0e60922ebc65f0bad183e32f82c70baf091431243ab8d0a11f2157c42b084e1aea033c00100cd035e3228a012319019e03386e50dae035c39087eb075660aa12dc3a10765035e1c2832f00ce1b9436b8721305657d418c8e730e8d019e000806701ae148428f825b055e23fc4ed42af84b6019c0438b0484b7019c06b85210a3e021c12d8dd5055e34942a98dd50fd60e94a2f89f31bae30345c7982b0712058c44b44d1a5362382263c04b00a211da033c06701ae148428f87eb13b5019e033808708810af69368aac855f1564bd5406780ce035c1d2957a80cf000403380d70a42147c15782bd13b60aec4d1891511d2059c47642bd855e019c06b85210a3e0b0415f8916856f0adc15e8084855f019c06b85210a3e096e1d296b113b5019e00080d704b6148428f808700ce242c4f9406786ce021c06b825b074a1fac58d8cf5299e231c8c2806715a20e2454b40678a3e134492d8067148e502c674425b81ae1fac29087210a3e021c1b383a513e6131c52398c309ea0abc67a94cf118e461412d928b19d2175c47c81b90626058c68891b717ed13468a190870ae644f2157cdf9055e1342263c3a51682131a268cd9f0abe450a263d6b10a421c8428f8c4900ce246222bc54d28790f6e25d84c687ab115c35d43318cba4fba194c1bb06a606d212ec3310109096e67a8cd70407157c65e40d781ae00042ac97ba81af000451e85590406035c39f87430e4254741a883b284075fbc90d41fb8aa659f44cf8b5281af147c3908a3d1c420f54bb980ff065e1d1c2fe85db0002156412e808706ce07ec06b8553140646843a98ca70dee197472b876116a6362c6e388cf048a5daa06bc72101fe0cbc3a385db05b610fc290851f0e56137ca67854709a245548039107119e231c112814b065222148c287ff1006208c3e987ef04b6326490a82030562435c06b86fc84b74a2c450855f12ed07ee39080ff065e1d1c2ed80010a12096c6b08b911a4e372c122895f0c4224c40fd425b8e4203fc19787470bfa176c000855912c2096c31091a10e4203fc19787470bfa176c00083db0c1d188619792bc87b743443108b531b2a09141ed46218fb621ea307c6870e4203fc19787470bfa000430798cb15c9096e3a990810c422cc45f68c13048a096c8d08bfa8c43468412383890ea62bbc6b88d6b16fa352c38b855f12fa486c46e842d0c412bbe8688aef16a636541edc66107b52bbe3a9825b10f721ec6cc4a039a02395c69149619a1234c48d087db1a29254e8cc897c8c1f148473e425d8e4228f421f80010a3e0d9c2848e79162e0df4577855904ba1aec23f966b07aa5dcc3078b7f168e254c5a980a302c64122307c6f72cfa233c466883110921fdc3078c7b18a60f3c054844a8c1f280c5db8d6c87ab1c0c33183d52b8e183a12ec7430c0e176c60a8d5d04ba258260ac39107652ede08d81e509b21b443844aef9cf21c8421f8c8d29b62ea42ac8d7f15de280cb3598fe962f000473c8a3d162e38842ac872101fe0cbc3a386070bb60d9c5db8e8b1592181c2ed83b3070e0e5460a98291cdd3a2e6858e571a6539f63f58e149cdf1bdc06293711b27195c5a94d63804a60ca6aecc531cae31ea60acbef1cae30525dbcd631cae373258bc00119f52bbe6bf977324fe37aa51ec087088228f404383671c422bbc1978c9b19ae0ecc1c394cf118e461492d8ce912e22e542218ac3072a2f2a577c087000233ca51ec08719e925865bf8e5716a51b4e570848115dd0976573825d16210f56020870325ea0beca0042af9a6e0e2460e40c58a8a225a043c2af010e1a5c1d483a514d203142cb85990d2e3944c068e8d12c215cc74e40c58d2e29a421386dd0dc614c40ac8d5d018a2eda047c5652021) (q (ReplayFast.packedGroup 6 0xb1c28b87092d8a32e2003c00731ca527a4f6c17313d9067e1c4819e947b1b843a44a1b830611324f6c39106fe0d7c36d9282800f28740034891870e286a423d1292042138c89842e58ca60b92003cd4b000d126e2a991e28533164c104842f1121082615d8847117a07f42ed829925ed001e0038a3d1a5234644f68d27178a527c2a98b9128e2231c8c292411a1a032c21b98f32e3a126cc1a85590db21b9c36f84c11c0e2c1c1e2820929cd2f1651e8d291a321c646938bd70dee154c5c8875d118e461413f9790947b336c51e8cdc96cb1a1c15d95fc947b28f41ca8bc4947b001c5e28a3d293e0aec19783b2947b28f45b288cd2f9128f651e8007178a1a1ca4f92fd0e3e013c6628c2b2f9212d4466851705e6334a5e2d2151789001e0038cdc90a317841eb4007800e0e1c4288d251a32349c3378719245e2cfe46c87912a69214666d8373000e0e5442844e18ca21bb43378c172b06233c466888510ee1382450c389301e297a270c5e1114213843974007800e527a00fc6f9003d001e66e8cdb000e0cbc1b48851165a335c37b8b3e800f2e4466d800719b929863a886f7096a628a003ccd7000e176c42886f714c1001e00395250dee60d459f4b65998a30acbe98cd4967f19bc3288a3d1b16560a428c85119ad2cb60658dd296472ff48ce4a618cde28f43288c172b06362c467888d19061a6c151847f2fe1214613f855310a1293e1f98bfc94731c7c3819542940311449dc49938dda55f4a494007800e149a131c263264d260e0cd8a4e92a73f8483c817b208922a61c489531151258e99f906a926b0dcc98648e58286070a407cf0d18e244b21a7c97d23320d3a39dc73d0765001ec7280068cb33934717818f1c2517468498ffb031e3c9a19fc5d120ad0a3637186dd140106767968fff031e425a090c19d0241067ebc8919914bd061e2ac8a8c821b067c606912c800f04340c3828d074e0e9416092ed0cb21cec2ca898302ba52a408f800725ea0cfc132473ba936203c9b04659800257d4160935f074a1cea146c187055e1964294815902ba2394000828c91cb526c0da4659830e0abc97691d50b7e0ed41b3810d07220e541c3800111ca1564afa92ed02c605c41538e0714960c640ed81ef19b62cfc63d865891cb04340c382af25da47542df83b50722388232cc8e5126a1962472cd2317ae2d94680899f048602a44724935978a091c9b88a5f0dea20346ad94a716a519666c98c0e830f04341ca8e31030d067632c8ee703223b1a0c3c10d07220e541c3818708561d0c1da91d50a5205640ae819d036a526c4734851a61a231c8c2893519b906761b3800102c6335c9af8cdb033a214249aca3d2461214632886990ec61b1436588c7230a48c460793711a51061e4288187126a0244a5449358002223e2ac8b60830f21440c3810d0746353a428d5f523aa335c9af8c4d047d1a663b188c7238e0d2464a418780022c8c0c3815902ba1a64aab828c8d332c8c0c3815d00f24d7c11f8cd6830f04340c3873d0e820e8c1978699295216544449557147235e234cc10d0722061c1d18001065e0da419a8851035e48048ea8e110d32359c4b18c6b187a317a0c3c187111e555c66b865b8cb62fd40be8c6e911f04341c88001035e0ed41c280ff0e8e1c7c59a8313196d061e08692192b46222466b410d821a1d0c000818702b205740db8d511c75061e0868dd708561ce439f8c49021f2cb40dc410d9bae5ac4000810f021a061c0af8d6130690a7e12982d503b106f61c285b6821b5ac4530810f1bae04340ac97e51e0d04360878dd72d6200040de81b7037204e4ad180ef0196031c086886d010a02b44a883850b2906f60878dd7164e5f9449a829e830f0afc4ca8dc6821f061c0af873d0e82043c6eb8187065e374c96380ef0752000442881bd0e7715640d041878002061c0db81b92b46526c146c559187d061e1d783671ac2375c59381bb01de630c14682b50576264c23282a32d620004530816d070a03fc3a386e10e3e223c47c815d06321564154818703de350439d488f80020e1407f87470e3e2cd437083671ac22c9c395842307a257d40ec81ef167e223c39dccd71b221cec594930d119e223434e8d8b1ab9375e1d9832f076200046ead6b114c20e126e9c1b910a206ea087c1b70272043c0868d8e9b9b2c9cbc54a018dca28046c74c3d89ce447a34cd1210d32447461e8f769b9718fc6e1847c84a3484c1284dc78d0a131c6d492990d7936a631d86410d65364eb598dcc9a9f35848ce4d419b22376c2aa8d4f0ac235026c6c0ff062e1b843a34d8b996e15846624d79aa2a04e42ce8645004626f26b3cdd71b5215846c645398ab214e26b0c6d90dbe1d1a6aece3f1ba530f622d8d8c984714446c24961a13625848284b838436089486140d99ace03647ac49d38a16274a584c08100f212ba4e9c5111aa92676288850b18c91b4e4ce86d288632c2421889d2961310c484d460b8c1618240424b07875617f41e24aa7a06e15c482b4a0388ea599423b428783a60a1c12b49d3a14215bc84c496182fa3cc20c6c68505760b049df805883130ccc6a58333031206344e98a0312c205dc0ba82a7161200bc21b82d50a6e527c36f8aa7289e56e2553d1a7160e5b5c5534a0383120ccc611418da2f20ccc59f41898666280c0c68b832e46) (ReplayFast.packedGroup 6 0x82467c897f19de0f3ca1c8ce6890f11541b9968330820e5418f97f90a82121c32e86cf0ac21b1437b8761119e1f8c4428209070a2d6467580ff048a0d148d48ce28d9f1bdc3b09769197d121e1b984870ac232bc362d2b30d234894a4944879a921c14b604455ad066104228c32f07090f8638897908307060c5e1818319a20dcc1c48cb5194a19742aa842f07ae1144c2c8e7a8307060c1f08bd108aa19ec2b08373177e1974b168bcc88ab0dcc5fc8be10aa612d4286865d2f923c7c5b888cd17e6046c42488770cc60b745d843e183062f045e883730ea22efc32e8555085e0f8437b87611792233c46688c72e265d748c2834330010f86340871f2e720bcc5928bc7078709141a2418387c2115490a8487078632cc1b9865d0aaa10bc37b84b527721d842c986cf119e23344638df3106221248e3850d23a65f340c1973b089a391422c8e4a89370b1c4a2448786e632cc32e8555085e1bdc1eb93b90ec2232c2c886cf119e23344638ce7106221248e3955523a65f3423f8a1a88ab48546614401810a276c2ff43e187c2100422a86f71966250c9dc445586e61c641c48561300222a446c880930da5d6c36886c5277232ac61283e3065e4e22200ccc306e619f41c486f70aa6126c2288ca3058e1974613937124a20cbc0b1842d0a7e35842ed86071cae32e21f0c2470d021c7cb9c82f307c210045ae8ce7068a32ca200c3730712600446c879103f50f861238ca319720d145a643d786e615545004107800e041cc729189073261d41eb86410d221b7c5d68dcd0a7d0f5e8c4839930ea163432086910dbe099e29f81712ca206ecc4495fa820f041c1338cd08493164c3a886510dda17843898c1707ae233c4668885111a21dcb9b85c30d365cb4397821907c2121c22a81530f36224c3ec8247049207fa172d81d1719099e0838ccf020e099c6498cc9196a19d42c997c9119e3294c0e8b4e820f041c67d8267020e33d420086510aa61bdc3ac88cf1062345c1728d0a8803330c677859316525f244678cb3303a2d72083c00704ce041c20044e1858e2d7a233c3c3212605fc0ca8191209a3c9c7fd816d2c3657242c64401998215844708cec820f100413384e1014e326464881070bc2119a270ca0d06e61c64594865109c215844d844e186e61c6465d84e1197d1006003826708023264648856111c30f8c1e191628803099c20080068c630ad415c89e3289e0e12200c631197a158433d837307861bdc2a98ce90b260f8c656865d27721d845e588cf119a0e544a5975d068644ea1e1cb3508020f0c1ff8999162e1632318cb2906e618c42b09241214223643c8930d0a82064c2c488e12bea4022318c65106e61c6431883952d6232ec2c98553096a007c613832f07660a8c15a82b90e02278cc37463186e619442218bc084cf099c31849bb8aa648ec5c646318c62333a4a7c6051ac118c66658c930aa624d44678cb5106232942a9923b169d099e133800685cb154c4dd42678c6233ec3188ca10c620b941ca838717a233d44ec8c350ca20e545e88247070e099c07f83730b321c7c197945912e21d1c21f8ce70bb61bdc2a9894f058a51824eccb1319e918c61728395070e18c46798c9f19822f3c4e082471962194cbcd46318c622e7c4ec89dd86f62d224eccc9b0e32194437b93ee8c631c64318870ba42a2f2a318cb3f246117e691d8ba688cf33c45308d1287bf1bdcc8e42e585ca17e43188cfb05b633dc660867b0ac2490446e88db1076215443b8cf313ba2764a29870b2d82472c093814507be17bc0dd95d30166121c658842f08cd18c62fc8cfb0bf218c464f49ad86d622a2318c7190ea617e41728cf7198230cc96586f10ac249041b584b50a1a236c46c88ad109220243188e4b2e760d322fcc2e50bf226b46508cf504cf19441b980ff05b633e44f289e10e2a154c25a89350a1a233c4668b710fc6212443b811912fe5b04ab691cb0792339c2ed85ef0bda16ecae9826716b926b64d68c9b1922298659f9240935b26b4506cb91197926b61b987190ca219bc4d88561135926c637b9582935b19441b980ff05b626c44d68cbf0aa612d449a850d119e23345b887e3109221dc08c897f2d82472cab683c90bb617bc2f68cb90b76574c5a6826783b6099a2fcc2e50bf228346228d391a7a0de45304a0d85ca17e45068c8719e2154cbe48b07a7ca474a506c3730ca233e45068c348bf31bdc5838bc5285e17e432892410aa6504a5e2c6f7178a490446c87910aa61d725e2cc391a2229846894b0786e62c1c5c8d91924812c1e65e8c27197e29863288a0d8aa612d408d850d16e1251608d97fa921312d428b48af9282357a172c4b505c91a361bd837906e62cda2fcc37906e630e2172c71f160e17e467d8cf3193e1584920914311ba0e245e7868d05ca32c22fcc71f0bf203fc2d1832f28b24f5c3a3836712e20ecc2928b95115e176c15189092e5233d464d84431795242644e889b0f224614998924119cd17e62fc892b121233d464d8c3119c21c64163859114c124ae1b98bee8bf31c7c38193f50bf25b0c4b893d7046a2832484c6710ca21bdc60b88cd118e1fdc8c292410f4230d46738553121224ac38485a1063e251491b4b079982330c6488cbd13661c641b992150aa624d45e088cd160e309c07f832f28b24f5c3dc4b078fee)))) (q (q (ReplayFast.packedGroup 6 0x1641ee866b08ce4b347bf8df483e301ec08383351f5e03ac6b0919d29c24d7c1e180ff03da36343a3821306ce1b844a8831903e208fc0ed8d771bc61e4c5d043c3a9c20e141e142fb800e002c2c68523107a10dc263801301d6278c06096990f765074b1298f5004e00ac26095c907aa0f2c39c873f0c3252d44c0950305f602bc22a4467869220343f188850b8637b460c8d712e4e2e6a22ac9c10a550f56197873d0e8226021e5c0070016004c2c684c713c60304075969931ea00acae480271f5e043c1ea87470dc211548d383ca88ab0e94057986a87ab001c005801301d6163426389e32d3263d401595c901fe2d041e5c3b52d9e0f0e295820786d60dbc5a2413597fa26f2075c68b0e3e5ce4075849f093216fc10394590e9a58f4302919d010a56e40b081ad070a04d2103c68b0e3e5ce42c18a21129e467a075c4370d161c7cb9c84790b1a11d406089e30a460fcc2df86051ac257941038b228027002cc7880070016004c07583c31a4212d42a986f70d0a12742c68b6f0a12172c24b865f2cfa342c46788cd01525c743f1884917be136426a824302360f3c1378c45079634ca1e1c0eb0016001c0098685093a1634c2485410b962c641cd971d01821074083852d1966057c32e837319f21bb43b088cf0fc60f0c1c382cd23160eca1e1c3730cba1d8446787e316ba091417683c3232e1e841e5c6632db103ae0058007002603ac342849d0b1a23fc58c839b01821074083852d02be0574b8e80c1020e0f5424e858d3092150428488e7035e48ac1d789a706ce524c4668877034e176c2398c93191e3c7c64b41a78dda1cba075c00b0026001c24e98490b1a1504284971d0d0a1a5c0754107893a16342638faf1c2a371a075d215178648541b9845311fe2efc92b88cf119a1f8c424895d12b22c9425a8107282e0914054803102320f2cb758f2f01d6087c97540138026069c67a42ad9b3a4e1c72b42ab84ba1d220d3c013001632840d3839521165f94afd815706e632cc5ae8553126a015412280a9119e0a8c3f196a8834f2f4465983730aa624d446787e32e4e2d72009c00b0026326c665870b21160e5406581bb024e058cc79971d07ba11fc37b94490e320dcc3ad8cad16ae233c46688d10aa612d4054883110aa1efc27681a7099e112a00fc3891795004e00580130016324c38c82ab0dee007c1bd991f119a0ab442a839531e65f945b583dd024e12d428684ec855b0dec38c88c7230a0b34918401f8dee007a155c6f70e32007c1b3991f118e461491883870b462fba09ac68b0e3e5ce41d783b100b60cdc3a08dd30a46312200fc7190cde194460b955d119e0e1c3f1888d08ce2ef464797271691004e32883730886001c3378453003e004cbe488cf178626d44dc8ca5199a1f8c446839521165c74bf2962d169e11fcafd8563048a5bac15682ab30c604fc42e985c802719441b984432f92233c5e1888d01960e54c79971d2fca374c23f8013026a1d3200fc3730cde194438c801f0dee557460b8455090e0e1c467908b2e3a5f94446847f2bf61a8403f82a30b4d121e2cc871906e619bc328955d182e0e1c46796b1111a115484598f32e3a05b40b883f308fe00bc35097bf0546171a22ac373182e233443b8849119e1f8c38c955d0ca2110c465895d12b2154c8e996c12396046408d82290bda574c5df8b25048a0ab4b75401f8dee115438c83730cde1944aae8c17070e233c46687e3111a007c233d71d165a11fc28283b2803f0e1c38c837308862f245df85932eba12d400f834317560cbc1d982a32dd62c9222ac6f70d161c7cb9c87190ca20dcc221866f2aba305c1c388cf119a223422a908b31e65d4c527445590921a2c38f97390e322efc25a84550a12516402d8bab1472145c5e34455896a154c26c8d9d02362f1c5d5832f12e10f5638887191a3d0a66389866d0bc25cdc2e181fd07ba39aa0c1c8c7238e5f32083c65d0aaa2dc2005c1073176041c003800b03060a644fe9683057661041c2832d06562934bda4299801633ec0058ccf0016060c22a8cc10cf632c43aa968330820e54bfc96b10a8233dc5ad8385048a1984195832d07aa0a645268ce52aaa33b21eac3cf16ce21344bf42dd8eaa0b1c37f91de8307002c67d800b193e5bfc6608cb1199e2f3c4e085610e3225f446c880911ba0e24bad981d16b5002e16e800b2d0661041ca845506ce5fe42a08ca119260aec233865d0306158436286f707aa1d8469788cf287222141048c9888cf341c67e85610d890b760058ca119260b74647865d0aaa324437b89dd0ac21b143b088cb3202231a16ecc8f05ba324a1eac6f70cba1d8472b88cf0bb620c41ea42dd85ba0e1c2aa865d0e3232442b086f7096a600446d88d910aa1e442f4967d0ec2121c64c83e308cd121e27480ff166d0b76b5882c90b1a3ebc29189db0d7a58341d941838aaa1974689850d1e3e12d4c678b711a1e233408d8663109221dc16e8c388017060c2438cd10d0e09cc22a8ca52d060aecc2083952d620c7c72c8cb50016198ca1c92f72f8a6324305400b8dee0dcc2a988c1085e19743b088cd10ee233c41886cf0e221cc439989b9198e14543c5862700163f32367cdb1130e2e221e1cb5d0786339a243c18306e60aecc20839508aa121cbfc8541198632cc32e86f70ec2233c46688851092) (q (ReplayFast.packedGroup 6 0x2f8c5c780a923d62ffc2cb845487831e644b38cfe869733c468f8d550caa1bfc08d82c7048a02a42448a2b23d63cac6028db103b663cc33387072c1616f217dcb8d00420f542b385270b920f046ac424b8e221bb412541c78b960a741ea81c718522d3c50e83850696159cc348163199a1bcc17d80a91aae183c67f42fb8a0a3c320e3c5cb038e0f542b38a1d0b920bea14ec5cb07aa189414e46298cca143cc1688350bb611fc5248a1e8c4b159c293855d0a1645d214ec5cb05390bee2b3852706ee0e14894429d80420f542b382fb0a4e142c14e8b4718a60f060548454853b151c2858a1d07820a742828e971d263cc431480a90c4918a624d8b6e8c4b1a7c685429d8782151c285802108aa0a746858e930d3d0a76054829c88ab1154b508f3088ab10dc29f86d90dbe5c94828900302f6426a14ec5470ace2e8c51d8b6f11324aec3aa849b10962d4c317862905390f06a5c8d7d1a7a2e9ca8c80a931820914163889923d6198479588451bd2076c8e386670e0e48b42de834d0782615217dca1d07aa159c1bb986902c60bec6228c8d19162d1c122865f0dda1e8431242fb87aa0ddc50e838508aa159cc3496a102c60bec3798f0d0e6224546bf473181521a1450e843700422ea45b7865d058e18949ef8241048e0e1c3258b330576171a17dcd3d174e091417d4455943a0f542b3862308a90bee6be8dfb05f634f432e8c148e1734743cc8c028e0b63ac367c8db1092226234fc755093635f2233ce93093511561ea856730d2058c0b78cfb186a1534a1e88c7238e328416397cd17a10d3e9f288988697119c1a5420796ee081c62142e3a1e643648848f8f17ca40aa0e3c3d50ace61a40b181732d42188c0e3834f0cde2c2c1718b3d18ce30ec3de8284869f2e1c6018dbf02ce3472171cb0b05c62e2c1a58d5712ce301a171c54d06f21be422a88cf0fc60b8c16384430c4a091459542e396c633fcb938bd4838f071c171942f190a153434f42e3961663ac46e87e305c62d146288bbb18860dbcb9342e3b1d623643c8854d123e54ac55641c78aba1c640e3834f31d65e7c1c286cf040e0b8c7858b3101522fb2367cd0916da5cf45ee469f8e32247c620819f17710d3e69b8c1d058e0d3a0e3c55d0e3215341bc86f9287a071c4639185238e1de4316867d283e2f6a1bbc37706f60de45a3463193b60eb2311c0cb072a1814b8e45cb87aa159c00085cb30d118164fc810e8b970f542b385470ab256e449891d5151910ce6fa84b50e3634fc6468755058e1bfc21945c3826a1de22dbc80b18d1169e05780b12cd65b3cbd68027004a01f403d86bb0d025aac30d455180fa02b228bd35f2c362eb42c6401991fe1a2ca4d966b2d4200642c645058d0a23fa274c71b19dd04d638c8134898719c42f0973e892f198c35c44878dda449a233c37906f62cf222ac5e9288e2dca1f9c8d10df24f34311889482af1bfc1ba815687ab287400543cb82e627fc5284377991a0dd45d4434b98ce0dd45c542fb99161be46fd40e581ca5b1a13bd5b926be0aaa12fcd5f2b2a06c2126c655054a090c13641a181d6001a0abc59103ca097a005c00701d6002a09ac711199903ae2ab98ab00274e44adc96a11abd002e009800b193d015613b97908017002cc788054818f41e4786817d20890156009800b000e031c0758cfb2e3a127424c849f08fe1a4c065843731e6372c1ee960b049a1ca446298e3015a13047bf8cb101960e54bf2810f1c56055c03f8055075e1874151838503a203fc2dd8ce503420f3c98c813522ad0936c7983f300a20e548458bfd049a0dda155d7fd130614aa0f8c0ff0555041e71588e681d763cc02883dd2e3a126424e847f01960e540758dd300aa1ee41d7874d054618c42ed870f19f633b433a8106826b1ddc6768107ad7207c2063c0070016004c08380c7093a33cc67d8cb10ca62f3c33e92c308fe04d47bf8921245e237444686a1054a2e6c2f08ba4826b11fc67d849d19e632c409a849f0b3202c417d919d11ce1b7c2618e91023e3c1c1da42fb82c60d2a09acbcf06ce28ac5ad40c7820e001c005801319f62f3c9618437098e04d439482fb16320e6c063949b0b1a20f421f98f5062200b40af83d513790bee6798cfb026a3dfc5e792c30f3230cc07f8f7f246223743f4867d05f602cca5782a516b50bee7bf923111b621dca0e84772d5e0f7456e82fa826b33ec5e792c3086e131c345805908ea031c1f98135005232c4a4d83cb0b1a555428483112b92057c67286fb0aa201641ea919d0b2a12cc3738385135e28ba1eac0b30cfa058c0d785b707660d9c1518e0314bd0f2e3458059098e10dc23a80c129360fcc0638135005216345c283112b92057cc2781af11cd0d2e5e78cf719e6270445042fba96636e48e58df083432b746fb41078026001c0058107258612740d082fb0e9a58f48ce834b0787593c1da434b979e0d9c0b18247069620343f18cb119e65c9c5ad42fb93be016a0f8ccb119e6194c34f41a18b061494b91919f29c2586c0d081f11ac20cd41d181651ba507c62c197230a4a5384b0d81a102e20a9c24c849f13be2e4c1c2401988ee00640da4107801610dc00384c7002603ac7d7858d107a0bec03d8335020e07c42ed873913f608ec21f83b3076a0e1c1b3838503da27a416286e714aa2c8c0b181af078e) (ReplayFast.packedGroup 6 0xec2a38001011631a44ce898f188d022e01d81c702ae0104045855f1a422e343aa8d59085e159c2db8661249a0914172882b2e2236ea045c1570076010400086650a8e05bcad088dd11be20c43ca808b08fe15f44e9924d29ed022e41a81a1011612041b58cfe82df151c2b38d590b9205bc5c6408b8cf606842408cff17c60b1c04541a18ace149c2889168808301040d081e582ae00ec0008ccc83431cac2b38527038e07920abc03b04f608ac0ab80410342071c0008567189e4f7463c82e518fe185c5a1427b83420104115803b000233c4242855b0ace071c293827a85b309143aa971082af00ec02081a1038e055c11598bb0002156c6788485007a09ee2b384a70a16459a115c03b0082068428780010ab6159cc774157807600040208157034209ec1158cf084f700ec00080410ace149c0ab81a1038e0b642878567094e45a4242827a85b301040d086cf2b41055e01d89ed0076000402081a10ace071c16c854705ca226425a884b108a20c48c282fb05e61d4c38c95a11ad22dec68382c702ad0bee9ee924d16a50bce6b68d0b0b221a7a172c6810cca17dcaaa87070ede10848d642d98076000402081a105b22264425883105ca35bc9268b9885cb22644229185109620ec41895a10c1e35ca16cc0410342156c16c42618ab61214c2141a18076068400080410ace071c29398bb03cb159c2538430834306840e38c27038e010401d80010a16159c29381e51a9a352467e87530a8e119a0f2c1c700760104000850b0ace149c2a581e50dfe2264422884f230a1ff4130871505ca1d4c2ae86291d261de424d8b9e85cb1c5425a8d170eaa0b1c1b5849b12b61c242c98d9703b637646cd42619132213c3fe8845230a369468987190aba25f44978bf9063e61020f2c54b0ace149c25381e51b42142c6788d110ea6119a0f2c5670a4e1224285916883430e4401d837f14fa470491e4041834200ee1ea803b00820794633854d04c10a762f09127246a386a130d87f18c20e642b398bb28be318c6d68c6483cb010401d81c707aa0794c3f8c5d19020f8c2ad83993176517c6428c89007a143c2f0915f29f645ca0f2c04100760f540f2987f31ca2c7c2ad854d05ce62eca178cf118fa524c38a850f07c6233442a921c83cb071c1ea854d008200ecc3f8c57073262eca2f8c59053a316a020c041199e00ec0e3804103ca0f54130839905ca62ec66542e586f219c42428a87254633242f08ccc84c3639401d41e587aa361c2a698e51b0a0e64c5d92a31b06360461193c0808300ec0f2804130fe09841ea855b317637b416cc71b05c909861ea822b8ab612142a3850b08a9079601d81c700820f541cc82e72546517c68a8d991b461d5416385930e2624a201dc03b185200ec0f28c32841306fcae941e5838e00ec1ea8c270412490446e88d911be20c43c88795184a153432e81e48413314c61383d50a9a2d1c1bb85cb273d07968e29257032a46e201dc209199e071c01d820904c20f5422b88c7230a32d42af822a80630794018426187aa115c6c488cf106216f2115c67b0b8508260e383d50412010466086cf248108260208cfa82df1204c4d924c808301041ea403b82de00ec667408b87121344c36403b82de00ec50e81c707aa0de422b88c7230a32d42af867b0ef21c3c104808b25fa17f43ea8681009e4f8417983850456446485891330b42331a104c1c707aa00ec50e816f192632d43958ccb08ae23343fb88170cf6157c4688795119e22341bc854d0ca2121470d983111921c0420b81c1044e26e48fb892e82df0f5450e803b0082157438c816f05f6098416c83d50aba1c644d6836b058e010418e8d7117da08241ca82bb0d0e2204afe838516fa1fd46b587d707590c7633d842f063a0aec34395fd0c4a188c5cd8be91bbd0c762ae8c1926ee20ec46e92c312910b6616c83d484c3098467942fb87aa157438c82611a6e0b6464c82e587c60bea16cc7d507ba0bea130c70507a905be0e383d5143a00ec020855d0e321d4c68a82c7135a2fec3828d9f05761a1cafe8d950b2224a2020c34f08ad00ee0e383d5008237146c48a1d1a4205bc01d8dbb0b2619dc6ac85e905ca233a01dc54d14661c7c01d8dc10d020bcc6d98261171900ee0e38d890076233c41889bb1ab108261ca8208808328740b783d500820b6418e8df50b2610ca18eca6d0e3e1a0497e82f3063a37ac1c2932317510b660e380411b4e0f546fc84850ab615d2020ca1d02de0f5432a86f30e160b1c37c854d0ea2142c25a889905b2212442681db119a0fcc020899f0e363782385c71f0d025ce4179834f03f51bce2a6889910922334a238b6e8cab19541ea86f90a9a2c7c44c8ba310922334a2e4655943a071c68b82c70ea205bc1ea86551b421bcc6cd85930e3624a2379ca230a9a1c7c34082f31b2e2e04130c261133d195650e81c71a2e0f541a7962e8c5f0a943804625a6ee20e4416924d16b5188e5cd924d1ae1183e9bb924d1739172e4678831249916f6c528d588aeb159c73c8bb708ab15d444c43c18a9a1b1217dc89910a647420e3d8f1038d0a7628793c0838f172c14e81c705f60f542b385050a4e2d3c1e085111e6202a465243c18ace149c6aa80a906973cdc79885711dd10bee61482fb07aa2d3c1ba8a1d0ace188c5a7834b0e22159c293870b0782))) (q (ReplayFast.packedGroup 6 0x56e4b2c85571abd079601d81e5042f5b3c4734185986e061481b41e5a3ba46c404c416f803205bcadc81d5074a37520ead659030f0a2c295416f803205bc1d288b103a905be045803b075e0e441ca8099040e254a04cd1dd024a119ca5481572aa605bc27f408b8032026401d9877042e07940458131035a06ac1d78d5111da05cc1c28001293e0a4c97180870a62109c23b8186852700ecc3b80190132085c0f2808b035a0ebc6a88d5f02e60134098922b070a0004a4f876711da10c4509822b274a232c2d084a6845715c40e9408b803200ec04c821704560a2c29583a5037603bc17188ed03ca61dca4f808b010e50dc16197e5030d022e0458430851738b4774819b1f7108ae01d80990032085cb2c81e591ce0d1c625949b2cd6527c0f2809a842f477409295b923623c1a101c41b086107564738e5f0371074e79881c7831e400a0d0c17f1f49061e1018cf481bb0bcc771409bacd610c200cc1c70c2e00646af855701ba185c1da81c70032357c3b387650766239c0d781ad00020e5404c803b010e335c04d95ed1899026e4c2881f10ca357c47384df18ee026c7288187034207541a740dd8c2e1db41d981c70032239c0d6803b09fe185c1da8d5f0ece06bc47680010132074cad5821701ba527a10bc2930a6a0fcc25340dd930a037440f41d38c4a185a00cc1c7076a185c00083b30722026401d81d3042e59aca4d858b0eca02c4b5080af003201ec0da802500460a8427885b32cde07cc37483132cc6309a10bd49b010e335c367966b03cb137c0da833f111604cc09885b30ae65e1c04641d383a659ac2c641d3800259ac31141c78c2e0ecc00083952b72477401d81b502ae52a439384ff1c02163431141b3899612aa0c9cfcd20d6064c8784187a1323ee484a8f5920220c4c3d6408da06e02347ac416f8e4e380206ec0090ae205bc2b240d7838e30c204cc1d3013203741d7803b30ee35441d982bf0576013409889db02d2061c1bf800107de06ac8ee817101ae527c0d989952cee108c48c939b26d223b463b8fb920be41c4174849a8367169c21885350d621084ac8939b039e07920c3c173070905a615f81b281bb085c15d82bf01ba074c04c803b075e06ecb58846531860dfcadc818702d208ac24e8c1e82d31a14000866509e613bc20e820d08e20fdc3ed893902d2186c38386e884570374000803b30ee026410b81d30576630c1d7837f2b72527c34284652d62596433285e70ed214d406b84c508ea192c35881cf245a079691582cd0caa232c0f28bc728ce2eaa0f2c3891932325c8f08c8e830f13fc0b082e481bb074c04c803b03ca061c02884f309de107410b82bf05760b044ed822b06420ebc0dd868508de11c41c287db2efe0374331870c830f074c10b82bb0582061c1cd978a830f085c04c82c103ca56540c3421783a60eca108cc5521ca430c13e8f6a83cb074c04c803b09fe56e40b0805107660aecc6183ed13b5074e30781d303ca0e9493a41e583a6183c04c81ad0076199499085570eda5e942c59273055e14742f393c5094a10048e441d3807602640d6860f2b720e540f281d3074a21cc14589a10a6a248a0e9c2170cca0ed426385cb03a6075410897a524e646842f395d72fdd084633287650a6a4ae432582110d0a020c254c07b0951079604c95b903ca0b041d296590555079601d8099035a183cadc80010cca06bc1da949f0cee0144367816d02e2035cb05898511da00246af881f0aca026c2b887650a6a05bcaf6834f1cfe18aa0b7d0d503ca2f940b746cfa6be586c34fd5ed086119de01d860f0002527c04c81ad2b72261433281af09fe179c15785310ed214d41d5894d0135183e1c8860f040e0264b2c83a50cee14aa34cc7eb045519deadc809885c7019c96a409b80120b8c2b98c72813300ec04c82bb05823a2404d417d82fa4e920d9c04d1a6a307a04dc0992d9e19dc1d2809b036519de2ca91dd036919565ae8c3528ce339a2e5c5cb041518a631e930a8b9b1a14a0e86b88b4f1624199949e813300ec04c8108898f1ae435d86813031026604c94a90076131c2e6409987660e541da803b0c2e199400087650c5260ec2c685a7094a026404dd1dd11cd02660da84ff11aa380404d80988c53185c01d862923ba623c4734629836a13fc4b486248133026449146258002188e218949e8c2f0ecc307c3b507220e122e6c9172319172e2ff8212898f131c47345c98812103c8a545c3824a048c03c95b08b7b03d4b6a45b78e42055a2d0c0d72f7e35ea2bac4bb09fe140439388ba89a31c4c67744c79a8a585a257d1dd0b29126e613855f1869120666d8b950d31119e8ee95b903691156280970f09fd10ce2638e6d08ed0fce236864a875b1b5436c850086ef1c4438b8cea811703c40d5808a869f13cc98a4003808a1f0c3e287af00061e72045c08b09fd0c76078808a85f750dc33f42f385e63b0c0be8f9e85e7063c0bd8ed2803f326c00f8cf485cb0fb447c42079256081a0d0c2130e4e17340d0408b88de022a13dc0d104ae0a420f2ceab03ca3d4a115c5210a3e02120f2c18f1e7d071e5e58cf3287a231c8e397cf193506862cc809f0226638464e853514c905be8378fd1031e3c020abc125024652a4097408b883612ba020c71b1c7100ee1ea80413176079401d804113da055c0e38cb502ae) (q (ReplayFast.packedGroup 6 0x28406c415b8102056a1ecc71109a10c1e38c84e8851b0544609428584e6382205cc0430171028e2aa80a283f3294c0fc422f90e62d820adc0830fb904762a483d880db197c142406388fe1042027c6fb145d008632286e30a6e0084031815b00da0144027804d0dba1b8c2cb8599097214bc71a8a31144a28a451685df1cca37ba031c15b004201b4028804f009a1b7437185990972018c2c18e351ced018e01086e30dba12e4035806f02b614b42c64021823a0084146848100c6056c1f4966b045e0c1a1f4c63f0c7212ba08ec11d07520084146806302b60c1ead485b719b10086146811d00c6056c31f864526ca2e5c20f847529c61b7437184fd0c7e1e0c01080070b390a36240806302b61b7437185272b8610747158506823b0474240806302b618fc31c86b507d239449838e9d1d3e3a542b88dce823b165c08e815b060d04760ad85990b2e185436b8497023a0df4146815b0c7e16642cb86150c721ae471386dd0f06191c24086450dc614fc4aa8a96823b056c2cc85970c2a120431f86dd0c721ae4a8d807f0dc61b9436b811d1b1d16e61b980a689031204a0645b79d3a39442b88e94895f1acc1f4448189021b7437186e50dae59646c7448180c61204b35940c890318fc31c86b907d3056c4858e9d1d1a15cc72843078b32185424083b480c7159c2db85830c064d9407b83e90b72128c7ed89db298612bcad4815500c508be183822e8b7316dc2e783e880c74d940ad8e370072166403195ab1b86296c2dc8e351ca636dcba38e628c07056c2db83e90b9e18e431f86b50946351c03f86450dc6538429f45cf8b0618fc32286e31c5656ac29f8dc312aa538423e988887d316dc2c183e88b6f16342e785b72819173eafa8e8485db0dc4176422f9c6e165c7408e9f1c3208bc72e45cb884e160ca7f40678a36019a2dcc5b91d0639821b4c32f06d112be2578e711c9116e602480431c3916763f88e9c8b3703d474785b882b71914371815b0a6d066e2ae855f1431056e62586dd0dc61b9436b819b0b9616340cd86dd0b2e166436b87450e923e1c11e815b2762126c52644af82a60544720419b8c8a1b8c29b80010b6e0fa432c86dd0c7e1e0c010851b0b0620f431c8b750336159c1ea81c50b36167435981df095e3a1a2cec5230a4a1d0c2ce89db14d1167631f86e50b2e18e42cc95050c3227a41c2459b8c8a16742cd81771489172eafa8d8e8b6f5a8474245b380de01a425845778216249224dc01d093513be539836f06f62b52263c15b065639d2240c63f0c72120435a406d80de01b46a344af9ca238cc0bd818f1c7a596470c449b80d6047a24bc63f0c721ad41d98481ae321ae2105d4e5175e082a238c5cf0c41119ea2588e6853b1bb414e44658d4e5f5222fc683092d108616086430c7a276c30586b308425f821fbc6430c7a15da0e7c1cf175e095a1f9cb830fd90ce61ba8ab08643198cb5142fb958a1c44564419bab7a3814721819b1c490bce1bc837b14e1097e1c6880e845720fc24a41a1859624ea0c2c953030a06847dc41f78102020c19c41e5a10e3fbc0bd9046821b1aeca8386b881af0de455040cf8a4e0622063c1e5018d02663c68ae280e307dc544405b810e2b0a01dce110a01006600c805b07ee097a00cc03b0aae00ec02d801900020bea01dc03b013216dc02d851b00ce043404c8019007616dc02d851b00ce147c3a0872102be1fac0678071030d033e02d80990076146c2db8067030e00ec02d80990a36019c1d8838700321d0428f874309761c8450e80cf0b6e223c0b681710fd62714a8e95f107a616ec16285bf0a82058c07a86bb040e41e489184810ae644c204cc05b0132035c12f415793ea228c4f7409981ae016c01d80191bfa02642c18541258e61dc284831f29be1aec11f815707620d9c11540d7a936035a115ccf119ea33cc38886f7296d035e02d822b04be08ac23381630032016c0af803b1bfa026428c97d9136e537c96385410b061aec11f815707620a5c1b38a1d01ad08ae00c8099258e08ac2c5961b07e508ae02d80190132160c11597d926bd08ae00c805b1bfa4b1c0dc94df07220e8c35d8889285e254a04cc01905f6016e00c803b045616341798721066a5d640268d3500b60264c92841b2ae5026604c803b04560bcc00084652eb10bce00c809924020fdc190822b0eda0bcc04c849b0c050bce115876d08bd08ae04c803b045606acbab803b013208ac0d584ff12d2188a115c09902e608ac710809900320fdc179422b80320fdc01d98770132480423881ad02620ce411c950d052e0ec411a845f06fe527c476922b045652ac166445f803200ec2388131067202640d6823908bd126e50e838488e3006404c920107ee06ec0abc3a3030d026601d83f702ae239c8ee97ff0131055e1fb803b08e21c840ab447187ee239c1fb8467007600648ee93ab02b606dc27f802306720e9c1ca823d041a196c35d843119ad119e00c81b9036a0e8c2574465835a117e50e838507610fdec47803a87e706e41d18b6086430ea40c342f3a402061a178c687056e5412174c0f123750b964cd88c285c71054206915a8543377484641578076055c4734293a3ba56e4a548125010215d20f2c1e52e2e40da0f2c17f05e105be0b7965908be41c20b7d33b20e1022eb0d818680330064045816f03ca) (ReplayFast.packedGroup 6 0x92414980f52c360064c4493570c160f0c27f83ad0a0236bc20d872709560fec165807b005a07cc9884249b1121504083961b29c20a2ca3888c709765124177832304920b64053424986ee061ca24837d051651c44639185119a21dc467883102c6137c23f866f0e0216642748387063e0c0451b82e90356219414b86ed0e66145412442e989fe0ba40dd42efb1120bbc561410781fe12ec52a853f257218ec32084690b7a041c27f42efa6ae13fc28083dd0e4e0bba056c1df0156025425d858d0a82127c8ce961b015a09dc149828b00322b0c25d957106ee51c446786f708fe19bc380955d05460e1c1c283b3003212ec8ce957102ea4ed427f83dd08de11b4914852e815b12ec8ce957108fe02b43b684e9158618fc09f8bca89d319443379517119e231c44691850d421b742cc44cf857a061a085c10b26ae4ed499a42bd8e4203fc3a482f50f79077e67a80950b1a11fc2a080ab0dee449c4678831057a2b2400c83231966077c2a440f591ce14fc07a8270857b150405580950976163423f9571196633e40efcd7519dd02ae04a858d0b525d64a2b841b1c560064055988912824d5c47340ab8b1a02ac04a413f872a12643b697e502621e5a056c76d0e1650fc3f88f0729c102aea2b80190b52106cbac84bb093e55c48ce85bf266a4d5a04ac7f50ace0f542c6847f0a8204fc04a80ab15fa33c40ef9374815713a456285f50c2e1bb418f875b119e23344638831109221dc8c28753099e1cca04ac58d311202ac092809503be0af204ad889024a15041e1860f11ce03d405680951049183eb0d8a6f11d90f0e328847f0bb610a4c318941113a0a2c3fb40ab88fe0cbca2c874d0bb602ac1d98ac328920e1c490413f8a8216342b383d50fea0f0c09f919d0db21b7c30787ad0ffb59ac473460f89d211fc3b68ac30beb19443378ac50dda1d6c46788c7111a461435086dd246104fe274858d08fe1504b0d813d027e1bdcadc860b2a2e23b4145808f0cde2334aae870110ee0e1c15183b3063e2b1439981d389c62aea09fc13d093e11fc2b3876d027e23b40478abb09c6074c84d413f822a53840828ac3027e1884328866f158a014c376875b119e2334418888d1092618c350860f0bb6089c2f6973324464e921e1c58d093e12643fa85410b7e58f421b919d0932127c2df874d0bb6159c1ea847f027a2b0c2fa83c30ca2618c06b889d0fef1e44a3847f58ace0f5456445f58932127c2df83c32de61d34263944f2bd6127c3fa816113d217d23fad4e1020a18848e783a11ac90f0e3a683c32b72058450987f19a860ed2010c0212a15119601084648b7b00842de43f780420fda3f6c0212efd0d3e010834e84f7008413d42ff80420bfa3f3c0212f7d1f7601097f68fb70084a34429580420a520e8c02103a11f660108a6284cb008413247d7804237fa3e4c02128351f0601087c08d470084351443f804210fa3dec0212a391eee01098e08f730084c3e47ad80425c9204fc021013d1e8601093588f3700849aa479980423a423c9c02112d50a26010828882270084089430980420c22148c02105210bde01082f685f3008417c478d8042564202bc02100ad1e2e01095128f070084a5a464b8042192a374c0210dd11dde39081f087871d341be943f07851dbe195832d14991db6195832d0be9130e38984c28ed3063c788428181fe07bca65420184020a023b3c6510cde49f446e88d9111a1e4434e87e726191ace31e86430d651d96265823e8ea71d4c959924103be240456d475ba24e5f04570475392fe2ba221dc37306f62daa19cc43b06722a0a21dc01905e5009e013802d087626f2040c123024a00ac040473d90821252398c4372e11020604083d28e170df44b646f386f61bca384c37d0b451c16a07925681bb14348e9811501b91bce1b98a74868b1b94b1686c50c5a29e456c834515d91b965718e5716191b8e57a8b2115ce2b5c54e83d78dee0f5a36ec2a325791b5e1bd88428d9f24b44a4867d152919de24b837b150919665768a7923d62a9232ac65d150a2c4457a81fb01520f3c2178de483f300841be82652a1e07e2323c7130c7118d655a8635151119162b383d48c7f485464d46398cda605a312d18d231e15d421e807d11a90bbe56286ed224e233c44282ef1581188604b95108c2f2b143769127160e2aea307cae323a62b6a270c5930bc2138216cccbd195a33a45ab842f05b1182e00c8ac2827704ec60d4249a61a23443df88c7230a233c418866f06ee1de414b82490c1602a491d87c90349182e44688851946130c655424996922d34493824916a90a5e5ac8297195d094605896cf00f60942297c7e3110a14bc1778aab14fe2b7cb9e8a948c07233442488cf106214442db8af1154a111c57445f98dee449c463918509d248c2051ca9f156e23d40518abe8b3b19bc2ce922e842f085c44445cf80fe53822dbc56124762b6a2cec7191575166651a925b19d5165e03882fb246115266be85f91b490a5e91d8cbe84a3526c05780b1052e0094128452f95c62abc54c973d1501144653d856114f113a6388871915fd053621b91bf05aa0532268c0210a6651a2263c6db1479125e24b8ae689730084bb144af92ca48ba24bcb111cae2c82240c4c7258d10462ae936c87d314445034129828604a2172c31f05c903662a989348143))))) (q (q (q (ReplayFast.packedGroup 6 0x1f8c45696eb049a0d0c54541f18ca218d20dec757017a00842c1851b024a149429189f315860e84b67809531ea07c4a5481bc83e30e842d1832f06ce07c423b8b692cae353a0f8c7570dc61bdc0f841258042146c322812483e32594aae4125817a008428d813f0eae00840d981690a360254c7a858307421cc409241b3876211441d9416986ce024434641258742049438180bd00421d5c04a967f0b0605a41c283b50e8620142dd86370c7a47d414d949b036505a609280bd00420254b3f8583065e05a44028d610c7614fcb5081b38a262b0a0b4c0bd0042146c2ed8169065e15040d986bf15861d9c56441b3870e2b0c3bf8ac882d351242a087630a82233c4188ac315722b242db8510824b02f401085230a36160c092813f807a2b0a092c7570a8204fc1c283b5076216fc1c383a10d1a049434988ff11c504962a08125060e2594581413f812a63d4048832f06ce0ecc1c383a10e6203fc09f87470e1e049637b8ac32aba049209fd4490bb6186439c8237087e0c641628a5502c61bdc3b088c7238e0d2464c80a70fa23a2a05ec0bd0bfa00842c185230a4a1af2092c65515cd02f601096790a4a148c28d85830a1215044ed86bd122e63fc2ed873f0e861ce41d983b5070e0d9c05e8391071e0df41a88783078a12cc19e8aef0dee1d844639185119a212446792f10eae136426a84970d9e144408383cf28ee2a8a083c11b155102f601085250a46276c2c186bd0e860ed439c87d70c26146cb3c98ff0bb60ecc083820f06ce385432286290a820e8404a8687053602f4525831903b62bbc37b8761119e4bc42d28abe820f1d5c1c240f5939e2f4c01740dd8cc611cc2fb93210c1228fa06cc4bf083658ec9b19784815b176c576985f0595028e339862e8117633400c40218aae008201cc08b03090086010803931761634010803929f20e64c3a9877231257dc36f864104cd00e601c858d004215049c280a3015a5b2c06b80d9094a21bc058838715122aec56380f50a1a258206ccac3158e59ac55d8ab501b2233442480dd1589035e1c98136815b163401080a300724e142a08535015a035c341886f158e2a241c38d6302c603d4083864b013e095a083c6ed0c9a4dc455a40f595e22b4c1eb8ae281af02b49fe988926ae39545618ac715762ae455a80d9119e2214562983d158102b69c2945b2b1602b425599252fb21fc2056c86d03ee1fc2051c58d007200849c293fd2cf21c749c6945528be62243208125070e0e4c04a80ad0a664d5c05192ad15362b5458a8b011562164c38d84b506d60b72056c53f0db258f405687448147517c1c9938d0c6e59e4a2a871d02c6358c06b80f5095616d405140f581ae058c03e83d31022028a056c59b17e100e62c680210932127c016d47b2bee4dbc9fe93850726577404a83fd21fd00862c680ad0ace0f5409f8019064607c407f803908fe150443c8cb1198210bc08384a509461dbc0b498410a6a05c407a802d04ae00843c683b3035a13fcb0597e119ee1bc46768ce5079e177c734410787aa00641919889020e586ca708cf319ee33b42f08daf085206ca0f8c01901fe1c8497c874f06121d242cd84ce827f02b400c856707aa00e42c6847f0932127424f877709760c8cab18cb1027e33ec67b8cf319da194c2f08c9f30c64b0cbc6889a815b00e45634095ade6009a01cc58d012a1294251849d015a00e434b847f0ace150400c876f06166104b3581f1064605a429a817101ea07ccb28802d0dda084c12b878d00420ecc1da894707e64e9487a8387035a0d9c14681c30eba1f1c46387ef230a0f8415841698c4a009c8c68e2b02d204c421e8b932fdd07ce2a0849d0032518c3b7830b197e610407f847f0a6a05c407a802d04ae1e3401083b3035a13fcb0597e10dee32bc21d865d0ec2233c41892390c4e2d4a0f8c5411966330c32e86d724ae233c418923916b903d6191849d09462ff41fd84ff1c5607b469a40ad8072163404a84a3097602b42c68095007207cc24e854101ea07c455b86ed08fe19749bd88cf10622ae491c8a7283e332bc24e847f197e1bdc32e843b0ec2233c4189239150103d62c6849d0a6a586c0b184bb0946129407a81f109024edc27f83ad0a02582c39383fb005a0c8414580a2815b02b42ba41f18ede07c20f9c49d094612942df9637141216a43a683fb0d6202ae3f896f280731914564858d012a127425184a50072120430787fc80732b24055858d012a1274251856714de00e207ac5350fe207c435486af01e900e60f9802707f20f4c56293a122ea4424850916322b217243588049007223ac87941f3ac362b149d088ed0d621aac35281050fe21f720f8c7f106fa1aa435789eb075d077e1be8c1081eb14d43f68276815b38ac07a40ab8ace0f5405580950b1a127425184a50b7e0b243a685db0c0e2b441b380ad070e077c0fd88c7230a600457c8e5715b5077e32c8ca2815b1d342ed84968157163404a84a5094609743a68e150d4a181c355979501fe0d9424e83ff03e21c3c36f856707aa02b4324853508d602ac2b383d50c0e1a9435885db094a128c12e849d05922b440fc838706ce0e8414d81fd157219ec0fd88cf118e22148c285c530022bea056c53f00420f1c09e86b707ee0582055c56707aa181c2ed8676812b02542c685670a82077c25d80ab015a) (ReplayFast.packedGroup 6 0x57ec81e4267824e405c02685090041049e2b3812720d6065c13390ed0b0643cc87784e30042012c00d81f32c2e23f477d800b032a0ca4870426784ee099c0cb849b004109de13b8f6b04ce41acafa815d21e640f422e8e2909be139c87595c9087e1074188802b2bd509dea4d82768527384487542778096099c0cb827712c50a36afa903c84ef57d40104267a0d631b47e6906b02f65a8481e424989b609220ccd0eb2c1643a20cbd06b032743c40c981990302065c870903d1df6578c082887f032643c40c0903d03324384af190dd00320c3422482db032e3beca4d8f6b01b643740a7832510021f14b0d89370385098ea25825da93631b212bc1430292405ca258fcc8493526c7b5421d8436087488542378d16496432592551a0908be358858e845b146c11680210a361622116c51b0a05083e38e802d26050496513925281b31a3c366919e819b1e2c96b402d846e08b40fc83a7074a0e641cb8387005a1c74b3c92d31586083c124803d0a3e5b2c5238163019a1b4c5398371224503365a88821194d00b69fe823703f20e9c1d283990726033401680d90e4a5b2c55e84bb03fa146490c80951c19036655e81fd009e00f42c58ac30946276c0ae822e819b07e41d383a507320334016c68f28f610dc092847908fa03dc20d802c819b159c9fe8399019a10c412b87252aa22c2406c42578ace10c47a283a7158a4e8455d855b1571033612b80ff0ace149c1cc93fd046e0a8caa897bb24e212ec3dc8ac3019a150431b866b241a46b456285dd1c9d095e1cc93fd046e08b41d383a5070e095c12e95512f762b0c2a08ac515720a74560425d8ace149a12bc567066610c42a08f45153e0b1c37c836d05da5ee45ac4249854651543a4874d0dd6176c7a28abd0ad24d3c2a0836d246e19cc5d54237874a0e6411b8ac704271a0c1094237873208dc0008ac6846f0e6411b92a5158d08dea4f839915860e5c1d2822d046e193c1248399158d08de11b8ac7049347a455f4237958a2b0c54485e50b221d5415182470ce61a7444f889b10ee0bac55d936f15725f9c55b422d87320e4c55a4213b15e4a0a107c1fd0a3600f20fec0210b11041e116810683f30e6447b41f78e421e6496a41f3809a4d0a0f8c03d28a9079607f87d883bf1c843de41bda3d22d4a0d9c66d10a1069e25d8a5d2319051e0108586827f52b49a6413b949a276c35c41358e26138208bc51f00ce14843184107a9ca051a06fc0ff0e420cbca2787470a423852006c0df08b6003206bc5190a3a276a06ac6ed2afd03260108583009e147428c89db122e1af405e8541097614fcafa80c9022e1fc4a6f823d06fa0b3c042984501aa265a064c51d0a32276c48b84bb0a7e4d5c35e85db0c521d5c3438835020e5a84326866314e62b2404a8d6301921c341bd80d712262ae41a284f32956346c22c8dc8822f0e8404a83b3076259fca6f830105ea03fc95c950881af141c08983fb2c26299c04b829a8193276cc228b1911c60e140648b92811f18a414d40599b5214fa027c541017a00840278059175a2e1406b8ac90676160ca1881352bea145c29a828b011e0aac476947106fa029c301867f0bf2280c3f889852c160b0c150827309ba2adc54f811713dd04d617d8e0b03be0e1c37b82f32aba182a06bc0d728b64e1433f82c30fe104961d7828f0769016602780210b061424a1880bd0ace150404a967f024a1dcc09a8abb1586545c46688c710ee4614920859715721a4c562873100b203243768ab70622526c399815d11ce098c0478d1b05420a2c0bc89c90e0a03ec0944125827e2b22083d43f071e537c1d9404f824a562c0838ae7020e0084092958b0a1202f42a08b03096a06f407f837d03be24fcafa81db0e16013c0af960d16225a04bf04107817a0084092813b156e1bb409a85090a824dec4668877034e1ccc2ed831f15761bb49bd88c7230a23344248d9d2482474c08a870b020e11cc55c413b817a2b12092c6970042160ca1880bd0ace150404a967f02761dcc09a812500e20e848119143210e44f489c814301d210340e18abb0f8e158439e41258a120aec41a81250d76193437685db2afd04ee55b85410b061bcc55d865d0dee1d844668849119e2214b3f8509096a505c26c83cf022a2b24341927927fa1e2436a86e10e1e63d41cd813b1932325c33191ad0bb622f455c413b870e12d437b88d7058e2afc22f83a5074e0c5c54f4125857620d435d86630bb658341da83670dc902f60928879004204940f285230a4a04ec05e851b007a06cc0f88d59181231a42f488cf0fc65cf45c641f1807a12d40f285090a8206f657381bd1565079619781df2bea1c2a0dec6f72fc617a20d9c6f70a3614242a0866f224e23344638849230a2aec25a871909b248bc1c3870902362a7a05ec0bd024a21e45614169822a1c2a09dc38f13e6382c1d8873b07661d0426841258042146c3228021024a4ff43ab813b02d20e1c0d981f117a2078c56b41b38a4a148c4f981b282d304ec010812527fa1504564871f02d210fc0f2922b1aa224943a0811282d3146c9fe85250a460e844f9859d11b21e440b4930c827702f456141258042146c32280bd0042146c09f80bd00421494291812513e6146c1518541158606f40f8813b1606164c1838897059a0dec3a880a90dee495c25a88cf119a)) (q (ReplayFast.packedGroup 6 0x40600d810083fb006c0fe40b5803602d20a3c01b028d069e00d81a68193006c06441178036045a06fc01b01bd037600d80dc85e3006c17840d78036035a04ac01b012904ee00d813a809f006c02740218036008205ec01b0179009e00d8026860f006c21040cf8036033a180c01b0b410bce00d83ca85df006c20042ed80361282169c01b05a50bae00d895e8313006c0c442b780360ada174c01b17250b7600d83d080eb006c03a42d980361ada166c01b13290b2e00d84388593006c70b42bd80363852158c01b14b9081600d82048557006c70542a980362b3a14dc01b1ba10a5e00d8d7a8527006c35e428d80360c8a13bc01b183d09d600d96b484bb006c608420b80360aa20ffc01b14d507e600d8a5483e7006c52641cb803629120e2c01b1481067600d8a128337006c4fb4153803627ca09ec01b13c504d600d89da81b3006c4e740cd8036272a042c01b23fd00be00d802e80df006c042406b803616fa034c04d158e00040268ac726de2aec01e9427156a2b1425a850d31622b1456085e10eaa1a5c09a9177153e620c30a40518dda19443ac88cd10ee233c44688850b2619b42f0897b27821c4cb70972d00a2033434d8153085a59b444987d304ea072c0ff40518cda178431c95790d350136328936f25a651ec06c93fd157604f4562854115821bb49e0875909ca233c442864680971bbc44f401b8036012c0288477062626ca00dc8f7003601a4026958e8037006c2d94069803601ac2d9404d8ace006c034806f02e60132035c567003601a403788f70722013600581f30976160c8cf84aa8037082c026855300350136028804b003b1a1421b847c803701a4028804b009a3a3c00d801d09fe126c79989b30c563d043e6819d031e3c9c22d8eac803b006c03585671d1e07e410583d511f623f413b80510faa241c1f1849b0ba1006e035856703f2006c1ea81c4803701ac02885a913ae07e412e80510976013428389b30cf61c3c105801b02e623da00dc6ed003a006c0bc89a32d620dcc1c38331135501ae74781f9093601ac476819b04ad09de48786c506f623a2131c7290f2507e60fc89e684bb23dc025804d036907e60fc886e84af001c55e406b80d60144026806f0fd614c427f42498a6a1e32105c9df319a006447b41f78cde1e920e6c6f70a8a2ce20ccc4ad0ef1023e343808e827f6054388813e832f19c4c3340f5a31e05dc0ba84370d0a198c32587c90d6e094c1f880f50b620eaa0c9c4bb0e4224720b2c1111aa605e2094c7112aca28d2080c0ff14961ba2051c37b014503b600c8aae81cb111407240cd844a08a434e40bb858a077a059c067057901fe3f687dc80ef033427b94308087176c284874a807f040c0cb8138801b41ac03b903d007e43bc0218257001a57d47e68c6d0322586ca4d90e121e643b47b5845d0ae62bac2e68b05010e522480b94fd0f62396a03bc03f21de00340b18963185a572401185510d4500fe02190f3007e137c27190172d2e30bc63680770fe215da01fc00d21e615c40218af70a1201fc80b803f03ee527a01fc00d1f9a00fc617407f80860034131944b1ed630bc636961b017643b2021c00d00863dac07690ed12d201fc87780b321e641ac2b8800d09fe001a076c07f21de41ac0599017001a066203fc0ed20d60aac83580431ed601fc0b2815d04b903b60218f6b00fe03b4876816502ba057c7e690dd00863dac078906b0202038477d935f18150406059901701fa04a483540eda0d602cc80b80431ed601fc07481011f9a03f4879812921ba057c63680ed04920a4a080d0f3051a0574835933d0166405c0218f6b20d601fc07689791c22108c87590e909ce57e423d810081670a5c0218f6b035640f40bd906a816306b41d84043816240f4835800d0086405c87980b321de15c400384df017643b4b0d8e2b18d902ee2b881510826494c42c94fc816702c481e8043202e43cc0d6906b016600347158c6d2c3643b42b9845d000e246465b4043803203fc8358193016240f406d800d0086437414d961b21da02ec87795f51f9a064487082f521e6136c2b987bb21d613cc00340bb816240f4835804321ba0a6cb0d90ed0286036c006857b0826001c26f8124808741ac0a1801905b602c481e80db0086003405d95f521de0664876961b1df60654870830d21561124c8694ef1d621024874964921d506660a1857b0826001c26f812d25c2494a05dc0b1207a0c7c83581431f9a31b401a8e5b2c361ecc87687ab033202ec1f941998f3e26240cc40bb816240f48358c6d2c3643b400c807f041609cc05d90f2816302c40b180b3036902c67158163185d020e0e6961280ff01fcc04827680ff020c7e6807f21de02c481e800d035a41ac80b90f3007f00fc15840838162173c81e407f80fe020c0068531016240f483595f51f9a0b24033819121c10b2683580b1207a43ccafa800d000e15cc158d0ed2c3631b2155d0ed0ae643ca058c16300f602c44b1427784ee437214dcefb20d631b44b181952bc6438214bce2b1f9909de195801884cf0b6c00c419789ee13c417c400d801a065a093c4290df9003609390170ace099c87785831c5641ac8768fcd01d2052414b8c2f05363dac13b84f521d6101c00692ee853706ac131429789be099c8778127202e38ac7e68277a0d6049c80b815902f6) (q (ReplayFast.packedGroup 6 0x4e3a03ec07d02b503d62c1802081c31a5c50840038286000a01bc0371b55031655a8a89158e29cc55e81e3018900de01b82bf01b2057407a80e11ac236a4afa853c806f03643a686b10ad20b0415f80df006e095a06fc13d004208bc3a640d9858201ac30880d90d6636a419b83a70752037cacd835d06c21b6c37086e702220bac99b837681bf0cbc1d4812a81b30cdc1d48037057e00040f982cd019b15640c44037857e0b043908699019a01ac3089629006e106c27e40378e420b0415f8699019a0cdc17586db057601ac1f791f10c220e9c1d4934701be20cc11684df00021acc1ae8037040e4d3a01bc72b04fe0da48869073221e42bc863911102a203a401b8223008e589a066c2bf05821a64390934701be0aec3a696370d4e1ab406c812f075e1d34c0c84c7106605041ab87ed03b203320a0ce21075d04be00080d9075e0b0406f83850556036616082bf0d321d3415e96370576606430884c70e424d1c06f883325aa22cc097813107420aa423281d901b24722095c00100ed04961b9854d1932324414e8c9a8207040c1b989c082072d241bd8c9e81f70c4c66040e1833a0b343a640db8dce14cc1af4083a1fa4504396914480ef081c002403b8dce1b8401d81a280cb148c306874c80931c441c486912f2100fe39080670e9100d621586fc805742840708f36800b00d48948005226215c483c4005800a00ac01a8846805700fc01a9129000a40840158fe101fa1334896812b00420c3a01fc035225200ac20983f6806b00fc01a911e807f00ac8988039224614ac83c80db000a40847f084db07a100d601581850a56596401a800d0432089c10f90c92266020c8584035807e41e406d8567000a40840158fe1028200d40228039224601243ce87c511c90126203840d223e44641de967e807f0124822803f224641e40748005204200ac7f080fd028214ac89883cb04ae137cb084049a0f200ac0bd8fe0807f00e4015d079226200ac2b385730ae2448c89484270d4500ae0158abd007e004466c80070e4210fa015c03f02ba001481090792262012426f811f2bea10fc01580fb208a13ccad78181223e1ecc89688270b0659fc891911908b25882024c03f22620574002902120f2047cafa843f0056008c07d8049223e139c06395af2c2e1eccb3f9123104e57e488c4049883a0eacc7a403f83fa00144239129204241e40a18abd000e13fc01f91232c9259ac88c8f0d081e0384092403f800a40848948847028603a42098124800b0014024803f00ca5a5c0fe800680cb00fc02480050072163412b4049a0f244c42b891290ae6448c21380050ace0ffa01fc005164e0f6a002d07922620f1401f91290ae2001488f84fb09f20124008978923ba336408180ff05f21d22024c0052c16447a002d079007e44a40a891310ae20f1426f83e10812494c42b882312ee0f9488c83b707e6137c1f0803f2252102483c8151078a44c42b8925310ae208c1f583e5076e25dc88c885b108203a400284950bc65bc4899403f89ea447c27884f702b20f1483c913105fe0f8c03285730ada448c89684270a6201dc06d803f080a0f5c88c403f8e5601240ac9079007e44cc3a1819d21ee003411282670ebd00fe0ac825921ee00fc01c42598bb60c7c3a380ff003101de1e2815920f244c41f180650ae6448c213856d225a01dc269855880cb0f6c032912320f257d4b0d825880cb0f1455e83c5002233641f084df09ea447c27b84f105fe41e40748065042a1a6423f9699196d0bfe01a803705fe3f82032c407009201921e2c4df07c241e41e291230b1a03a427a911f0092101c1fc8fe1006a0524208806580ca20a42004411878a163428c8159042a01bc20883c50b1a53cc1ed441187f20f6c0c381ad01e60ec2200d6212c0a44641db967e87f30f142c684f7087d0f160fe8583225a056483c83c500710f8e0ac9079029e052487b803f1fc10f86715803907c6114c89891230b1a11641f043e387c60fe400383e320f244c42b98571224644a421383ff82b214a21fcce2b20f244c455e857307ef00e489143e3a0f244c41f183f7225215c455e43f788a644c427a911f08b211848918f7b084e591a1f1c45320f244c409883f70ae615b42b89123225a44a421383e30a623dec59d95810ab10fde715801119b20fdc1f18f7b035606121fbc72108a65e241fb8419241a461ca0143f7a262447c27e8459097a0fce74d912281b7038406d83d11e190f8e898845308c20f86946911e85ff42c417f91dc87b738ac0c243d7aee647a42ac43d1a9363dea1e5c5732c36448a1e2c18129c241121e1c32b315a0c52040c0210ab25dec040830d24590eb61d281ba87571c7c393852c872f137c42c9252822f1c8407f832f022e1d22190d877007a0c821bbc177005d0db639086711076118c1ee957286d7129c711802086cb2244917400581d211640024321864216220b4c31f02d1012e2f2804b2a790d462ef85e11a590d16376850f0ab64daa1a1c72b0663149c20842958a9a501a078c0f105290ca6116864485df12ec15883da802f005c34082ef00f604ea00bc6810946005a191c2cf0f79081635d858f05820afc09e41cba4ce130410281ca864361dc01e8020862312ec084853f0b06245a184c5e50fc904360f9810c81eb0b0415e401b803603d20b2c01b02c9) (ReplayFast.packedGroup 6 0x32e41b28181192e0e245e34189a30a03341c3883710e20554a318ce3302a036450e8ce52dde325c65486ed0aa60e24be08bc7119e0604418888d1972130c1428cde83030b2c14c8cde82fb006455f417baf8232a20aaccc702aa338c1ea98eb018a2364000879102bf3394a488b5282ab331c1ea8155195103660008ce301b2331c00c98ab1952334c0aac0c50297157428798fa81b3036446e888d0002338c65480190ca662ac66984892a7a255c2ed87cb19be51e465c40d98002338c388866f06ca325c654801931560e0c6698b53091202a41b78a0a819b19bc51a991124b648bc6718cdf0e32331c2628cb90abe334c28d828d003103162a58ca881230dd4a3f403980a60abc167802f0c520d8c90586bb122e03fcafa831702be58341a7833d13d201bca1f8e0f132d00be04881fd005e03fc94180390122033202cc32d065601ba01cc2cf072656142f59445075e1fe4ac986df0c920cb40378b1705b100be02c802f059e0d8ca708038805f016416780ff0c920954129819b01b203dc062830700de07d458b8315063600bc1d3810528890366167805901b204d61e181f281b30ec407f928306b6192429d40c98042486a02cc091065a01641da4091859e02448d382cf01220c5c0af831b046a0b22048c15d01220b2416783c2818b08e44ba409f83fa10c400340998a8a1bdc48d87192482020446c82830f220644a674085919a236c9fc4081908a21248c288cd27f101fe04b93a70b6201fc01798d708e901fe04b93a70b622f4c017405380b2014c15f807f02ba1f0409a82cd085636a429b407fad9e014c6af405980a600dc2d34053ad9e01644738053003201640b8807f0102159c06240818a6a014c0b882bb006e287402c801900fe0ea40e7878d001609dca4f40538576026429a96cf00b2061c02986af0d521fb40424053857600dc05c8081013214d4b2b809f157a0164b67818711da0e9491580c9075205bc0298541031a26342188d1b18ee14242648ee91eb23ee422e95ff02962bc457a8a790f521dd432f87e101a90326b2b8b21116e157c1ab8af30f1a5a3a04fc0c9158d0266b67805911cd0206b6798cd003201fc1bf83a500b2020491540858d52062c3c6408181720aec038407f80b2075402c96cf0b29016615d8059003252a40108abd0862593c2e1807f0131016603f8037319a020402c8abd010a027c218966b0cf2258205cc02d10dd026601b834b12c2031c04c8aa7075205f204fc07f319a60ac02cc0210b0605743e0813508560162042d82b0a4d020603f96cf2dfa0e94063407fabea00dc15d82c100fe399c1479657012e630c43780190d0a03fc299853501020ebc17e86e9010a10c40bd964f041a26842ea4085804200dca4f408180420afc160808505da10c419e83ed04ad01feafa8021006e527cb7180372bea10c435786a9013e0aecb2781052cb206a41d7808100fe00640dd830b061a05540bd8287056604d4201841b03120d2c05080d903024e849d28571037e3e348b092a121aa118413e80b8830300dc0c0407f8a6a01fa0d4c4310d5e1aa404f82bb074a05ec1ad81d700321f720c5c18b0fb906260418f1b03032d640548cae818b0ea415d837d039e0e944378037319a527c062818102f503160b1816d0189060601b852706fa0e94c6682bb058205e425d8181306a5e2a0c0c0370a4e633427b82ee82f710c41248332828300dc1d94121896e2c72055c0ef09ad01ae01b85410b12162c252806a813b08b419b8335013a07ccbd7409d866e07cc102406b8a4a0af4bf7809d0a4614dc0358d60813b000405e96790b06148c292822d0c8a02ac04e812126922c82090c2b71b7a10dc5b480ef2cae07140a040ab845a191405e96790b06148c28498ff0d76176cb0685fd0242027405e822d26920e6c1fe80ab004d04866bf8dc5035237aa04ec0bd2cf208b43228b210a4a160c0bd80bd0a4614241168645013a5b3cc7f86bb16022c3c57285db03510276090887b0a66060449982930e7e1ce415e87db0226358c45b8095005e0ae4343809c830359e41a98385012a0e941498739057a0e84477810082f710fca7087c10e7201620adc02106962af20a8c04f0b15050e37688db11b221dc3c8937d0925004ea9f801280ef0e1403b4055865e00dc02a83b48283358429f4055865e00dc02a86bb2fde35840a080f50a6d050619780551ac20004c1a803700aa1aec19780b331da1d3202ad679028201545644141806e0cbc1d983870bfa181c2ed80b306fa0d9cb3c800107aa01546738ca119f6195c37a82470a9a267ca3088cf02820b1497886df2c7a5a4c21f89ae80ab09cc2fe81430cfa02cc197803700aa220c46d83b3070e12ba0a1c0b306fa0cbc01b967907aa096a02ac67d0bfa181c2ed80b306fa0d9c01b805502860e2400085fd1efe159c2ed8ced199e2d6c2ae88bd0f02330446c880930d2058c90141438002327a02ac54d15de003422187631932231c38b88b5230a01520a0c6070bb600dcb3c80011592328467d8cef19ce33441ea854d15de267c37a83b3119e0e1c4429371117a058c8ce8cc2812300dc1be8090827b13041e34037841e00da06fc43115790366110821d218900de01b82c1057e036406f8c4a825f1b9c0e5404db1e20132095c019067101a6c78806881bb21f406e41118356)))) (q (q (ReplayFast.packedGroup 6 0x582c68d88ed0542158c206885f10c21ec44208157092101ce01081fd2bea012e68d807f156d008601397590d2e12ec084853f01ea18ec32080210a322ecc0258073042e52a421f80ff0e4e566425c81a080e71a5c03984b911cd01cea54843f01fe1c9c1cf404b897614fc084869700422ecc28c86410c7603d48ce80272eb206d4a4d804b0cb6006407f81f925720e7a025c1b523621e6a013c0270d2e012c25d8029233a03d4a258073111601fe2418ab880e72adc013c027243604cc25d8019056259bc0fe4027826612ec2b384df0a82155c07a802702e214d40d581ad019255ec97185092cde246400c8101076e0f1c1e480730626330a039c0fb0626328c33786f7319e233c46688c71062223442491850392135403986c902321de42b1885f10ba206c3e181c32132587c84a4027a31a10f401384bb02660084b3781010031012e8d0810929e624349ab4029a9e607f2012c5471579007607f971e80271f0429c40118136239a000c01d00322adc070801300221f2c1878025003a00045618a9f1572199434284370c9629ccbd6811b00a6535431480a908523cc4ae18ec8804b038400980110f962ae4329848912ae152c0a5801f95761314560401d803a0e04c668ac3003a0e0455b801d00020e04a4f8383287e0b3c009877301c2152c244865302960fa412e893f02ea076ca72801f113a226c41687df230a28d41c3920b2b3646ac04980db2442090432482d914e61e4c054807f089609ac13c83c9152610d4548401f8706038400980ff059e0e041f4825d0abe152c0a586530e22012c337943f000254f4c3285db0bc202b459787710cce0a9429a8a7914f608dc53f401d81c2004c000949f319a03fc388898b061e007400f80af004a0fa409f98151222178446d8d031932199cc4f84c50051009600980e1319a0004a4f801d003e00941988d1c804b004c0708711319a00044c5830f015e13140128ce8815f201c0cc866f0cf63442014c01301c232941f48d1c804b038400998cd07061c4494588db10ee4d348f48350803f0074070800100266334a4f80a70aba157c6488c8f1926194c24484c500510076070800100266334187898b0de2527c00e855d0abe007c0128ab7194a328c2628cab0bc2387c09488bf070e0e244428299177d00960708383257647a401e401f81c2004c3888773195a2b0c6658cbd098a463c67481630cea478401e86670602007c5e5922f11b62364c3d880917d50076070801300026334187898b293e0b6c388801d195a2b0c4e889cd0f9632f4012897d25161df45e58ce9070e5c7406584c50c09009618788db11be21dc3ca934d148615f42bf84150452122c104401d81c2004c07f82db0cde0fa409f9815122254844d289a90bde17b446d803d038206fc33395d30e6d004e00985571a960094c668019003a2b22014c9571931009600e80251746009400e802900322a12014c0c501c20e0c95d81bc804b009406280e1003a2854014838300322b22014d1e9000a0dbc95d8d32804b33d400ec025254a007400c838303d500760628001293e167c50a80e1012a007495d8ac2803b19949fe80010d065544029886f103a240cb07842901e2186c00e84a8804b0094c418154804b00f400c8a15012a199c38396ab004a00a46b180af0246239a062ca1501da031400c8ab6818b0e0cc4181bd018a340a076ca1501da342c0af838303d62b2a0afc019159503b665980ed02be0e0c0628b4a82bf0064070938502be0064551415f96962b0c1848bbe81db199402986830d6a176cc66821306ce30948d18b4a81c303ac0bd80e100022b12070c00119b203b400c838107066334c41946f1a0e057c0f58cf11a5e19340548d3d0912219c37d83cf01c2347c64c988f098a129c79740ed81da05ee0008b5881db05f43308001015205ecc4180ed058e00641b782450676046c37f8f2b03b648b4bb68425012a0f4a0bdc17d000205ec076801923d62c320bdc36f02f505f6000836f02fa05ec076417d85b60064571417b870600120afc5431a0d02d66788cf50a8e613465e408b8dc21b9cbe8403d957e02d4672803d0116338205acabf007a338405a98bb19cd02d605a8cc7157e00f4670815f19a608b46718ca90dda1c442aa937b119a21dc0bd8c9706e601245e39841283207f20bdca1d157d057e55f815f143a325a0afcb53157e00642a680b5198e00f4670816729222f1c463918505760e5408b8ce32b4232e4066c2970b8e1f9a05ac0cd19ca02d40aa8ce70a9a157438c89c3138e057c67186ed0a1e02149fd857d052a21dc43180e90e5e1ccc55f84150452006416d95d282bf00f46708abf003201541978bc7072a05020aac03d19c262ec55f40cd80022afc0668ce7007a62ec67040cd99c602d42b384df068502d655f84df07a900f60668cd3016a339c55f9877198e01a465c855b007a0e64a2f91750a1e338a06cc03d03f9033605a8ce706422afa05ac17d016a2afa062c36f000902d60628cd3016a231c0aa946319c6033467286ed02f5033606298ab19a5031605a88c701b203140af40b582aa03fc8c28871238e03341c3818919a603140c08ce300021c8467296ef016a325ca9583730712233c4688bc703be069c3ca82c505a2058c1a682970c6632e42af8485306214241b64181819a0e1c33787112b42) (q (ReplayFast.packedGroup 6 0x19443ac88c7230a6054467888d0012131455e8ac10bc24f042b7986280072b1437686510eb2231c8c29815146a233443b88551092233c442875100062ae401084c5120a23c455a8ac106e6012402886931511008621b82fb158a2aec2ae825700e2111c8e991cb0a1a12d4b608693153e04542f787b509da0f748e784752936030c07a876b2c6a1882001d8152482157c55d80031579005e00180d8801307f401080030976146c00b833b250a009c3938035005205d40bb850714ce0b543de870d001203d4aaa8440804f005c0018035005613dc00b833b000612ec0ba8027041600262c58009014d009e00b800301ea00e41be8027088100e600b80f50006110401c80268057005c28c851b000612ec3c9803500561f6c3de8359075e5f640e283b0806b0cec25d81090a7e0aac12e80f5074a245c053402b8a36005c942870d0a3a000c01580dd088100ae25d80210052141c00b87930676146400183fb054e03d405380278a3a146406b829329be1fc200bc519004212ec04a80170e4a48449fe87872d960fec90c85e70f71005e01080950a3a146428d84bb004e00ac06b83110052141c00b83fb26e6037458c870d012e05943de40178056008406b83110052009c28e85190a36005ca1c863b0cca1c3490d96a102261ef407a81790526025c30080f9007500ae01080031585009e01080030e4e009c561851d0a32035c015921b01ea0a4cb7b83b529ea0bc2015c63b0c82245cbf7813b047a2b42013c4f30e4e008428e85190a36000c013802b07420e94561839b06221a1c086807b272600d407a921b0c925044bf74035852608c4047402b8042000c56180d70765009e27987270a3a146428d802100060e8c1d48027158601c41cd83110d0e11c452c810c804f39641d1922b075200840018ac32d420c42010c0030976159c26f8a1d30ee008411681fd0a12146428e80d700320c44c55817102da57d401386e10e1e1c9c279802b06ce623c01a8bb32ee60f4c90d83b70a8203d4071866305360bc42ed94cd06320e8c0258be71266011c203845904565812025c8cb13264b3a023d07d0ed23f9201ac2dd050207b40f985f2805708b409a83b506360a6c48b95e9299a04f413a4027804207f400c802701ae0c44afa8171315603fc28c822d30ee287400184bb0ace141c3e782b10f7a0f74169921b058a0b4407a829b2c2600ac0d78395006a0ed417b9508806b0e1c2ed816301fe0d9c1d181d12d42532c159861b042a00d402383d900960d2401e880d25364bc4469933303f632c2025cbbd1932275444088750f2207ec65893331a61011e0238d2f1a76395c68340478692203494d88d303f632c467d8c210682379a01ac98513e222946399569054100ae1d982f50761009e07f80d7062213dc05881ad0f7a0bd41d94021943a000c25d8021026607f428d85af09ee00640d380ff056205c408887bd24360b4407a8433062632f2010c4bb0042032422a81468043000cc3b9759003262ac678850919ea33cc2a986f7195a1c4432e937b01aa2334463884910ee46146958733004e00840db402799e21c441c383952f222f2a010c2290a320b6c00195f505ca008407a96a11a36272420a89d12ba500868d088af0b15002625184a524361904324863b054e468425d806f0a3a07cc01080090dc217fcb1d85068043190432480092fde049c4b7400980ea135c11985d30dc20762001c0730a3a146434b80590c76486c07a85570042009cbac802b2d42002404d8002801357d431d8637098a5074b1184750996185404b843509e616ac17487bd00ee05cc0b240038d2e016431d921b01ea01cc0139759004200acb5080e32bea147428c86370aae159c26f8d1b030e011c02585ab0b5a0a84206807f29ea132c30e8985006a08543f883b300ee0ba404a81af0012070c001856480ff12ec1d582d30fb60e12025c70d0c2a4f6404992b90756176400c83f502c9011e0b8804a80570084b50802100b218ec03995f52436147428c80f50c6e009c2b384df00fe026c229941d2c4600ac47c80ab1322409c7669025202a404410a82e3008e2a3c072409b8042016431d80732bea486c28e851901ea009c0c3809b075a012a04dd395051e03bc0a9978a805718dc229941d2c4603bc47c81c5042a261409680450f661edc40c856322da00acb0e915880ff008402c863b00e657d490d80f5047d01ce02c863b019101be15391a1097626fc27f963b0b09016601081fd2bea016407a961b1abd016601096a1004e01cc03f81bb00b200840b981710b1614d40fe95f50a3a1464bac86970032061cc3b839507460e940e7823f01f2192c049806f0bf61a52049d77305a6185203fc059004201cc0b8858b0a6a07f4afa851d0a32009cbac81af00fe02fc144806f047e08f41d9407f830e006407f869701a2630c170823f05ea4ae42654059804201cc0b9817102da162c2ab854103fa57d428e85190a12009cbac856709be114cc7884c50602006403f81af018201bc00c828b1a3623b491589c90ac64b3c465885f10ba0f644c993c100b207b440d87c30bda0fac4c2827b0386425203fc0ff08660b44401407380e600842c585350aae07f4afa80272eb2159c26f807f012e12ec262818701260a441f884f306ae040403b40938d2e1cc450196570ec901fe229898d08ee) (ReplayFast.packedGroup 6 0x12c015c02b015600e2015c00506f6009a011c3b300270e94009957b01724e14afb8023318602c478380ef317d008e95195f728be55ec02b401380a6008c026801305460d9c015805b00722b0c5648abb007e194438c856b03ed016e090856d007f00e4564891f157500ae04b90a08047014c0158023009a0ea41d281bb12e606dcb2c80ef00320b6cafa88ed02de00fc119809b01962cec68d8c7700c63ee4831821b0f6900fe6af816f130a0b6c11083250ffe1ebc2e588ed1a3631dc0318e5b1f7100ae1d28023036e59640dd804d075210c4029801912e600fc18e82db033a28141a5803b0066029402d94e1069600ac4764023802601341d2802300a62c9c21881ab0c09016e838909b105e428a011c02302b2019c026403f807e2c22011c0130272568c011808a809b004c12b403f81963c1a009c3a500fa00fc55e8013036d00fe1d2807d007e0aec25d80130a7e06dc5fb805a8027004c01fc04d00fa00fc03995f5086202f407b8053096100fe03e83a5007e06dc55e403f807e3364026807d07520e9455e81bb03fe03bc13f809b2bea08ec041404d874a029cb2c804d157a07fc13f922a814f12ec29f843d01174d84473405b80b610c2026c07d007e02b4026809b01162542009c07d007e0ea41d283670576029c05a8161010e527c5618cf519e20144bf28013197902d603e803f0576029c15c82b52cb2054ca4f80bd010e38441668ac331e631dc05a40bd840613fa053c03f020a047c0ae949f00cf012c199404d807e013450e833b00a6019c05340ad81ee1a7a03ec4bb015a14fc21e936108ce12ec056853f087a463c1d2803f293e0d9c09881b901de034415d815317ee10c427b808700fa33c40288cf50dee0f64a24959f197902b601f949f074a02b402980bd066610c429a80f716fe0dac47984b0817b00640b881ab026212ec27a816b05620404bc3813c815b014c9ab94f313f210c2033c003007100fe25d83a9074a05043908067007e13f43a68703083e08ec30c84c5148e02b2058d87701723c1c087409d801601ae035872b0ace014c00680bd213e039c04e9107044a053c0e187c510020c9a057c3710bad002e00580af1572002455b8039158a02c455d404f85b60aacadc811b009e401a058d8cf119a21dc424854f0cc61bb43a887150a1a12d4c1797650daa03fc05882df24f22aca058c04f1d31002e05880af1572002456280390dda2adc57c854f305e002c58840b1956e02bc55c842f001200e432e8ac50a9e633c78f83cf119e20c422780a914f502be0048039093a0542022d6cb27fa042a012c5670049002e0058044815b03fc00c81fd01bd02ae2b3800907a9026e02982c2812f2b242ae8aba8127151437b808109b1023e360943a808760c4021988680ff474c49e96c0806b086c01a406f848e0e2433e877a801700b400540578cf22b0c5608abb157200e45da8ac48017159cabd80570f0e01bc005405790de55ec03f8057009e170203fd57b01b101c61c9806f826e4e14038806f073a0c84a2d860a80df01c4afb93a70e4a1b84391871d00fe50141ae836700de0ecc01c8ac515820a8c02981b3158501bea1583a92bc65f64108935f00de013c6af407f8c861e22038c71d293e0e4c03887230e3a0b9c5628039158215349e0886f158501c628580710e4a095c3928abb06420e746654071804e01c4ac587230e4a1534a48837b119e1f8c03f8db5270a3004b938ca480ff01fc038854d0ace36b4ac58725199501fe38e8725199901c63928070806f00dcafe40138abe0f02000d5f50002004a03bc00100ed01ee000812a80f300040814075800213ba039c001305501c60008cce80df000454d405980022f3a02bc001163501460008cf2809b00041c2404b80021562024c0010cd1011e0008a76808b01140048aba808b137c02280d9158501160008ac7158a1a0caa88abb156e1e1478f85db0d6a198c0aa403980022b1a013c02716a200241ea8a72804f00ec0138725007249e45ab40398076009c9b78038807729cc0008b5b008a153401d404580020124081403b80022d740228b4f0092012c0238b4d16b651c436288c716b2461401d920f16ae0e1c08b8018808f00045ad91a1098a15045aa8103008e4a2a025c00100922d240228b4f16ba157c5398b4d086e463c262816316aa040c38b8019033e03fc5928297311a0e5416880572fc901260228b4f09762d74024855f14e6558c5a64049800201145a784bb16ba2d6c539956303fe5eac1798b4d070e15041b3920f008f4894a38404589be0112013c001004e2d5c5ad804d0071009e0138001169e2d6c5a58345169a63c4539404580022d745ad8b4f0aba011404c8b4c808b2d745a78001086e2d6c2a6855d0e321bdc361850b27f602145ab857d10aa1a1423f93cf23a100ee0008b5b0abe490493e928b169e1afc5aa854d0032639c284828c80732d345398001003203fc5ad85670ca20f7c58f88c72eea2d3c8e3982b05ce1f640b18b4902060b14be64035808a0514ae9400181d60002015c571038d00a62859850804f59e45ac4021a3f201e49af40039592154c0018ac50dda19443ac88c7230a6054010802700122de455e40278dda19443ac88c7230a29bcc0a4021958a1bb43288759119a21dc42480211576111c8e996c102d22a7a010cac50dda))) (q (ReplayFast.packedGroup 6 0x1b4539400f801e00540148076801f003c5644015801e2b249fe801500b601cc0298abd00722b0456286ed0036007455d8a1f11721e449be8ab6803b005402d92708037176c2ef804100a200f200ac0150036007400f806900ad007e00e8015158a2af401c801f1572153424388d10f2a098455d401fb162006a00ec01b002a2af43448ac500d22ae40148039158200742a0829c803700e40018015801e00540f88ac8802b011400a872101fe003c1918ad6802b03fc0ef82c50e4212ec15880450072003c37b918d02c602bc542400f957a00e43b9800f01fe007c00a86510dee1514c8d86c3119e23444468795000600c455d832f058a010c55c918f02c602bc0134015803e003c55e8015067600e447a88f1157601d401386f70a8a1c642ae850b123612d4a67865f02ce09149fd808109aa15f45b888cf081a03a40a4818f0fc609b49ea826e802b03fc00a803d004e009400d8ab8804b00e437b84c5231e2b040b18305015e02ec56240158072151437b833b01fe1dcc0288075004e533c32f8167048a23344638a89109221dc8e3807105f62b14acf801515721b44b86918e803f2ad400780ff157a00e43b982cf287e009454486f700620154562830f005e4ae400f8ac116f24a2c46c879100f900bea1f8a8901fe0b3c0188055158a1dcc17d867d11e223d41be82db00722aec017855d12360eec01e81cd079a050a018c7730072000c36181df157500be0178053287e018c13188a7025e07bc14f401f8096468200dc039004e047455b400f80ee00e454f8abd08ae23443df88c7230a233c97880250ee6003c2ae855f157200dc024801f24b60e1c1558163003629ec65280a90121006e019801b1512009c1218030806712ec1558039000600fc3908033123901262628aba807f009c5608a57007900de55e8a9f001e00dc01c855f157210dc3e4838f05560de401287730092000c042803e806f157c55c84370f920e3c15581630c9a00940288027156e00e422b88d10f7e233c4188379015206942b9844d0c6600c2007c039153e2af422b88d10f2a231c8c288cf111a20c41bc928b006e093c007806115721e84028805f0c5a00c601c8027156e00c401e405fa5160eec00f400f84e6009419d80390df2194448f91530efe2aec365838b102a204c4008ac1098a23d455c98311c3612140cb841703d21604113800f0e6900de01c8a9f157a115c46391852516233c44687e90fc60de401286f90ea200dc328866f123e454c12586c701162ae4041808f0146093413482a500be5a1c121848f011207840ee85f1110e1e9c3e980b70401023e53f84c514f5022e01c865108ae233c4468bd9032d00de01c8a9f157a115c4678831006e2ae4030c027249a2ada01bc08b00722a7c55e8457118e46149458061010619f43bc8711158a00dc3c7408b80722a7c55e8457118e46141dd867d15110216019819281072a542628a9080ff1bdc01c407da8ba009a022c6970089004e04e801280d701ac009400b8016004a02bc69700ad00be017801280e759e4009405580aa004a00dc01b002501c65b2801280a7014c009406f8a0a004a01bc0370025018ebbe801280c31a14009405b8d06004a028c6630025012634b804880831ad4009403b8d76004a019c35500b500a60389262802700a46658ac300260e6490f81632ede4a8c173945f19e2014401998f1003204940f28c9b1796533c16281828053010401d802880832b0c00998f10066156c65e403b9586004c1cc87150c3d00a6019850b096a01442a286f7005201040308869007615fa030c7510f22023c45540418ea2211442487a3119a023a014c2c51586014401985450dee006402082830076045401492b710d60d9c43b807f234e33c2020cac30026014442488cd2f920b9c64d403b958600cc2858013073263c402885450dee0a0c0c894cf119a215465e8041254633a2009c0510066151437b8cf5002612d4285855d12361c64049808127f602140a4848d235e2154206921d09d60ee407e80990322533c46391852516079c1f34013802616e40284013999600cc2b38ac300e6058c50e8cf500a2533c46386f7193601bc5e58395000a004c066803b197a197c2eb86cb2b3d016e16b87210976068c8df8a1702990116a2f839325a61c7402284bb1caa4ff42838095159901361be832f005700ac1da4033958602ac66b402d8e322422015c3af00430e940108185018e00b401585c2805b0e9401080c7005a014c002805b24d601d2016c3a50042031c02983950032016c015c3a5005a09940154021874a00840fe95f503a9008602683a500c600cc002806104be03cc01082710a6d0186a2595f501be586c0ad83bf032a40440e990a08067018c1478061074a00141d38395003206b40838032806b586c2bc403380320b6c00380532bea027cb0d80d3077e0d2c0198195014240448469063081e00d2031c053074a57d403180f700fa020c1ca8019035a52c41e182c281070e9403a800480fb0e9c1d2965900c600141c695f507221fcc96a84ff02b62b14b2681952749018eafa80df0032515c3114061874a00141d3907102de05fc0ca903f1e060a3c3f9961b2bea31d42059103028e283c88281c304ae104c1cb87c480b708cc030404d8026061cb2c8184805700ac026825f019e03cc138921a809b) (q (ReplayFast.packedGroup 4 0x15e2002c003001a019a001c003001a001403b949f0166001a000c003000200241a3400180020ca40254001801a004c005949b0002014c004800300de06d4a4f803b00220cfc445857308561fec0ac928d2f0e137c0464013acd6002e4738009801a012c02e81b080030034025800b293e000401a80088003002ca4f83330016097c0018087000e357c96d80008013000c0d880092dd9002e004800300320cbc011802b065e002a000c0010861003e50e8002801b02ac001400b8032000a004c00307220e540108009070e002c006400580f20012005c00b0cde009c1528bbd00da0162005c027054a2f42004c3990007002400780170005002600780130071000e01c800f0012000c00540099592003c01c806b0012007419789710606019400d8047001e00e40359463012a0ff455a80390ca20f7c4639185119e003c90a80151582009c5448abb070e164cc2b9241085a2ae43498ab704a211d405480f51e69007603b801b9592013403f801f06ce006c0128039001e01ac2a9801d157500960268a9e803f01ec002401b845a003a004c00f00122b2400d800f007201ac026807f0aa62a7c55d8379003b1c64aae8387009d006e007803900d601d400d807f182e2a7c4668ab5007a00b455d401b80ea00e4197803d15760ab455b40158072) (ReplayFast.packedGroup 0 0x3c00080050006586c0038d5f2bea0002003c00d0095000e001800d0096)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37740 : (runProg 6 (evenMask 217) (s37740,get4 s37740 0) p37740).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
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
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3903 := (m.poolC true [21] [1, 2] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4147 := (m.poolC true [21, 38] [2] 0 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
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
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h27 h42 h64 h78 h80 h86 h91 h96 h102 h106 h109 h111 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s37740 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3583,(R (R Z7162 u64 64) u128 128),(R u1 Z4 1)⟩,⟨(R Z941 u27 27),Z4420,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1817,Z5280,Z1817,Z1817⟩,⟨Z2699,Z5962,Z2699,Z2699⟩⟩,⟨⟨(R u68 Z172 68),Z3786,(R Z7457 u80 80),(R u68 Z172 68)⟩,⟨Z1152,(R (R Z4918 u15 15) u86 86),Z1152,Z1152⟩,⟨Z2032,Z5410,Z2032,Z2032⟩,⟨(R u117 Z2833 117),(R (R Z6566 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4098 u15 15),Z7719,(R u1 Z398 1)⟩,⟨Z1325,(R Z5027 u15 15),Z1325,Z1325⟩,⟨(R Z2238 u111 111),(R Z5525 u102 102),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u121 Z2973 121),Z6834,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u14 Z656 14),Z4288,(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1533,(R Z5147 u86 86),Z1533,Z1533⟩,⟨(R Z2478 u64 64),Z5720,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3237,Z7009,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3641,(R (R Z7256 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u4 Z984 4),Z4550,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1857 68),Z5310,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2721 53),(R (R Z6098 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z228,Z3829,(R (R (R (R Z7487 u64 64) u80 80) u111 111) u128 128),Z228⟩,⟨Z1181,(R Z4938 u15 15),Z1181,Z1181⟩,⟨Z2066,(R (R Z5430 u27 27) u91 91),Z2066,Z2066⟩,⟨(R Z2883 u64 64),(R Z6716 u80 80),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4126 u86 86),(R Z7756 u111 111),(R Z490 u106 106)⟩,⟨Z1409,(R Z5056 u15 15),Z1409,Z1409⟩,⟨Z2278,Z5558,Z2278,Z2278⟩,⟨(R u121 Z3028 121),Z6861,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u14 Z672 14),(R (R Z4315 u27 27) u91 91),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R Z1605 u91 91),(R Z5188 u86 86),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2576,Z5749,Z2576,Z2576⟩,⟨Z3357,Z7064,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3692,Z7358,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1023,Z4678,Z1023,Z1023⟩,⟨Z1931,Z5336,Z1931,Z1931⟩,⟨(R u117 Z2744 117),(R Z6306 u80 80),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z316,Z3863,(R (R Z7566 u64 64) u128 128),Z316⟩,⟨(R u96 Z1228 96),(R (R (R Z4961 u15 15) u27 27) u91 91),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R Z5462 u27 27) u91 91),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z2916 57),Z6742,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4169 u86 86),(R (R Z7790 u64 64) u128 128),(R u4 Z548 4)⟩,⟨Z1452,(R Z5084 u86 86),Z1452,Z1452⟩,⟨Z2348,(R Z5656 u102 102),Z2348,Z2348⟩,⟨Z3094,(R Z6898 u111 111),Z3094,Z3094⟩⟩,⟨⟨(R u14 Z773 14),(R (R Z4344 u27 27) u91 91),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨(R u65 Z1694 65),(R (R Z5211 u27 27) u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2623,Z5813,Z2623,Z2623⟩,⟨Z3458,(R (R Z7094 u64 64) u128 128),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3754,(R Z7414 u80 80),(R u4 Z151 4)⟩,⟨Z1088,Z4718,Z1088,Z1088⟩,⟨Z1995,Z5385,Z1995,Z1995⟩,⟨(R u53 Z2763 53),Z6422,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3886,(R (R Z7651 u64 64) u128 128),(R u4 Z345 4)⟩,⟨Z1293,(R (R Z4998 u15 15) u102 102),Z1293,Z1293⟩,⟨Z2194,(R (R Z5495 u27 27) u91 91),Z2194,Z2194⟩,⟨(R u121 Z2938 121),(R Z6787 u80 80),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z595 u80 80),Z4230,(R (R Z7826 u64 64) u128 128),(R Z595 u80 80)⟩,⟨(R Z1497 u125 125),(R Z5104 u86 86),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2418,(R Z5691 u102 102),Z2418,Z2418⟩,⟨Z3183,Z6962,Z3183,Z3183⟩⟩,⟨⟨Z875,(R (R Z4365 u27 27) u91 91),Z875,Z875⟩,⟨Z1771,(R Z5247 u102 102),Z1771,Z1771⟩,⟨Z2671,Z5856,Z2671,Z2671⟩,⟨Z3530,(R (R Z7136 u64 64) u128 128),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3591,(R (R (R Z7171 u64 64) u111 111) u128 128),(R u1 Z12 1)⟩,⟨Z956,(R Z4490 u102 102),Z956,Z956⟩,⟨(R u4 Z1827 4),Z5284,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2704,Z5978,Z2704,Z2704⟩⟩,⟨⟨(R u1 Z181 1),Z3795,(R Z7461 u80 80),(R u1 Z181 1)⟩,⟨Z1158,(R (R (R Z4922 u15 15) u27 27) u91 91),Z1158,Z1158⟩,⟨Z2044,Z5415,Z2044,Z2044⟩,⟨(R u117 Z2843 117),(R Z6642 u111 111),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4106 u15 15),(R (R (R Z7731 u64 64) u111 111) u128 128),(R u65 Z422 65)⟩,⟨Z1329,(R Z5041 u15 15),Z1329,Z1329⟩,⟨Z2242,(R Z5530 u102 102),Z2242,Z2242⟩,⟨(R u121 Z2979 121),Z6844,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u14 Z660 14),Z4294,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1568,(R Z5162 u86 86),Z1568,Z1568⟩,⟨(R (R (R Z2503 u80 80) u111 111) u128 128),Z5724,(R (R (R Z2503 u80 80) u111 111) u128 128),(R (R (R Z2503 u80 80) u111 111) u128 128)⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R Z7021 u64 64) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3651,(R (R Z7289 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u4 Z990 4),Z4600,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1863 68),(R (R Z5318 u27 27) u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2726 53),Z6126,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u14 Z248 14),Z3833,Z7503,(R u14 Z248 14)⟩,⟨Z1192,(R Z4946 u15 15),Z1192,Z1192⟩,⟨(R Z2078 u102 102),(R (R (R Z5448 u27 27) u91 91) u102 102),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z2895,Z6725,Z2895,Z2895⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z4133 u86 86),(R (R Z7762 u64 64) u128 128),(R (R Z514 u15 15) u27 27)⟩,⟨(R Z1420 u32 32),(R Z5062 u86 86),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2290 u106 106),Z5571,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3050 u91 91),(R (R Z6868 u64 64) u128 128),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u14 Z678 14),(R (R (R Z4323 u27 27) u91 91) u102 102),(R u14 Z678 14),(R u14 Z678 14)⟩,⟨(R u96 Z1643 96),(R Z5192 u86 86),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2585,Z5798,Z2585,Z2585⟩,⟨Z3385,(R Z7071 u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3710,Z7373,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1041 53),Z4689,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1945,(R Z5356 u102 102),Z1945,Z1945⟩,⟨(R u117 Z2751 117),(R Z6330 u80 80),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z323,Z3874,(R (R Z7596 u64 64) u128 128),Z323⟩,⟨(R u57 Z1244 57),(R (R (R Z4965 u15 15) u27 27) u91 91),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u42 Z2145 42),(R (R Z5476 u27 27) u91 91),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u57 Z2921 57),(R (R Z6747 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4177 u86 86),(R Z7800 u111 111),(R u4 Z557 4)⟩,⟨Z1470,(R (R (R Z5088 u27 27) u86 86) u91 91),Z1470,Z1470⟩,⟨Z2362,(R Z5660 u102 102),Z2362,Z2362⟩,⟨(R Z3101 u128 128),Z6910,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4348 u27 27) u91 91),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1712,(R (R Z5217 u27 27) u91 91),Z1712,Z1712⟩,⟨Z2639,Z5839,Z2639,Z2639⟩,⟨Z3475,Z7109,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3759,(R Z7429 u80 80),(R u68 Z160 68)⟩,⟨Z1098,Z4728,Z1098,Z1098⟩,⟨Z2004,Z5389,Z2004,Z2004⟩,⟨(R (R Z2805 u86 86) u102 102),Z6454,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4052 u15 15) u86 86),(R (R Z7666 u64 64) u128 128),(R u4 Z352 4)⟩,⟨Z1302,(R Z5003 u15 15),Z1302,Z1302⟩,⟨Z2210,(R (R Z5499 u27 27) u91 91),Z2210,Z2210⟩,⟨(R (R u121 Z2945 121) u125 125),(R (R (R Z6792 u64 64) u80 80) u128 128),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R (R Z625 u15 15) u45 45),Z4241,(R (R Z7836 u64 64) u128 128),(R (R Z625 u15 15) u45 45)⟩,⟨Z1505,(R Z5111 u86 86),Z1505,Z1505⟩,⟨Z2455,(R Z5695 u102 102),Z2455,Z2455⟩,⟨(R (R Z3205 u125 125) u128 128),Z6980,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨Z887,(R Z4373 u102 102),Z887,Z887⟩,⟨Z1789,(R Z5254 u102 102),Z1789,Z1789⟩,⟨Z2680,Z5861,Z2680,Z2680⟩,⟨Z3540,Z7141,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3596,(R (R (R Z7201 u64 64) u80 80) u128 128),(R u1 Z18 1)⟩,⟨(R Z968 u91 91),(R Z4501 u102 102),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1834 4),Z5298,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2709,Z6006,Z2709,Z2709⟩⟩,⟨⟨(R u65 Z206 65),Z3803,(R Z7470 u80 80),(R u65 Z206 65)⟩,⟨Z1165,(R Z4928 u15 15),Z1165,Z1165⟩,⟨Z2052,(R (R Z5420 u27 27) u91 91),Z2052,Z2052⟩,⟨(R u117 Z2847 117),Z6682,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4113 u15 15),Z7739,(R u65 Z430 65)⟩,⟨Z1334,(R Z5046 u15 15),Z1334,Z1334⟩,⟨(R u42 Z2254 42),Z5538,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u57 Z3000 57),Z6849,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u14 Z664 14),Z4302,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u96 Z1582 96),(R Z5176 u86 86),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5736,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3331,(R (R Z7036 u64 64) u128 128),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z35,Z3675,(R Z7302 u80 80),Z35⟩,⟨(R u68 Z1006 68),Z4612,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1877 53),(R (R Z5323 u27 27) u91 91),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2732 53),(R (R Z6165 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R (R (R Z280 u78 78) u86 86) u102 102),Z3840,(R (R Z7530 u64 64) u128 128),(R (R (R Z280 u78 78) u86 86) u102 102)⟩,⟨(R Z1207 u32 32),(R Z4950 u15 15),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2082 u102 102),(R (R (R Z5452 u27 27) u91 91) u102 102),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z2904,Z6732,Z2904,Z2904⟩⟩,⟨⟨Z526,(R (R Z4143 u86 86) u102 102),(R (R (R Z7767 u64 64) u111 111) u128 128),Z526⟩,⟨Z1435,(R Z5071 u86 86),Z1435,Z1435⟩,⟨(R Z2294 u106 106),Z5575,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R Z3074 u64 64),(R (R Z6877 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z748,(R (R Z4327 u27 27) u91 91),Z748,Z748⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),Z5197,(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩,⟨Z2602,Z5804,Z2602,Z2602⟩,⟨Z3425,(R Z7076 u80 80),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3716,(R (R Z7391 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1065 117),Z4694,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1950,(R Z5361 u102 102),Z1950,Z1950⟩,⟨(R u53 Z2755 53),(R (R (R Z6346 u64 64) u80 80) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z330,Z3878,(R (R Z7604 u64 64) u128 128),Z330⟩,⟨(R u121 Z1270 121),(R Z4975 u15 15),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u42 Z2154 42),(R (R Z5480 u27 27) u91 91),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u57 Z2928 57),Z6769,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4186 u86 86),(R (R Z7807 u64 64) u128 128),(R u4 Z564 4)⟩,⟨Z1474,(R (R (R Z5095 u27 27) u86 86) u91 91),Z1474,Z1474⟩,⟨(R u42 (R u14 Z2366 14) 42),(R Z5674 u102 102),(R u42 (R u14 Z2366 14) 42),(R u42 (R u14 Z2366 14) 42)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6940 u80 80),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4355 u27 27) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1735,(R (R Z5221 u27 27) u91 91),Z1735,Z1735⟩,⟨Z2660,Z5844,Z2660,Z2660⟩,⟨Z3496,Z7123,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3763,(R (R (R Z7443 u64 64) u80 80) u128 128),(R u68 Z164 68)⟩,⟨Z1102,(R (R Z4905 u15 15) u86 86),Z1102,Z1102⟩,⟨Z2016,Z5401,Z2016,Z2016⟩,⟨(R u53 Z2809 53),Z6514,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4061 u15 15) u27 27) u91 91),(R (R Z7684 u64 64) u128 128),(R u68 Z367 68)⟩,⟨Z1313,(R Z5009 u15 15),Z1313,Z1313⟩,⟨Z2219,(R (R Z5503 u27 27) u91 91),Z2219,Z2219⟩,⟨(R u57 (R u42 Z2949 42) 57),(R (R Z6805 u64 64) u128 128),(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨(R u109 Z640 109),(R (R Z4253 u27 27) u91 91),(R (R Z7845 u64 64) u128 128),(R u109 Z640 109)⟩,⟨Z1509,(R (R Z5127 u86 86) u102 102),Z1509,Z1509⟩,⟨Z2461,(R Z5700 u102 102),Z2461,Z2461⟩,⟨(R Z3209 u125 125),(R (R Z6991 u64 64) u128 128),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨Z905,Z4398,Z905,Z905⟩,⟨Z1802,Z5261,Z1802,Z1802⟩,⟨Z2690,Z5866,Z2690,Z2690⟩,⟨Z3550,Z7148,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,Z7243,(R u65 Z23 65)⟩,⟨(R u4 Z976 4),Z4520,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1848 68),Z5305,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2715,(R (R Z6026 u64 64) u128 128),Z2715,Z2715⟩⟩,⟨⟨(R u65 Z213 65),Z3823,(R (R (R Z7478 u64 64) u80 80) u128 128),(R u65 Z213 65)⟩,⟨Z1177,(R Z4934 u15 15),Z1177,Z1177⟩,⟨Z2061,(R (R Z5426 u27 27) u91 91),Z2061,Z2061⟩,⟨Z2878,(R (R Z6697 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u42 (R u14 Z453 14) 42),(R Z4119 u15 15),(R (R Z7747 u64 64) u128 128),(R u42 (R u14 Z453 14) 42)⟩,⟨Z1338,(R Z5051 u15 15),Z1338,Z1338⟩,⟨Z2273,Z5552,Z2273,Z2273⟩,⟨(R u57 Z3011 57),Z6854,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u14 Z668 14),Z4310,(R u14 Z668 14),(R u14 Z668 14)⟩,⟨(R u96 Z1589 96),(R Z5184 u86 86),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5745,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3351,(R (R Z7052 u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3682,Z7310,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1013 68),Z4660,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1913 117),Z5329,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2738 117),(R Z6222 u111 111),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z304,Z3859,(R (R Z7545 u64 64) u128 128),Z304⟩,⟨(R u96 Z1216 96),(R (R (R Z4955 u15 15) u27 27) u91 91),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u57 (R u42 Z2093 42) 57),(R (R Z5458 u27 27) u91 91),(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R Z2909 u128 128),Z6738,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4161 u86 86),(R (R Z7775 u64 64) u128 128),(R Z543 u91 91)⟩,⟨(R Z1444 u91 91),(R (R Z5076 u86 86) u102 102),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),Z5583,(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,⟨Z3086,(R (R Z6883 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨(R (R Z755 u80 80) u111 111),(R (R Z4335 u27 27) u91 91),(R (R Z755 u80 80) u111 111),(R (R Z755 u80 80) u111 111)⟩,⟨(R u1 Z1663 1),Z5204,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2609,Z5809,Z2609,Z2609⟩,⟨Z3441,(R (R (R Z7081 u64 64) u80 80) u128 128),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3727,(R (R Z7397 u64 64) u128 128),(R u4 Z147 4)⟩,⟨Z1077,Z4705,Z1077,Z1077⟩,⟨Z1982,Z5369,Z1982,Z1982⟩,⟨(R u53 Z2759 53),Z6370,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3882,(R (R (R Z7631 u64 64) u111 111) u128 128),(R u4 Z335 4)⟩,⟨(R Z1282 u91 91),(R (R Z4991 u15 15) u102 102),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u42 Z2159 42),(R (R Z5491 u27 27) u91 91),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u121 Z2933 121),(R (R Z6778 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4193 u27 27) u91 91),(R (R (R Z7816 u64 64) u111 111) u128 128),(R u68 Z581 68)⟩,⟨Z1485,(R (R (R Z5099 u27 27) u86 86) u91 91),Z1485,Z1485⟩,⟨(R (R (R Z2400 u78 78) u102 102) u106 106),(R Z5679 u102 102),(R (R (R Z2400 u78 78) u102 102) u106 106),(R (R (R Z2400 u78 78) u102 102) u106 106)⟩,⟨(R Z3179 u64 64),(R (R (R Z6945 u64 64) u80 80) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z859,(R (R Z4361 u27 27) u91 91),Z859,Z859⟩,⟨(R (R Z1763 u102 102) u106 106),Z5229,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2665,Z5851,Z2665,Z2665⟩,⟨Z3505,Z7131,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3780,(R (R (R Z7452 u64 64) u80 80) u128 128),(R u68 Z168 68)⟩,⟨Z1135,(R (R Z4910 u15 15) u86 86),Z1135,Z1135⟩,⟨(R Z2027 u111 111),Z5405,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u53 Z2819 53),Z6546,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z384 u80 80),(R Z4066 u15 15),Z7697,(R Z384 u80 80)⟩,⟨Z1317,(R Z5023 u15 15),Z1317,Z1317⟩,⟨Z2230,(R (R Z5507 u27 27) u91 91),Z2230,Z2230⟩,⟨(R u57 Z2953 57),Z6823,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4265 u102 102),(R (R (R Z7850 u64 64) u111 111) u128 128),(R Z646 u78 78)⟩,⟨(R u14 Z1519 14),(R (R Z5134 u86 86) u102 102),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2469,(R Z5704 u102 102),Z2469,Z2469⟩,⟨(R Z3232 u64 64),Z6999,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z915 u86 86),Z4413,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1813,Z5265,Z1813,Z1813⟩,⟨Z2694,Z5871,Z2694,Z2694⟩,⟨Z3568,Z7154,Z3568,Z3568⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3585,(R (R Z7166 u64 64) u128 128),(R u1 Z5 1)⟩,⟨(R Z942 u27 27),(R Z4477 u102 102),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1818,Z5281,Z1818,Z1818⟩,⟨Z2700,Z5966,Z2700,Z2700⟩⟩,⟨⟨(R u68 Z173 68),Z3787,(R (R Z7458 u80 80) u111 111),(R u68 Z173 68)⟩,⟨Z1153,(R (R Z4919 u15 15) u86 86),Z1153,Z1153⟩,⟨Z2033,Z5411,Z2033,Z2033⟩,⟨(R u117 Z2834 117),(R (R Z6598 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4101 u15 15),(R (R Z7722 u64 64) u128 128),(R u65 Z415 65)⟩,⟨Z1326,(R Z5028 u15 15),Z1326,Z1326⟩,⟨Z2239,(R Z5526 u102 102),Z2239,Z2239⟩,⟨(R u121 Z2974 121),(R (R Z6838 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u14 Z657 14),Z4289,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u96 Z1539 96),(R Z5158 u86 86),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2491,Z5721,Z2491,Z2491⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),Z7010,(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3642,(R (R Z7264 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u4 Z986 4),Z4552,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1859 68),(R (R Z5313 u27 27) u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2722 53),Z6106,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u14 Z237 14),Z3830,(R (R (R Z7488 u64 64) u80 80) u128 128),(R u14 Z237 14)⟩,⟨Z1182,(R (R Z4940 u15 15) u102 102),Z1182,Z1182⟩,⟨Z2073,(R (R (R Z5443 u27 27) u91 91) u102 102),Z2073,Z2073⟩,⟨(R Z2885 u64 64),Z6718,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R (R Z4129 u27 27) u86 86) u91 91),(R (R Z7758 u64 64) u128 128),(R (R Z491 u78 78) u106 106)⟩,⟨Z1410,(R Z5057 u86 86),Z1410,Z1410⟩,⟨Z2285,Z5566,Z2285,Z2285⟩,⟨(R u121 Z3036 121),(R (R Z6862 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u14 Z675 14),(R (R Z4316 u27 27) u91 91),(R u14 Z675 14),(R u14 Z675 14)⟩,⟨(R u96 Z1633 96),(R Z5189 u86 86),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2581,Z5750,Z2581,Z2581⟩,⟨Z3359,(R Z7065 u111 111),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3696,(R Z7359 u111 111),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1027 53),Z4681,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1933,Z5338,Z1933,Z1933⟩,⟨(R u117 Z2745 117),(R Z6310 u80 80),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z317,Z3866,(R (R Z7577 u64 64) u128 128),Z317⟩,⟨(R Z1231 u86 86),(R (R (R Z4962 u15 15) u27 27) u91 91),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R Z5463 u27 27) u91 91),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z2917 57),Z6743,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4171 u86 86),(R (R (R Z7795 u64 64) u111 111) u128 128),(R u4 Z551 4)⟩,⟨Z1458,(R Z5085 u86 86),Z1458,Z1458⟩,⟨(R u42 Z2359 42),(R Z5657 u102 102),(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨Z3098,Z6899,Z3098,Z3098⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4345 u27 27) u91 91),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u65 Z1698 65),(R (R Z5213 u27 27) u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2634,Z5815,Z2634,Z2634⟩,⟨Z3469,Z7095,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3756,(R (R (R Z7422 u64 64) u80 80) u128 128),(R u4 Z154 4)⟩,⟨Z1090,Z4721,Z1090,Z1090⟩,⟨Z1998,Z5386,Z1998,Z1998⟩,⟨(R u117 Z2780 117),Z6430,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z3903 u86 86),Z7652,(R u4 Z346 4)⟩,⟨Z1296,(R (R Z4999 u15 15) u102 102),Z1296,Z1296⟩,⟨Z2196,(R (R Z5496 u27 27) u91 91),Z2196,Z2196⟩,⟨(R u121 Z2942 121),(R Z6788 u80 80),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z599,Z4233,(R (R (R Z7831 u64 64) u111 111) u128 128),Z599⟩,⟨(R Z1498 u125 125),(R Z5106 u86 86),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2423 u15 15) u45 45),(R Z5692 u102 102),(R (R Z2423 u15 15) u45 45),(R (R Z2423 u15 15) u45 45)⟩,⟨(R Z3184 u64 64),Z6969,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z879,(R (R Z4366 u27 27) u91 91),Z879,Z879⟩,⟨Z1782,(R Z5249 u102 102),Z1782,Z1782⟩,⟨Z2673,Z5858,Z2673,Z2673⟩,⟨Z3531,Z7137,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3593,(R (R Z7172 u64 64) u128 128),(R u1 Z13 1)⟩,⟨(R Z964 u91 91),(R Z4493 u102 102),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1828 4),Z5292,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2705,Z5990,Z2705,Z2705⟩⟩,⟨⟨(R u1 Z182 1),Z3799,(R Z7462 u80 80),(R u1 Z182 1)⟩,⟨Z1160,(R Z4923 u15 15),Z1160,Z1160⟩,⟨Z2045,Z5416,Z2045,Z2045⟩,⟨(R u117 Z2844 117),(R (R Z6650 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4108 u15 15),(R (R Z7732 u64 64) u128 128),(R u65 Z424 65)⟩,⟨Z1330,(R Z5042 u15 15),Z1330,Z1330⟩,⟨(R u42 Z2243 42),(R Z5531 u102 102),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u121 Z2981 121),(R Z6845 u111 111),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u14 Z661 14),Z4297,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),(R Z5163 u86 86),(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,⟨(R (R (R Z2504 u80 80) u111 111) u128 128),Z5732,(R (R (R Z2504 u80 80) u111 111) u128 128),(R (R (R Z2504 u80 80) u111 111) u128 128)⟩,⟨(R (R Z3263 u111 111) u125 125),(R (R Z7026 u64 64) u128 128),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3671,(R (R (R Z7291 u64 64) u111 111) u128 128),(R u65 Z32 65)⟩,⟨(R u68 Z999 68),Z4601,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1864 68),(R (R Z5320 u27 27) u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2728 53),Z6130,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z251,Z3835,(R (R Z7511 u64 64) u128 128),Z251⟩,⟨Z1195,(R Z4947 u15 15),Z1195,Z1195⟩,⟨(R Z2079 u102 102),(R (R (R Z5449 u27 27) u91 91) u102 102),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z2897,Z6726,Z2897,Z2897⟩⟩,⟨⟨(R Z515 u15 15),(R Z4134 u86 86),(R Z7763 u111 111),(R Z515 u15 15)⟩,⟨(R u96 Z1431 96),(R Z5064 u86 86),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2291 u106 106),Z5572,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3052,Z6870,Z3052,Z3052⟩⟩,⟨⟨Z742,(R (R (R Z4324 u27 27) u91 91) u102 102),Z742,Z742⟩,⟨(R u96 (R Z1653 u80 80) 96),(R (R Z5193 u27 27) u91 91),(R u96 (R Z1653 u80 80) 96),(R u96 (R Z1653 u80 80) 96)⟩,⟨Z2597,Z5800,Z2597,Z2597⟩,⟨Z3386,(R Z7072 u80 80),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3712,(R (R Z7376 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1044,Z4690,Z1044,Z1044⟩,⟨Z1946,(R Z5357 u102 102),Z1946,Z1946⟩,⟨(R (R u117 Z2752 117) u125 125),(R (R Z6337 u80 80) u111 111),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨Z327,Z3875,Z7597,Z327⟩,⟨(R u57 Z1253 57),(R (R Z4967 u15 15) u102 102),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u42 Z2147 42),(R (R Z5477 u27 27) u91 91),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u57 Z2922 57),Z6760,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4178 u86 86),(R (R Z7802 u64 64) u128 128),(R u4 Z560 4)⟩,⟨Z1471,(R (R (R (R Z5090 u27 27) u86 86) u91 91) u102 102),Z1471,Z1471⟩,⟨(R u14 Z2363 14),(R Z5661 u102 102),(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨Z3102,(R (R Z6916 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4350 u27 27) u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u42 Z1723 42),(R (R Z5218 u27 27) u91 91),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2649,Z5841,Z2649,Z2649⟩,⟨Z3488,Z7111,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3760,(R (R (R Z7433 u64 64) u80 80) u128 128),(R u68 Z161 68)⟩,⟨Z1099,Z4730,Z1099,Z1099⟩,⟨Z2007,Z5397,Z2007,Z2007⟩,⟨Z2806,Z6470,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z353 4),(R Z4054 u15 15),(R (R Z7672 u64 64) u128 128),(R u4 Z353 4)⟩,⟨Z1305,(R Z5005 u15 15),Z1305,Z1305⟩,⟨Z2212,(R (R Z5500 u27 27) u91 91),Z2212,Z2212⟩,⟨Z2946,Z6796,Z2946,Z2946⟩⟩,⟨⟨Z637,Z4242,(R (R Z7839 u64 64) u128 128),Z637⟩,⟨(R u14 Z1506 14),(R Z5112 u86 86),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2456,(R Z5696 u102 102),Z2456,Z2456⟩,⟨(R (R Z3206 u125 125) u128 128),(R (R Z6981 u64 64) u128 128),(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨Z888,(R Z4374 u102 102),Z888,Z888⟩,⟨Z1790,(R Z5255 u102 102),Z1790,Z1790⟩,⟨Z2681,Z5862,Z2681,Z2681⟩,⟨Z3545,(R Z7142 u111 111),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3606,Z7220,(R u65 Z20 65)⟩,⟨(R Z969 u91 91),(R Z4502 u102 102),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1836 4),Z5301,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2710,(R Z6018 u111 111),Z2710,Z2710⟩⟩,⟨⟨(R u65 Z207 65),Z3806,(R (R Z7471 u80 80) u111 111),(R u65 Z207 65)⟩,⟨Z1166,(R Z4930 u15 15),Z1166,Z1166⟩,⟨Z2053,(R (R Z5422 u27 27) u91 91),Z2053,Z2053⟩,⟨(R u117 Z2848 117),(R (R Z6685 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4115 u15 15),(R (R Z7740 u64 64) u128 128),(R u65 Z431 65)⟩,⟨Z1335,(R Z5048 u15 15),Z1335,Z1335⟩,⟨(R u42 Z2256 42),Z5539,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u57 Z3001 57),Z6850,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u14 Z665 14),Z4303,(R u14 Z665 14),(R u14 Z665 14)⟩,⟨(R u96 Z1583 96),(R Z5177 u86 86),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5738,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3333,(R Z7038 u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3677,(R Z7303 u80 80),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1008 68),Z4620,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1881 53),(R (R Z5325 u27 27) u91 91),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2735 53),(R (R Z6166 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z281,Z3841,Z7531,Z281⟩,⟨(R Z1208 u32 32),(R Z4951 u15 15),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2083,(R (R (R Z5453 u27 27) u91 91) u102 102),Z2083,Z2083⟩,⟨(R Z2906 u128 128),(R Z6733 u80 80),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z532,(R (R Z4144 u86 86) u102 102),(R (R Z7768 u64 64) u128 128),Z532⟩,⟨Z1436,(R Z5072 u86 86),Z1436,Z1436⟩,⟨(R u109 Z2328 109),Z5576,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3075 u64 64),(R Z6878 u111 111),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z752 u80 80),(R (R Z4328 u27 27) u91 91),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),Z5199,(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨Z2606,Z5806,Z2606,Z2606⟩,⟨Z3427,(R Z7077 u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3718,(R Z7392 u111 111),(R u4 Z144 4)⟩,⟨(R u117 Z1067 117),Z4697,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1977,(R Z5362 u102 102),Z1977,Z1977⟩,⟨(R u53 Z2756 53),Z6350,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z332,Z3879,(R (R Z7622 u64 64) u128 128),Z332⟩,⟨(R u121 Z1271 121),(R Z4976 u15 15),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u42 Z2156 42),(R (R Z5488 u27 27) u91 91),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u57 Z2929 57),Z6774,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4187 u86 86),(R (R Z7811 u64 64) u128 128),(R u4 Z566 4)⟩,⟨Z1476,(R (R (R Z5096 u27 27) u86 86) u91 91),Z1476,Z1476⟩,⟨(R u42 (R u14 Z2367 14) 42),(R Z5676 u102 102),(R u42 (R u14 Z2367 14) 42),(R u42 (R u14 Z2367 14) 42)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6941 u80 80),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4358 u27 27) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5224,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2661,Z5846,Z2661,Z2661⟩,⟨Z3498,(R (R Z7127 u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3775,(R Z7444 u80 80),(R u68 Z165 68)⟩,⟨Z1129,(R (R (R (R Z4906 u15 15) u27 27) u86 86) u91 91),Z1129,Z1129⟩,⟨Z2022,Z5402,Z2022,Z2022⟩,⟨(R u53 Z2810 53),(R (R Z6530 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4062 u15 15) u27 27) u91 91),(R (R (R Z7686 u64 64) u111 111) u128 128),(R u68 Z372 68)⟩,⟨Z1314,(R Z5010 u15 15),Z1314,Z1314⟩,⟨Z2223,(R (R Z5504 u27 27) u91 91),Z2223,Z2223⟩,⟨(R u57 Z2950 57),Z6809,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u109 Z641 109),(R (R Z4254 u27 27) u91 91),(R Z7846 u111 111),(R u109 Z641 109)⟩,⟨(R u14 Z1510 14),(R (R Z5129 u86 86) u102 102),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2463,(R Z5701 u102 102),Z2463,Z2463⟩,⟨Z3211,Z6994,Z3211,Z3211⟩⟩,⟨⟨(R Z911 u86 86),Z4406,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1803,Z5262,Z1803,Z1803⟩,⟨Z2691,Z5867,Z2691,Z2691⟩,⟨Z3563,Z7150,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3620,(R (R Z7247 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u4 Z978 4),Z4529,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1851 68),Z5306,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2716,Z6062,Z2716,Z2716⟩⟩,⟨⟨(R u65 Z214 65),Z3826,(R (R (R Z7482 u64 64) u80 80) u128 128),(R u65 Z214 65)⟩,⟨Z1178,(R Z4935 u15 15),Z1178,Z1178⟩,⟨Z2062,(R (R Z5427 u27 27) u91 91),Z2062,Z2062⟩,⟨(R Z2880 u64 64),(R Z6702 u111 111),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u42 (R u14 Z459 14) 42),(R Z4120 u15 15),Z7748,(R u42 (R u14 Z459 14) 42)⟩,⟨Z1339,(R Z5052 u15 15),Z1339,Z1339⟩,⟨Z2274,Z5553,Z2274,Z2274⟩,⟨(R u57 Z3013 57),(R (R Z6855 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u14 Z669 14),Z4312,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1593,(R Z5185 u86 86),Z1593,Z1593⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5746,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3352,(R Z7053 u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3684,(R (R Z7319 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1015 68),Z4665,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5331,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u117 Z2740 117),(R Z6234 u80 80),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z306 u15 15),Z3860,Z7553,(R Z306 u15 15)⟩,⟨(R u96 Z1217 96),(R (R (R Z4957 u15 15) u27 27) u91 91),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R (R Z5459 u27 27) u91 91),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R Z2910 u128 128),Z6739,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4164 u86 86),(R Z7779 u111 111),(R Z544 u91 91)⟩,⟨Z1447,(R Z5077 u86 86),Z1447,Z1447⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),Z5584,(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,⟨Z3087,(R Z6886 u80 80),Z3087,Z3087⟩⟩,⟨⟨(R (R Z756 u80 80) u111 111),(R (R Z4341 u27 27) u91 91),(R (R Z756 u80 80) u111 111),(R (R Z756 u80 80) u111 111)⟩,⟨(R u1 Z1666 1),Z5206,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2610,Z5810,Z2610,Z2610⟩,⟨Z3454,Z7085,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3729,(R Z7401 u80 80),(R u4 Z148 4)⟩,⟨Z1081,Z4708,Z1081,Z1081⟩,⟨Z1984,Z5370,Z1984,Z1984⟩,⟨(R u53 Z2760 53),Z6394,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3883,(R (R Z7632 u64 64) u128 128),(R u4 Z339 4)⟩,⟨Z1288,(R (R Z4993 u15 15) u102 102),Z1288,Z1288⟩,⟨(R u42 Z2161 42),(R (R Z5492 u27 27) u91 91),(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨(R u121 Z2934 121),(R Z6781 u80 80),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4194 u27 27) u91 91),(R (R Z7817 u64 64) u128 128),(R u68 Z586 68)⟩,⟨Z1487,(R (R (R Z5100 u27 27) u86 86) u91 91),Z1487,Z1487⟩,⟨Z2406,(R Z5687 u102 102),Z2406,Z2406⟩,⟨(R Z3180 u64 64),Z6950,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z864,(R (R Z4362 u27 27) u91 91),Z864,Z864⟩,⟨(R (R Z1764 u102 102) u106 106),Z5231,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2666,Z5852,Z2666,Z2666⟩,⟨Z3517,Z7132,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3782,(R Z7453 u80 80),(R u68 Z169 68)⟩,⟨Z1137,(R (R Z4912 u15 15) u86 86),Z1137,Z1137⟩,⟨(R Z2028 u111 111),Z5407,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u53 Z2820 53),Z6549,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z387,(R Z4080 u15 15),Z7703,Z387⟩,⟨Z1319,(R Z5024 u15 15),Z1319,Z1319⟩,⟨Z2235,(R (R Z5508 u27 27) u91 91),Z2235,Z2235⟩,⟨(R u57 (R u42 Z2954 42) 57),(R (R Z6828 u64 64) u128 128),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R u14 Z653 14),(R Z4266 u102 102),(R (R Z7851 u64 64) u128 128),(R u14 Z653 14)⟩,⟨(R u14 Z1520 14),(R (R Z5135 u86 86) u102 102),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2472,(R Z5705 u102 102),Z2472,Z2472⟩,⟨(R Z3233 u64 64),(R (R Z7000 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z916 u86 86),Z4414,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1814,Z5266,Z1814,Z1814⟩,⟨Z2696,Z5872,Z2696,Z2696⟩,⟨Z3569,(R Z7155 u111 111),Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3586,(R Z7167 u111 111),(R u1 Z7 1)⟩,⟨Z944,(R Z4488 u102 102),Z944,Z944⟩,⟨(R u4 Z1822 4),Z5282,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2701,(R Z5970 u80 80),Z2701,Z2701⟩⟩,⟨⟨(R u68 Z174 68),Z3789,(R Z7459 u80 80),(R u68 Z174 68)⟩,⟨Z1155,(R (R Z4920 u15 15) u86 86),Z1155,Z1155⟩,⟨Z2038,Z5413,Z2038,Z2038⟩,⟨(R u117 Z2835 117),(R (R Z6626 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4103 u15 15),(R (R Z7726 u64 64) u128 128),(R u65 Z418 65)⟩,⟨Z1327,(R Z5038 u15 15),Z1327,Z1327⟩,⟨(R Z2240 u111 111),(R Z5528 u102 102),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u121 Z2976 121),Z6839,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u14 Z658 14),Z4290,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R (R Z1551 u78 78) u86 86),(R Z5160 u86 86),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨(R (R Z2501 u111 111) u128 128),Z5722,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7013 u111 111),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3645,(R (R Z7271 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u4 Z987 4),Z4596,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1860 68),(R (R (R Z5315 u27 27) u91 91) u102 102),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2724 53),(R Z6110 u80 80),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u14 Z242 14),Z3831,Z7492,(R u14 Z242 14)⟩,⟨Z1186,(R Z4941 u15 15),Z1186,Z1186⟩,⟨Z2076,(R (R (R Z5445 u27 27) u91 91) u102 102),Z2076,Z2076⟩,⟨Z2891,Z6719,Z2891,Z2891⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R (R Z4130 u27 27) u86 86) u91 91),Z7759,(R (R Z492 u78 78) u106 106)⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R (R Z5058 u27 27) u86 86) u91 91),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2287,Z5568,Z2287,Z2287⟩,⟨(R u121 Z3037 121),Z6865,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u14 Z676 14),(R (R (R Z4321 u27 27) u91 91) u102 102),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R u96 Z1634 96),(R Z5190 u86 86),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2582,Z5751,Z2582,Z2582⟩,⟨Z3375,(R (R Z7067 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3707,(R (R Z7361 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1032 53),Z4682,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1937,Z5339,Z1937,Z1937⟩,⟨(R u117 Z2747 117),(R Z6321 u80 80),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z321,Z3868,(R (R Z7587 u64 64) u128 128),Z321⟩,⟨Z1235,(R (R (R Z4963 u15 15) u27 27) u91 91),Z1235,Z1235⟩,⟨(R u42 Z2138 42),(R (R Z5474 u27 27) u91 91),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u57 Z2918 57),Z6744,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4173 u86 86),(R (R Z7796 u64 64) u128 128),(R u4 Z554 4)⟩,⟨Z1459,(R Z5086 u86 86),Z1459,Z1459⟩,⟨(R u42 Z2360 42),(R Z5658 u102 102),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R Z3099 u128 128),(R (R Z6900 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4346 u27 27) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1700 65),(R (R Z5215 u27 27) u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2635,Z5816,Z2635,Z2635⟩,⟨Z3471,Z7098,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3757,(R Z7426 u80 80),(R u4 Z158 4)⟩,⟨Z1093,Z4725,Z1093,Z1093⟩,⟨Z2000,Z5387,Z2000,Z2000⟩,⟨(R u117 Z2781 117),Z6442,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z3915 u27 27) u91 91),(R (R Z7659 u64 64) u128 128),(R u4 Z347 4)⟩,⟨Z1299,(R (R Z5000 u15 15) u102 102),Z1299,Z1299⟩,⟨Z2198,(R (R Z5497 u27 27) u91 91),Z2198,Z2198⟩,⟨(R u121 Z2943 121),(R Z6789 u80 80),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u14 Z605 14),Z4234,(R (R Z7832 u64 64) u128 128),(R u14 Z605 14)⟩,⟨(R Z1499 u125 125),(R Z5108 u86 86),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2424 u15 15) u45 45),(R Z5693 u102 102),(R (R Z2424 u15 15) u45 45),(R (R Z2424 u15 15) u45 45)⟩,⟨Z3203,(R (R Z6970 u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨Z882,(R (R Z4367 u27 27) u91 91),Z882,Z882⟩,⟨Z1787,(R Z5251 u102 102),Z1787,Z1787⟩,⟨Z2677,Z5859,Z2677,Z2677⟩,⟨Z3533,Z7138,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3594,(R Z7191 u80 80),(R u1 Z14 1)⟩,⟨Z966,(R Z4497 u102 102),Z966,Z966⟩,⟨(R u4 Z1831 4),Z5294,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2706,Z5994,Z2706,Z2706⟩⟩,⟨⟨(R u1 Z186 1),Z3800,(R (R (R Z7467 u64 64) u80 80) u128 128),(R u1 Z186 1)⟩,⟨Z1161,(R (R Z4925 u15 15) u102 102),Z1161,Z1161⟩,⟨Z2046,Z5417,Z2046,Z2046⟩,⟨(R u117 Z2845 117),(R (R Z6670 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4109 u15 15),Z7735,(R u65 Z427 65)⟩,⟨Z1331,(R Z5044 u15 15),Z1331,Z1331⟩,⟨(R u42 Z2245 42),Z5535,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R Z2998 u106 106),(R (R Z6847 u64 64) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u14 Z662 14),Z4298,(R u14 Z662 14),(R u14 Z662 14)⟩,⟨(R (R (R Z1578 u15 15) u27 27) u32 32),(R Z5164 u86 86),(R (R (R Z1578 u15 15) u27 27) u32 32),(R (R (R Z1578 u15 15) u27 27) u32 32)⟩,⟨(R (R (R Z2505 u80 80) u111 111) u128 128),Z5734,(R (R (R Z2505 u80 80) u111 111) u128 128),(R (R (R Z2505 u80 80) u111 111) u128 128)⟩,⟨Z3317,(R (R Z7030 u64 64) u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3672,(R (R Z7292 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u68 Z1002 68),Z4604,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1871,(R (R Z5321 u27 27) u91 91),Z1871,Z1871⟩,⟨(R u53 Z2729 53),Z6145,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3837,(R (R Z7521 u64 64) u128 128),(R (R Z275 u78 78) u86 86)⟩,⟨Z1198,(R Z4948 u15 15),Z1198,Z1198⟩,⟨(R Z2080 u102 102),(R (R (R Z5450 u27 27) u91 91) u102 102),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2898,(R Z6728 u111 111),Z2898,Z2898⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R (R Z4141 u86 86) u102 102),(R (R Z7765 u64 64) u128 128),(R (R Z518 u15 15) u27 27)⟩,⟨(R u96 Z1432 96),(R Z5066 u86 86),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R Z2292 u106 106),Z5573,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3072,(R Z6871 u111 111),Z3072,Z3072⟩⟩,⟨⟨Z743,(R (R Z4325 u27 27) u91 91),Z743,Z743⟩,⟨(R (R u96 Z1654 96) u128 128),Z5194,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2598,Z5801,Z2598,Z2598⟩,⟨Z3390,(R Z7073 u80 80),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3713,(R Z7380 u111 111),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1062 117),Z4692,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1948,(R Z5359 u102 102),Z1948,Z1948⟩,⟨Z2753,(R (R Z6338 u80 80) u111 111),Z2753,Z2753⟩⟩,⟨⟨Z328,Z3876,Z7600,Z328⟩,⟨(R u57 Z1254 57),(R Z4968 u15 15),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u42 Z2149 42),(R (R Z5478 u27 27) u91 91),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u57 Z2926 57),(R (R Z6763 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4181 u86 86),Z7804,(R u4 Z561 4)⟩,⟨Z1472,(R (R (R Z5091 u27 27) u86 86) u91 91),Z1472,Z1472⟩,⟨(R u14 Z2364 14),(R Z5662 u102 102),(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨(R Z3103 u128 128),(R (R Z6931 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4353 u27 27) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u42 Z1726 42),(R (R Z5219 u27 27) u91 91),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2658,Z5842,Z2658,Z2658⟩,⟨Z3491,(R (R Z7117 u64 64) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3761,(R Z7435 u80 80),(R u68 Z162 68)⟩,⟨Z1100,Z4732,Z1100,Z1100⟩,⟨Z2009,Z5398,Z2009,Z2009⟩,⟨(R u53 Z2807 53),(R (R Z6490 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4056 u15 15),(R (R Z7677 u64 64) u128 128),(R u68 Z361 68)⟩,⟨Z1310,(R Z5006 u15 15),Z1310,Z1310⟩,⟨Z2213,(R (R Z5501 u27 27) u91 91),Z2213,Z2213⟩,⟨(R u57 Z2947 57),Z6797,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u109 Z638 109),Z4246,(R (R (R Z7841 u64 64) u111 111) u128 128),(R u109 Z638 109)⟩,⟨Z1507,(R Z5113 u86 86),Z1507,Z1507⟩,⟨Z2458,(R Z5697 u102 102),Z2458,Z2458⟩,⟨(R (R Z3207 u125 125) u128 128),Z6986,(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨Z892,Z4396,Z892,Z892⟩,⟨Z1796,(R Z5256 u102 102),Z1796,Z1796⟩,⟨Z2683,Z5864,Z2683,Z2683⟩,⟨Z3547,Z7143,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3609,(R (R Z7226 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z970,(R Z4505 u102 102),Z970,Z970⟩,⟨(R u4 Z1837 4),Z5302,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2713,Z6022,Z2713,Z2713⟩⟩,⟨⟨(R u65 Z208 65),Z3808,(R (R (R Z7473 u64 64) u80 80) u128 128),(R u65 Z208 65)⟩,⟨Z1169,(R Z4932 u15 15),Z1169,Z1169⟩,⟨Z2055,(R (R Z5424 u27 27) u91 91),Z2055,Z2055⟩,⟨Z2857,(R (R Z6686 u64 64) u128 128),Z2857,Z2857⟩⟩,⟨⟨Z440,(R Z4116 u15 15),Z7742,Z440⟩,⟨Z1336,(R Z5049 u15 15),Z1336,Z1336⟩,⟨(R u42 Z2258 42),Z5540,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u57 Z3002 57),Z6852,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u14 Z666 14),Z4306,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u96 Z1587 96),(R Z5179 u86 86),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5741,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3337,Z7042,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3679,(R (R Z7304 u80 80) u111 111),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1010 68),Z4651,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1909 117),(R (R Z5326 u27 27) u91 91),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2736 53),Z6206,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z302 u15 15),Z3854,Z7537,(R Z302 u15 15)⟩,⟨(R u96 Z1213 96),(R (R (R Z4952 u15 15) u27 27) u91 91),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R (R Z5455 u27 27) u91 91),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R Z2907 u128 128),Z6734,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4145 u86 86),Z7771,(R Z540 u91 91)⟩,⟨(R u96 Z1438 96),(R (R (R Z5073 u27 27) u86 86) u91 91),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u109 Z2330 109),Z5581,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3076,(R (R Z6880 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨(R (R Z753 u80 80) u111 111),(R (R Z4333 u27 27) u91 91),(R (R Z753 u80 80) u111 111),(R (R Z753 u80 80) u111 111)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z5201,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨Z2607,Z5807,Z2607,Z2607⟩,⟨Z3428,(R Z7078 u80 80),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3719,(R (R Z7394 u64 64) u128 128),(R u4 Z145 4)⟩,⟨(R u117 Z1069 117),Z4698,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1978,Z5366,Z1978,Z1978⟩,⟨(R u53 Z2757 53),Z6358,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z333,Z3880,(R (R Z7626 u64 64) u128 128),Z333⟩,⟨(R u121 Z1279 121),(R Z4977 u15 15),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u42 Z2157 42),(R (R Z5489 u27 27) u91 91),(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u121 Z2930 121),Z6775,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4188 u86 86),(R (R Z7814 u64 64) u128 128),(R u68 Z574 68)⟩,⟨Z1479,(R (R (R Z5097 u27 27) u86 86) u91 91),Z1479,Z1479⟩,⟨(R u14 Z2368 14),(R Z5677 u102 102),(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6942 u80 80),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4359 u27 27) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1761 u102 102),Z5226,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2662,Z5848,Z2662,Z2662⟩,⟨Z3501,Z7128,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3776,(R Z7449 u80 80),(R u68 Z166 68)⟩,⟨Z1130,(R (R Z4907 u15 15) u86 86),Z1130,Z1130⟩,⟨(R Z2024 u111 111),Z5403,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u53 Z2817 53),Z6538,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4063 u15 15) u27 27) u91 91),(R (R Z7687 u64 64) u128 128),(R u68 Z373 68)⟩,⟨Z1315,(R Z5011 u15 15),Z1315,Z1315⟩,⟨Z2224,(R (R Z5505 u27 27) u91 91),Z2224,Z2224⟩,⟨(R u57 Z2951 57),Z6819,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u109 Z644 109),Z4257,(R (R (R Z7847 u64 64) u111 111) u128 128),(R u109 Z644 109)⟩,⟨(R u14 Z1517 14),(R (R Z5131 u86 86) u102 102),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2465,(R Z5702 u102 102),Z2465,Z2465⟩,⟨Z3230,Z6995,Z3230,Z3230⟩⟩,⟨⟨(R Z913 u86 86),Z4409,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1805,Z5263,Z1805,Z1805⟩,⟨Z2692,Z5868,Z2692,Z2692⟩,⟨Z3564,(R (R Z7151 u64 64) u128 128),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,Z7251,(R u65 Z25 65)⟩,⟨(R u4 Z980 4),Z4533,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1853 68),Z5308,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2717,Z6074,Z2717,Z2717⟩⟩,⟨⟨(R u65 Z218 65),Z3827,(R (R Z7483 u80 80) u111 111),(R u65 Z218 65)⟩,⟨Z1179,(R Z4936 u15 15),Z1179,Z1179⟩,⟨Z2064,(R (R Z5428 u27 27) u91 91),Z2064,Z2064⟩,⟨(R Z2881 u64 64),(R (R (R Z6706 u64 64) u111 111) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4122 u86 86),(R Z7751 u111 111),(R Z487 u78 78)⟩,⟨Z1340,(R Z5053 u15 15),Z1340,Z1340⟩,⟨Z2275,Z5555,Z2275,Z2275⟩,⟨(R u121 Z3026 121),Z6857,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u14 Z670 14),(R (R Z4313 u27 27) u91 91),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z1595,(R Z5186 u86 86),Z1595,Z1595⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5747,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3353,Z7058,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3686,(R (R Z7342 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1016 68),Z4673,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5333,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u117 Z2741 117),(R (R Z6290 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z310,Z3861,(R (R Z7560 u64 64) u128 128),Z310⟩,⟨Z1218,(R (R (R Z4959 u15 15) u27 27) u91 91),Z1218,Z1218⟩,⟨(R u121 Z2123 121),(R (R Z5460 u27 27) u91 91),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2911 u128 128),Z6740,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4165 u86 86),(R (R Z7786 u64 64) u128 128),(R Z545 u91 91)⟩,⟨Z1448,(R Z5079 u86 86),Z1448,Z1448⟩,⟨(R (R u109 Z2346 109) u125 125),Z5585,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3088,Z6889,Z3088,Z3088⟩⟩,⟨⟨(R Z757 u111 111),(R (R Z4342 u27 27) u91 91),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u65 Z1689 65),(R (R Z5208 u27 27) u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2611,Z5811,Z2611,Z2611⟩,⟨Z3455,Z7086,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3750,(R Z7402 u80 80),(R u4 Z149 4)⟩,⟨Z1082,Z4713,Z1082,Z1082⟩,⟨Z1986,Z5371,Z1986,Z1986⟩,⟨(R u53 Z2761 53),(R (R Z6398 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3884,(R (R Z7642 u64 64) u128 128),(R u4 Z340 4)⟩,⟨Z1290,(R (R Z4995 u15 15) u102 102),Z1290,Z1290⟩,⟨(R u42 Z2162 42),(R (R Z5493 u27 27) u91 91),(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u121 Z2936 121),(R Z6783 u80 80),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4195 u27 27) u91 91),(R (R Z7822 u64 64) u128 128),(R u68 Z587 68)⟩,⟨(R Z1495 u125 125),(R (R (R Z5101 u27 27) u86 86) u91 91),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2407,(R Z5688 u102 102),Z2407,Z2407⟩,⟨(R Z3181 u64 64),Z6957,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z869,(R (R Z4363 u27 27) u91 91),Z869,Z869⟩,⟨Z1765,Z5233,Z1765,Z1765⟩,⟨Z2667,Z5853,Z2667,Z2667⟩,⟨Z3527,Z7133,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3783,(R Z7454 u80 80),(R u68 Z170 68)⟩,⟨Z1146,(R (R Z4915 u15 15) u86 86),Z1146,Z1146⟩,⟨(R Z2029 u111 111),Z5408,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u53 Z2821 53),Z6550,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4088 u15 15),(R (R Z7704 u64 64) u128 128),(R u1 Z389 1)⟩,⟨Z1320,(R Z5025 u15 15),Z1320,Z1320⟩,⟨(R Z2236 u111 111),(R Z5521 u102 102),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 Z2955 57),Z6830,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u14 Z654 14),Z4285,(R (R (R Z7852 u64 64) u111 111) u128 128),(R u14 Z654 14)⟩,⟨(R u96 Z1527 96),(R (R Z5136 u86 86) u102 102),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R Z2475 u64 64),(R Z5706 u102 102),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨(R Z3234 u64 64),Z7007,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z917,Z4416,Z917,Z917⟩,⟨Z1815,Z5267,Z1815,Z1815⟩,⟨Z2697,Z5954,Z2697,Z2697⟩,⟨Z3570,(R (R Z7157 u64 64) u128 128),Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3589,(R (R Z7169 u64 64) u128 128),(R u1 Z10 1)⟩,⟨Z947,(R Z4489 u102 102),Z947,Z947⟩,⟨(R u4 Z1825 4),Z5283,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2703,Z5974,Z2703,Z2703⟩⟩,⟨⟨(R u1 Z176 1),Z3793,(R (R (R Z7460 u64 64) u80 80) u128 128),(R u1 Z176 1)⟩,⟨Z1156,(R Z4921 u15 15),Z1156,Z1156⟩,⟨Z2040,Z5414,Z2040,Z2040⟩,⟨(R u117 Z2836 117),Z6634,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4104 u15 15),(R (R Z7729 u64 64) u128 128),(R u65 Z421 65)⟩,⟨Z1328,(R Z5040 u15 15),Z1328,Z1328⟩,⟨(R Z2241 u111 111),(R Z5529 u102 102),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u121 Z2977 121),Z6843,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u14 Z659 14),Z4291,(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1553,(R Z5161 u86 86),Z1553,Z1553⟩,⟨(R (R Z2502 u80 80) u111 111),Z5723,(R (R Z2502 u80 80) u111 111),(R (R Z2502 u80 80) u111 111)⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R Z7015 u64 64) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3647,(R (R Z7282 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u4 Z989 4),Z4599,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1862 68),(R (R Z5316 u27 27) u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2725 53),Z6114,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u14 Z243 14),Z3832,(R (R Z7500 u64 64) u128 128),(R u14 Z243 14)⟩,⟨Z1189,(R Z4945 u15 15),Z1189,Z1189⟩,⟨(R Z2077 u102 102),(R (R (R Z5447 u27 27) u91 91) u102 102),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z2892,Z6722,Z2892,Z2892⟩⟩,⟨⟨Z493,(R (R (R Z4131 u27 27) u86 86) u91 91),Z7761,Z493⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R Z5061 u86 86) u102 102),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R Z2289 u106 106),Z5570,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z3039 121),(R Z6866 u111 111),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u14 Z677 14),(R (R (R Z4322 u27 27) u91 91) u102 102),(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R u96 Z1637 96),(R Z5191 u86 86),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2583,Z5752,Z2583,Z2583⟩,⟨Z3382,(R Z7070 u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3708,(R (R Z7369 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1038 53),Z4683,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1942,(R Z5354 u102 102),Z1942,Z1942⟩,⟨(R u117 Z2748 117),(R Z6322 u80 80),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z322,Z3873,Z7588,Z322⟩,⟨(R u57 Z1242 57),(R (R (R Z4964 u15 15) u27 27) u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u42 Z2140 42),(R (R Z5475 u27 27) u91 91),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u57 Z2920 57),(R Z6745 u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4174 u86 86),Z7797,(R u4 Z555 4)⟩,⟨Z1469,(R Z5087 u86 86),Z1469,Z1469⟩,⟨(R u42 (R u14 Z2361 14) 42),(R Z5659 u102 102),(R u42 (R u14 Z2361 14) 42),(R u42 (R u14 Z2361 14) 42)⟩,⟨(R Z3100 u128 128),Z6904,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4347 u27 27) u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1706,(R (R Z5216 u27 27) u91 91),Z1706,Z1706⟩,⟨Z2636,Z5838,Z2636,Z2636⟩,⟨Z3472,Z7108,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3758,(R Z7428 u80 80),(R u68 Z159 68)⟩,⟨Z1097,Z4726,Z1097,Z1097⟩,⟨Z2001,Z5388,Z2001,Z2001⟩,⟨(R u117 Z2784 117),(R (R Z6446 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4050 u15 15) u86 86),Z7661,(R u4 Z351 4)⟩,⟨Z1300,(R (R Z5001 u15 15) u102 102),Z1300,Z1300⟩,⟨Z2207,(R (R Z5498 u27 27) u91 91),Z2207,Z2207⟩,⟨(R u121 Z2944 121),(R (R Z6790 u80 80) u111 111),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u14 Z607 14),Z4238,(R Z7834 u111 111),(R u14 Z607 14)⟩,⟨Z1500,(R Z5109 u86 86),Z1500,Z1500⟩,⟨Z2454,(R Z5694 u102 102),Z2454,Z2454⟩,⟨Z3204,Z6976,Z3204,Z3204⟩⟩,⟨⟨Z885,(R (R Z4368 u27 27) u91 91),Z885,Z885⟩,⟨Z1788,(R Z5252 u102 102),Z1788,Z1788⟩,⟨Z2679,Z5860,Z2679,Z2679⟩,⟨Z3534,Z7139,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3595,(R Z7196 u80 80),(R u1 Z15 1)⟩,⟨(R Z967 u91 91),(R Z4498 u102 102),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1833 4),Z5297,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2707,Z6002,Z2707,Z2707⟩⟩,⟨⟨(R u65 Z202 65),Z3801,(R Z7468 u80 80),(R u65 Z202 65)⟩,⟨Z1163,(R Z4926 u15 15),Z1163,Z1163⟩,⟨Z2050,(R (R (R Z5419 u27 27) u91 91) u102 102),Z2050,Z2050⟩,⟨(R u117 Z2846 117),(R Z6678 u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4112 u15 15),Z7736,(R u65 Z428 65)⟩,⟨Z1333,(R Z5045 u15 15),Z1333,Z1333⟩,⟨Z2248,Z5536,Z2248,Z2248⟩,⟨Z2999,Z6848,Z2999,Z2999⟩⟩,⟨⟨(R u14 Z663 14),Z4301,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u96 Z1581 96),(R Z5174 u86 86),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R Z2506 u80 80) u128 128),Z5735,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3325,(R (R (R Z7035 u64 64) u111 111) u128 128),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3674,(R Z7297 u80 80),(R u65 Z34 65)⟩,⟨(R u68 Z1004 68),Z4609,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1874 53),(R (R Z5322 u27 27) u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2731 53),(R Z6158 u111 111),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R (R (R Z279 u78 78) u86 86) u102 102),Z3839,Z7522,(R (R (R Z279 u78 78) u86 86) u102 102)⟩,⟨(R Z1203 u32 32),(R Z4949 u15 15),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2081,(R (R (R Z5451 u27 27) u91 91) u102 102),Z2081,Z2081⟩,⟨Z2901,(R (R Z6730 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨Z523,(R (R Z4142 u86 86) u102 102),(R Z7766 u111 111),Z523⟩,⟨(R u96 Z1433 96),(R Z5070 u86 86),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2293,Z5574,Z2293,Z2293⟩,⟨(R Z3073 u64 64),(R (R Z6873 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z745,(R (R Z4326 u27 27) u91 91),Z745,Z745⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),(R Z5196 u102 102),(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,⟨Z2600,Z5802,Z2600,Z2600⟩,⟨Z3422,(R Z7075 u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3715,(R (R Z7387 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1064 117),Z4693,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1949,(R Z5360 u102 102),Z1949,Z1949⟩,⟨(R u53 Z2754 53),(R Z6342 u80 80),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z329,Z3877,Z7603,Z329⟩,⟨(R u121 Z1268 121),(R Z4970 u15 15),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u42 Z2151 42),(R (R Z5479 u27 27) u91 91),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u57 Z2927 57),(R Z6764 u80 80),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4182 u86 86),(R Z7805 u111 111),(R u4 Z563 4)⟩,⟨Z1473,(R (R (R Z5093 u27 27) u86 86) u91 91),Z1473,Z1473⟩,⟨(R u42 Z2365 42),(R Z5673 u102 102),(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R Z3104 u128 128),(R Z6934 u80 80),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4354 u27 27) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u42 Z1729 42),(R (R Z5220 u27 27) u91 91),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2659,Z5843,Z2659,Z2659⟩,⟨Z3495,Z7122,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3762,(R Z7439 u80 80),(R u68 Z163 68)⟩,⟨Z1101,(R (R Z4904 u15 15) u86 86),Z1101,Z1101⟩,⟨Z2010,Z5399,Z2010,Z2010⟩,⟨(R u53 Z2808 53),Z6494,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4058 u15 15),(R (R Z7681 u64 64) u128 128),(R u68 Z366 68)⟩,⟨Z1311,(R Z5008 u15 15),Z1311,Z1311⟩,⟨Z2217,(R (R Z5502 u27 27) u91 91),Z2217,Z2217⟩,⟨(R u57 Z2948 57),Z6798,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z639,Z4250,(R (R Z7842 u64 64) u128 128),Z639⟩,⟨(R u14 Z1508 14),(R Z5114 u86 86),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2459,(R Z5699 u102 102),Z2459,Z2459⟩,⟨(R (R Z3208 u125 125) u128 128),Z6990,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨Z899,Z4397,Z899,Z899⟩,⟨Z1799,(R Z5257 u102 102),Z1799,Z1799⟩,⟨Z2684,Z5865,Z2684,Z2684⟩,⟨Z3548,(R (R Z7144 u64 64) u128 128),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3611,(R (R Z7237 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u4 Z973 4),(R Z4510 u102 102),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1838 4),Z5303,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2714,(R (R Z6025 u64 64) u128 128),Z2714,Z2714⟩⟩,⟨⟨(R u65 Z212 65),Z3809,(R (R Z7476 u80 80) u111 111),(R u65 Z212 65)⟩,⟨Z1176,(R Z4933 u15 15),Z1176,Z1176⟩,⟨Z2056,(R (R Z5425 u27 27) u91 91),Z2056,Z2056⟩,⟨Z2859,(R (R Z6687 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u42 Z450 42),(R Z4118 u15 15),Z7746,(R u42 Z450 42)⟩,⟨Z1337,(R Z5050 u15 15),Z1337,Z1337⟩,⟨Z2267,Z5541,Z2267,Z2267⟩,⟨(R u57 Z3010 57),(R Z6853 u111 111),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u14 Z667 14),Z4309,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R u96 Z1588 96),(R Z5182 u86 86),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5742,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3341,Z7049,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3680,(R (R (R Z7306 u64 64) u80 80) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1012 68),Z4653,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z5328 u102 102),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u117 Z2737 117),Z6214,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z303 u15 15),Z3858,(R (R Z7538 u64 64) u128 128),(R Z303 u15 15)⟩,⟨Z1215,(R (R (R (R Z4954 u15 15) u27 27) u91 91) u102 102),Z1215,Z1215⟩,⟨(R u57 (R u42 Z2091 42) 57),(R (R Z5457 u27 27) u91 91),(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨Z2908,Z6735,Z2908,Z2908⟩⟩,⟨⟨Z541,(R Z4147 u86 86),Z7774,Z541⟩,⟨(R u96 Z1439 96),(R Z5074 u86 86),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),Z5582,(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨(R Z3078 u64 64),(R (R (R Z6882 u64 64) u111 111) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R Z754 u80 80) u111 111),(R (R Z4334 u27 27) u91 91),(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨Z1659,Z5202,Z1659,Z1659⟩,⟨Z2608,Z5808,Z2608,Z2608⟩,⟨Z3430,(R (R Z7079 u80 80) u111 111),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3725,(R (R (R Z7396 u64 64) u111 111) u128 128),(R u4 Z146 4)⟩,⟨(R Z1070 u86 86),Z4701,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1979,Z5368,Z1979,Z1979⟩,⟨(R u53 Z2758 53),Z6362,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z334,Z3881,(R (R Z7629 u64 64) u128 128),Z334⟩,⟨(R u121 Z1280 121),(R Z4978 u15 15),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u42 Z2158 42),(R (R Z5490 u27 27) u91 91),(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R u121 Z2932 121),(R Z6776 u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4190,(R Z7815 u111 111),(R u68 Z580 68)⟩,⟨Z1481,(R (R (R Z5098 u27 27) u86 86) u91 91),Z1481,Z1481⟩,⟨(R u109 Z2377 109),(R Z5678 u102 102),(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨Z3158,(R (R Z6943 u80 80) u111 111),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4360 u27 27) u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1762 u106 106),Z5228,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2663,Z5849,Z2663,Z2663⟩,⟨Z3503,Z7129,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3778,(R (R Z7450 u80 80) u111 111),(R u68 Z167 68)⟩,⟨Z1134,(R (R (R Z4909 u15 15) u86 86) u102 102),Z1134,Z1134⟩,⟨(R Z2025 u111 111),Z5404,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u53 Z2818 53),Z6542,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z379 68),(R (R (R Z4064 u15 15) u27 27) u91 91),(R (R Z7696 u64 64) u128 128),(R u68 Z379 68)⟩,⟨Z1316,(R Z5022 u15 15),Z1316,Z1316⟩,⟨Z2225,(R (R Z5506 u27 27) u91 91),Z2225,Z2225⟩,⟨(R u57 (R u42 Z2952 42) 57),Z6821,(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R u109 Z645 109),Z4258,(R (R Z7848 u64 64) u128 128),(R u109 Z645 109)⟩,⟨Z1518,(R (R Z5133 u86 86) u102 102),Z1518,Z1518⟩,⟨Z2467,(R Z5703 u102 102),Z2467,Z2467⟩,⟨Z3231,(R Z6998 u111 111),Z3231,Z3231⟩⟩,⟨⟨Z914,Z4410,Z914,Z914⟩,⟨Z1808,Z5264,Z1808,Z1808⟩,⟨Z2693,Z5869,Z2693,Z2693⟩,⟨Z3566,Z7152,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3639,Z7253,(R u65 Z26 65)⟩,⟨(R u4 Z982 4),Z4539,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1854 68),Z5309,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2718,Z6078,Z2718,Z2718⟩⟩,⟨⟨(R u65 Z219 65),Z3828,(R (R (R Z7485 u64 64) u80 80) u128 128),(R u65 Z219 65)⟩,⟨Z1180,(R (R (R Z4937 u15 15) u27 27) u91 91),Z1180,Z1180⟩,⟨Z2065,(R (R Z5429 u27 27) u91 91),Z2065,Z2065⟩,⟨Z2882,(R (R Z6710 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4125 u86 86),(R (R Z7753 u64 64) u128 128),(R (R Z488 u78 78) u106 106)⟩,⟨Z1394,(R Z5054 u15 15),Z1394,Z1394⟩,⟨Z2276,Z5556,Z2276,Z2276⟩,⟨(R u121 Z3027 121),Z6859,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u14 Z671 14),(R (R Z4314 u27 27) u91 91),(R u14 Z671 14),(R u14 Z671 14)⟩,⟨Z1599,(R Z5187 u86 86),Z1599,Z1599⟩,⟨Z2560,Z5748,Z2560,Z2560⟩,⟨Z3355,Z7063,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3691,(R (R Z7352 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1018,Z4674,Z1018,Z1018⟩,⟨Z1929,Z5334,Z1929,Z1929⟩,⟨(R u117 Z2742 117),(R Z6298 u80 80),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z315,Z3862,(R (R Z7563 u64 64) u128 128),Z315⟩,⟨(R u96 Z1226 96),(R (R (R Z4960 u15 15) u27 27) u91 91),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u121 Z2125 121),(R (R Z5461 u27 27) u91 91),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2914 57),Z6741,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z546,(R Z4166 u86 86),Z7789,Z546⟩,⟨Z1450,(R Z5081 u86 86),Z1450,Z1450⟩,⟨(R (R (R u109 Z2347 109) u111 111) u125 125),Z5586,(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R (R u109 Z2347 109) u111 111) u125 125)⟩,⟨Z3092,Z6896,Z3092,Z3092⟩⟩,⟨⟨(R u14 Z771 14),(R (R Z4343 u27 27) u91 91),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u65 Z1692 65),(R (R (R Z5210 u27 27) u91 91) u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,Z5812,Z2613,Z2613⟩,⟨Z3456,Z7091,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3753,(R (R (R Z7410 u64 64) u80 80) u128 128),(R u4 Z150 4)⟩,⟨Z1087,Z4717,Z1087,Z1087⟩,⟨Z1988,Z5383,Z1988,Z1988⟩,⟨(R u53 Z2762 53),Z6410,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3885,(R Z7649 u111 111),(R u4 Z341 4)⟩,⟨Z1291,(R (R Z4997 u15 15) u102 102),Z1291,Z1291⟩,⟨Z2189,(R (R Z5494 u27 27) u91 91),Z2189,Z2189⟩,⟨(R u121 Z2937 121),(R Z6784 u80 80),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4198,(R Z7824 u111 111),(R u68 Z592 68)⟩,⟨(R Z1496 u125 125),(R (R Z5103 u86 86) u102 102),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2409,(R Z5689 u102 102),Z2409,Z2409⟩,⟨(R Z3182 u64 64),(R (R Z6958 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z873,(R (R Z4364 u27 27) u91 91),Z873,Z873⟩,⟨Z1770,Z5234,Z1770,Z1770⟩,⟨Z2668,Z5855,Z2668,Z2668⟩,⟨Z3528,(R Z7134 u111 111),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3784,(R Z7455 u80 80),(R u68 Z171 68)⟩,⟨Z1151,(R (R Z4916 u15 15) u86 86),Z1151,Z1151⟩,⟨Z2030,Z5409,Z2030,Z2030⟩,⟨(R u53 Z2822 53),(R (R Z6565 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4096 u15 15),(R (R Z7711 u64 64) u128 128),(R u1 Z395 1)⟩,⟨Z1322,(R Z5026 u15 15),Z1322,Z1322⟩,⟨(R Z2237 u111 111),(R Z5523 u102 102),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 (R u42 Z2956 42) 57),Z6833,(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R u14 Z655 14),Z4286,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R u96 Z1530 96),(R (R Z5137 u86 86) u102 102),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R Z2477 u64 64),(R Z5707 u102 102),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨(R Z3235 u64 64),(R (R Z7008 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z938 u27 27),Z4418,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1816,Z5279,Z1816,Z1816⟩,⟨Z2698,Z5958,Z2698,Z2698⟩,⟨Z3581,(R Z7160 u111 111),Z3581,Z3581⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37740 ok37740)
