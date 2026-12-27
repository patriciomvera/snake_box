import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s37576 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277089) (lf 828740400520019982) (lf 90117)) (node (lf 11476967587) (lf 1144034160575987719) (lf 8560181050895361425440) (lf 11476967587)) (node (lf 125907840311491) (lf 1080958476622889004) (lf 125907840311491) (lf 125907840311491)) (node (lf 8302034753247350751392) (lf 1022435872199081998) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 1646725) (lf 95666437472284) (lf 972858889278242836) (lf 1646725)) (node (lf 11745468587) (lf 981880382318559260) (lf 14899707966) (lf 11745468587)) (node (lf 486431095920295948) (lf 1080962874132299828) (lf 486431095920295948) (lf 486431095920295948)) (node (lf 132506789388457) (lf 124809469231136) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 5436088337) (lf 918828890909671468) (lf 720660604922314774) (lf 5436088337)) (node (lf 11216124826914795126800) (lf 1144046255204073500) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5704933443) (lf 1035940071327039564) (lf 5704933443) (lf 5704933443)) (node (lf 1958063) (lf 118753900298302) (lf 1958063) (lf 1958063))) (node (node (lf 50031738724379) (lf 1008908580038639674) (lf 7969786158045244817434) (lf 50031738724379)) (node (lf 66524279119913) (lf 8855419026968287068190) (lf 66524279119913) (lf 66524279119913)) (node (lf 122610379350227) (lf 1035945570093285462) (lf 122610379350227) (lf 122610379350227)) (node (lf 17114783975) (lf 7969687071156861091852) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1335429) (lf 3309873) (lf 6125039686479826386958) (lf 1335429)) (node (lf 125905692598437) (lf 125352379449351) (lf 990893084097576996) (lf 125905692598437)) (node (lf 15503777987) (lf 8855274920576303972398) (lf 15503777987) (lf 15503777987)) (node (lf 130307766132901) (lf 1022431474555158548) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 10403045515) (lf 126450682527751) (lf 6493974571253223391252) (lf 10403045515)) (node (lf 486413501586505740) (lf 918836583665713180) (lf 1044953867785797694) (lf 486413501586505740)) (node (lf 8707854109071898132620) (lf 1026919679140855860) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1958125) (lf 1022413883576811558) (lf 1958125) (lf 1958125))) (node (node (lf 3422724115) (lf 810743599364210734) (lf 1044923081459761174) (lf 3422724115)) (node (lf 3959857203) (lf 7895990176750040891422) (lf 3959857203) (lf 3959857203)) (node (lf 1761367) (lf 1026932873280389196) (lf 1761367) (lf 1761367)) (node (lf 16175177905) (lf 1022435876628267088) (lf 16175177905) (lf 16175177905))) (node (node (lf 18143888236565) (lf 1035940071326973957) (lf 990899680496353306) (lf 18143888236565)) (node (lf 279255615845777434) (lf 9372026940224896368670) (lf 279255615845777434) (lf 279255615845777434)) (node (lf 14832845004) (lf 1144034160576233562) (lf 14832845004) (lf 14832845004)) (node (lf 2056379) (lf 990882087370522636) (lf 2056379) (lf 2056379)))) (node (node (node (lf 565253) (lf 3293509) (lf 792711603903922190) (lf 565253)) (node (lf 11745419427) (lf 1144046255204073479) (lf 990906278371524646) (lf 11745419427)) (node (lf 14027399367) (lf 8412679163596036030510) (lf 14027399367) (lf 14027399367)) (node (lf 4353927053985891008550) (lf 16846127126) (lf 4353927053985891008550) (lf 4353927053985891008550))) (node (node (lf 81000834017446539126980612) (lf 837756401169678366) (lf 6789194534027151147028) (lf 81000834017446539126980612)) (node (lf 8707709976289488486564) (lf 1144026463994478620) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1071978771065159878) (lf 981886979388637242) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 7584194661) (lf 1022425978875985968) (lf 7584194661) (lf 7584194661))) (node (node (lf 83418980840614172431630340) (lf 1080959577006932014) (lf 14898675734) (lf 83418980840614172431630340)) (node (lf 31339638579221) (lf 837756397747126302) (lf 31339638579221) (lf 31339638579221)) (node (lf 1108007568621101266) (lf 1080983764853276756) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 2007219) (lf 6051171644292049518604) (lf 2007219) (lf 2007219))) (node (node (lf 34636696870935) (lf 131950321729620) (lf 846773497706709024) (lf 34636696870935)) (node (lf 69823216607263) (lf 8486340038001930223660) (lf 69823216607263) (lf 69823216607263)) (node (lf 14967070879) (lf 1144040757646000230) (lf 14967070879) (lf 14967070879)) (node (lf 3227907) (lf 990893082486964236) (lf 3227907) (lf 3227907)))) (node (node (node (lf 598023) (lf 3318163) (lf 1044913185855356942) (lf 598023)) (node (lf 11342766245) (lf 1080950779503951900) (lf 990910677089189936) (lf 11342766245)) (node (lf 1679563) (lf 1080959576134516782) (lf 1679563) (lf 1679563)) (node (lf 66527500755017) (lf 1044959918455324698) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10671497359) (lf 1035914782559158279) (lf 120958896734228) (lf 10671497359)) (node (lf 131403519221903) (lf 1008926169741606940) (lf 131403519221903) (lf 131403519221903)) (node (lf 16174948557) (lf 981886981401952314) (lf 16174948557) (lf 16174948557)) (node (lf 1957999) (lf 107764756799556) (lf 1957999) (lf 1957999))) (node (node (lf 5972893719) (lf 1026919680013271092) (lf 846764701210902554) (lf 5972893719)) (node (lf 134702322458773) (lf 981871586225848350) (lf 134702322458773) (lf 134702322458773)) (node (lf 103972048106303450790821912) (lf 1144046255204073556) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8121131061) (lf 7674512144379207122956) (lf 8121131061) (lf 8121131061))) (node (node (lf 53328528793629) (lf 117655797940231) (lf 972880884343177248) (lf 53328528793629)) (node (lf 4765294659) (lf 963864886311043116) (lf 4765294659) (lf 4765294659)) (node (lf 123710025179345) (lf 120955675107340) (lf 123710025179345) (lf 123710025179345)) (node (lf 3293455) (lf 999913475881435148) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 155655) (lf 3227941) (lf 891790796242731022) (lf 155655)) (node (lf 1351717) (lf 1080987064931844192) (lf 8560226086891635212320) (lf 1351717)) (node (lf 1026930679425286276) (lf 810743596075876398) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 811075) (lf 1044959917650018318) (lf 811075) (lf 811075))) (node (node (lf 1384601) (lf 98959536390151) (lf 6125012668180596998164) (lf 1384601)) (node (lf 11745452195) (lf 95665565057052) (lf 1044942878306795588) (lf 11745452195)) (node (lf 121510062301381) (lf 8265105214304626065460) (lf 121510062301381) (lf 121510062301381)) (node (lf 1049465172316979368) (lf 1022413883442593828) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 11879456911) (lf 1008900883457245228) (lf 882790193923571734) (lf 11879456911)) (node (lf 132503030849709) (lf 774706002963824670) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430134467) (lf 8043744298613848326220) (lf 14430134467) (lf 14430134467)) (node (lf 508967238281003088) (lf 1022425980218163268) (lf 508967238281003088) (lf 508967238281003088))) (node (node (lf 120407194820755) (lf 1080966174076698682) (lf 7969822186842263846938) (lf 120407194820755)) (node (lf 11511308765289616048152) (lf 8486511167091189219358) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 121510733373595) (lf 1144031961552978006) (lf 121510733373595) (lf 121510733373595)) (node (lf 2023655) (lf 6125039685380314759180) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1597575) (lf 3227961) (lf 720654009865863182) (lf 1597575)) (node (lf 8412526037914533249156) (lf 1080990363332509798) (lf 120958896865316) (lf 8412526037914533249156)) (node (lf 1646665) (lf 7896125293534955274286) (lf 1646665) (lf 1646665)) (node (lf 130307497435301) (lf 138003474448404) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 13624369291) (lf 131950455947292) (lf 7305631310497920057364) (lf 13624369291)) (node (lf 95119232770189) (lf 1008908577555300380) (lf 8560226106682844512324) (lf 95119232770189)) (node (lf 14027415695) (lf 9371981916323250487348) (lf 14027415695) (lf 14027415695)) (node (lf 1941675) (lf 1022431475763118118) (lf 1941675) (lf 1941675))) (node (node (lf 14161191059) (lf 918829990421299246) (lf 96761184387094) (lf 14161191059)) (node (lf 3959840787) (lf 8855220868584682405918) (lf 3959840787) (lf 3959840787)) (node (lf 531473140380483654) (lf 1080976068808933452) (lf 531473140380483654) (lf 531473140380483654)) (node (lf 132506789224625) (lf 1044959922079203408) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 144131132739452940) (lf 112159112495180) (lf 990910675612794906) (lf 144131132739452940)) (node (lf 1126003273486450858) (lf 8412499018511429255212) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 140202833862875) (lf 9371972933313251541088) (lf 140202833862875) (lf 140202833862875)) (node (lf 8523792446) (lf 6789194529629104635916) (lf 8523792446) (lf 8523792446)))) (node (node (node (lf 1613957) (lf 3227975) (lf 828740400922951694) (lf 1613957)) (node (lf 8486285992611741450374) (lf 139646433427463) (lf 8560118009296671146032) (lf 8486285992611741450374)) (node (lf 14564270277) (lf 9371909855430677545006) (lf 14564270277) (lf 14564270277)) (node (lf 128108608413863) (lf 1022405086678351898) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 774698310208405636) (lf 86867055984647) (lf 7969786154746709934100) (lf 774698310208405636)) (node (lf 8707709976289488437388) (lf 125351037141020) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1071978771065127054) (lf 102262635135034) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 893029) (lf 138003474677808) (lf 893029) (lf 893029))) (node (node (lf 810731505810817156) (lf 1144009971319816197) (lf 120959567183894) (lf 810731505810817156)) (node (lf 522446697188851732) (lf 8412553054010376405022) (lf 522446697188851732) (lf 522446697188851732)) (node (lf 1777753) (lf 1035951066443415636) (lf 1777753) (lf 1777753)) (node (lf 2023603) (lf 639588117061419020) (lf 2023603) (lf 2023603))) (node (node (lf 88521357615247) (lf 9060679764) (lf 7969786161343779700768) (lf 88521357615247)) (node (lf 12685090993) (lf 8855355984270085161004) (lf 12685090993) (lf 12685090993)) (node (lf 140202699579551) (lf 1022398488668962828) (lf 140202699579551) (lf 140202699579551)) (node (lf 3211529) (lf 972880883000999948) (lf 3211529) (lf 3211529)))) (node (node (node (lf 335889) (lf 3309929) (lf 990900779202691086) (lf 335889)) (node (lf 11879653541) (lf 94563637493788) (lf 120958897029176) (lf 11879653541)) (node (lf 1663171) (lf 8043618184630142189620) (lf 1663171) (lf 1663171)) (node (lf 62129454227497) (lf 1130500274231050272) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 11745222795) (lf 1080950781048127518) (lf 120956211675156) (lf 11745222795)) (node (lf 8781442908838841073806) (lf 1144034160575987740) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16175079633) (lf 9371954898024021098554) (lf 16175079633) (lf 16175079633)) (node (lf 8523735143) (lf 124808529936464) (lf 8523735143) (lf 8523735143))) (node (node (lf 3825475609) (lf 98964099989509) (lf 7674566195271317061658) (lf 3825475609)) (node (lf 9002839869819446395028) (lf 86869472346142) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123159866687688) (lf 8855419057754612645974) (lf 123159866687688) (lf 123159866687688)) (node (lf 7852564565) (lf 8559955859918876213260) (lf 7852564565) (lf 7852564565))) (node (node (lf 53328528777233) (lf 1144031961552699399) (lf 936836688792502304) (lf 53328528777233)) (node (lf 14161584323) (lf 981879284820557868) (lf 14161584323) (lf 14161584323)) (node (lf 123710025113761) (lf 1044959917515800588) (lf 123710025113761) (lf 123710025113761)) (node (lf 3277077) (lf 1044956069225103372) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 286731) (lf 3211559) (lf 5903651735997144842254) (lf 286731)) (node (lf 55528894341157) (lf 1144037459580928096) (lf 1044956070567280672) (lf 55528894341157)) (node (lf 12027664485213765386246) (lf 8855247898978539700270) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1859779) (lf 1022407285298987028) (lf 1859779) (lf 1859779))) (node (node (lf 1138699) (lf 102263641554972) (lf 693635710636474388) (lf 1138699)) (node (lf 12550758539) (lf 963869282075574300) (lf 120960776110168) (lf 12550758539)) (node (lf 130306155323533) (lf 8265123228703135580212) (lf 130306155323533) (lf 130306155323533)) (node (lf 892971) (lf 124805576114212) (lf 892971) (lf 892971))) (node (node (lf 14026940557) (lf 1035922479140667397) (lf 828750296124751894) (lf 14026940557)) (node (lf 11879686313) (lf 8412490003615593103390) (lf 11879686313) (lf 11879686313)) (node (lf 981902380672499858) (lf 963882478497087564) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 132507192074449) (lf 124809469526084) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 120409073868947) (lf 1144016568389681157) (lf 891816090647707674) (lf 120409073868947)) (node (lf 12416622745) (lf 8486529181489698734110) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956933029675162) (lf 9371954915616207143002) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 545000433883349080) (lf 720652910354235404) (lf 545000433883349080) (lf 545000433883349080)))) (node (node (node (lf 1335443) (lf 3244351) (lf 999887087736193038) (lf 1335443)) (node (lf 56628003282983) (lf 1144040757645852677) (lf 999917875538624548) (lf 56628003282983)) (node (lf 7047028807) (lf 963865983540953134) (lf 7047028807) (lf 7047028807)) (node (lf 8707908163813707907236) (lf 124805710135318) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 42333143932939) (lf 139646432673799) (lf 999887088138846228) (lf 42333143932939)) (node (lf 103915728511117) (lf 102262634922012) (lf 990910679236673616) (lf 103915728511117)) (node (lf 14966988943) (lf 918836584202731578) (lf 14966988943) (lf 14966988943)) (node (lf 1958059) (lf 1044959919260631078) (lf 1958059) (lf 1958059))) (node (node (lf 1220629) (lf 963865983540641799) (lf 936849882931986454) (lf 1220629)) (node (lf 12148170899) (lf 7896017198347805163550) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748167) (lf 1008923970718318676) (lf 119311441748167) (lf 119311441748167)) (node (lf 974931) (lf 124809469689944) (lf 974931) (lf 974931))) (node (node (lf 1302559) (lf 117656804573268) (lf 6493992592248802672672) (lf 1302559)) (node (lf 1126002723126591642) (lf 7527082324569524437036) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123710025162911) (lf 1080987063925211232) (lf 123710025162911) (lf 123710025162911)) (node (lf 17114718431) (lf 7674638245168773726220) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 319495) (lf 3244369) (lf 990893082621181966) (lf 319495)) (node (lf 3825541159) (lf 810734797835190300) (lf 936852088397889584) (lf 3825541159)) (node (lf 15638143177) (lf 9371927869829187059758) (lf 15638143177) (lf 15638143177)) (node (lf 8781695141208057757862) (lf 138001327013914) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 918828891648401540) (lf 963857190736281630) (lf 846777894947979284) (lf 918828891648401540)) (node (lf 34637904994319) (lf 139646433132572) (lf 34637904994319) (lf 34637904994319)) (node (lf 62128917192781) (lf 8412679170193105797178) (lf 62128917192781) (lf 62128917192781)) (node (lf 892973) (lf 124807187726392) (lf 892973) (lf 892973))) (node (node (lf 84023517438318590189256710) (lf 918833288956182580) (lf 120960775290902) (lf 84023517438318590189256710)) (node (lf 103915996995733) (lf 9371783745845017919518) (lf 103915996995733) (lf 103915996995733)) (node (lf 66526426882121) (lf 1035953265466703956) (lf 66526426882121) (lf 66526426882121)) (node (lf 1859795) (lf 5903624713299868942348) (lf 1859795) (lf 1859795))) (node (node (lf 87971601793166) (lf 1026938371710943318) (lf 828750296527601696) (lf 87971601793166)) (node (lf 1548465) (lf 1026915279752036396) (lf 1548465) (lf 1548465)) (node (lf 53332287299617) (lf 1022408384273760268) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326217) (lf 936825693676224524) (lf 3326217) (lf 3326217)))) (node (node (node (lf 79791760605869320014184452) (lf 3219847) (lf 990910674807488526) (lf 79791760605869320014184452)) (node (lf 15637815465) (lf 1035922479140667420) (lf 990906279579484216) (lf 15637815465)) (node (lf 14698504331) (lf 9371783757939645825076) (lf 14698504331) (lf 14698504331)) (node (lf 66528037642281) (lf 124805307678752) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1140973581) (lf 86870479274014) (lf 7969930269934786052116) (lf 1140973581)) (node (lf 1450033) (lf 1035953265466703900) (lf 1450033) (lf 1450033)) (node (lf 132505178579145) (lf 1035930176930496570) (lf 132505178579145) (lf 132505178579145)) (node (lf 17114734831) (lf 15235514556) (lf 17114734831) (lf 17114734831))) (node (node (lf 12416393365) (lf 1144013269854748677) (lf 8560009910810986151962) (lf 12416393365)) (node (lf 16577405095) (lf 8412679154799943008286) (lf 16577405095) (lf 16577405095)) (node (lf 1008925627905540248) (lf 8486511197877514797142) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16443539636) (lf 1044912086343401484) (lf 16443539636) (lf 16443539636))) (node (node (lf 10625756950164750401552) (lf 1008926172358901850) (lf 7305793446681575456800) (lf 10625756950164750401552)) (node (lf 55531042021443) (lf 9371954890327439704108) (lf 55531042021443) (lf 55531042021443)) (node (lf 123709890961569) (lf 1022407284896333838) (lf 123709890961569) (lf 123709890961569)) (node (lf 3211543) (lf 846758103335731214) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 548899) (lf 3326247) (lf 693632412101591054) (lf 548899)) (node (lf 88255274414894044227608580) (lf 1035953267547095140) (lf 846773497975144484) (lf 88255274414894044227608580)) (node (lf 12027736550504384708614) (lf 7896044228741662457902) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 4280131071041755430980) (lf 103364025933844) (lf 4280131071041755430980) (lf 4280131071041755430980))) (node (node (lf 9597722763) (lf 117656804573212) (lf 990876590349172756) (lf 9597722763)) (node (lf 26941055082509) (lf 1035926877187244060) (lf 127558248530024) (lf 26941055082509)) (node (lf 130306960629901) (lf 1008905280631341108) (lf 130306960629901) (lf 130306960629901)) (node (lf 811083) (lf 1022435873675477028) (lf 811083) (lf 811083))) (node (node (lf 7674638256168252850316) (lf 1080958476085460999) (lf 936836688792256534) (lf 7674638256168252850316)) (node (lf 16174686377) (lf 9371720695450234617886) (lf 16174686377) (lf 16174686377)) (node (lf 522465940991524932) (lf 1008918474770874444) (lf 522465940991524932) (lf 522465940991524932)) (node (lf 16175177961) (lf 124809335324742) (lf 16175177961) (lf 16175177961))) (node (node (lf 981886983952621714) (lf 963882479369502796) (lf 122058408411162) (lf 981886983952621714)) (node (lf 34088820293674) (lf 8855473070163815612446) (lf 34088820293674) (lf 34088820293674)) (node (lf 123709890977997) (lf 1035947769116541018) (lf 123709890977997) (lf 123709890977997)) (node (lf 545000433077911608) (lf 990879888347234316) (lf 545000433077911608) (lf 545000433077911608)))) (node (node (node (lf 1089541) (lf 3178821) (lf 999889286759481358) (lf 1089541)) (node (lf 10847144907794660253702) (lf 131950321795184) (lf 990888686185218086) (lf 10847144907794660253702)) (node (lf 5973352521) (lf 95665565368366) (lf 5973352521) (lf 5973352521)) (node (lf 57731273252903) (lf 124807857881110) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 42334217707533) (lf 783713205506916382) (lf 738671706910261268) (lf 42334217707533)) (node (lf 130304812884133) (lf 1026932871938015260) (lf 122060556402776) (lf 130304812884133)) (node (lf 14966939791) (lf 8486421110491804434490) (lf 14966939791) (lf 14966939791)) (node (lf 2056363) (lf 138001327194160) (lf 2056363) (lf 2056363))) (node (node (lf 46732801155093) (lf 1008901982968873006) (lf 14765490198) (lf 46732801155093)) (node (lf 12550824099) (lf 8855247890182446678046) (lf 12550824099) (lf 12550824099)) (node (lf 122609976631495) (lf 117655797940308) (lf 122609976631495) (lf 122609976631495)) (node (lf 531488534281470002) (lf 127558584336488) (lf 531488534281470002) (lf 531488534281470002))) (node (node (lf 18144022421519) (lf 123154362794068) (lf 6494001599448057430048) (lf 18144022421519)) (node (lf 103916332548268) (lf 810742498980167724) (lf 103916332548268) (lf 103916332548268)) (node (lf 14967070935) (lf 9372026978707803340900) (lf 14967070935) (lf 14967070935)) (node (lf 1974497) (lf 8560081960708442816524) (lf 1974497) (lf 1974497)))) (node (node (node (lf 1630343) (lf 3211609) (lf 120958896685070) (lf 1630343)) (node (lf 7046766629) (lf 981871586225405980) (lf 1044938479454978096) (lf 7046766629)) (node (lf 6107537483) (lf 9371954891426951331886) (lf 6107537483) (lf 6107537483)) (node (lf 66527500755045) (lf 1022435873004388378) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 9961376916589078724614) (lf 1008893187010068510) (lf 103364025630740) (lf 9961376916589078724614)) (node (lf 4058562945234340462606) (lf 1035945568885194780) (lf 4058562945234340462606) (lf 4058562945234340462606)) (node (lf 12396716465226405969936) (lf 9371909862027747311674) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16175177901) (lf 124809335210040) (lf 16175177901) (lf 16175177901))) (node (node (lf 1253401) (lf 981883683739484212) (lf 127558247841814) (lf 1253401)) (node (lf 101716973625493) (lf 8855355976573503766558) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426865737) (lf 1080990361923141716) (lf 66526426865737) (lf 66526426865737)) (node (lf 2007157) (lf 6789068428839538032652) (lf 2007157) (lf 2007157))) (node (node (lf 122056529404046) (lf 1035945571099918422) (lf 999900283083882528) (lf 122056529404046)) (node (lf 1515681) (lf 8265105209906579554348) (lf 1515681) (lf 1515681)) (node (lf 53332220182560) (lf 124807187365900) (lf 53332220182560) (lf 53332220182560)) (node (lf 3162383) (lf 7969876222341210996748) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1646727) (lf 131950321729543) (lf 1044957168870948878) (lf 1646727)) (node (lf 3154485291) (lf 810743593928343580) (lf 8560262128882793775160) (lf 3154485291)) (node (lf 44535388872717) (lf 963869282075836468) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789404901) (lf 972865487086747680) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 2214731789) (lf 1144001175831429150) (lf 999917874464882708) (lf 2214731789)) (node (lf 62125695672361) (lf 1080990361923141660) (lf 62125695672361) (lf 62125695672361)) (node (lf 8855446076609772716176) (lf 1144016568390189114) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1958119) (lf 127555966140515) (lf 1958119) (lf 1958119))) (node (node (lf 14564139161) (lf 102263507550266) (lf 990883187821690906) (lf 14564139161)) (node (lf 135252279705766) (lf 9371909846634584522782) (lf 135252279705766) (lf 135252279705766)) (node (lf 6107578394) (lf 8486529212276024311894) (lf 6107578394) (lf 6107578394)) (node (lf 8121147479) (lf 846761401736445964) (lf 8121147479) (lf 8121147479))) (node (node (lf 15100813471) (lf 1080983766262743130) (lf 999906880153747488) (lf 15100813471)) (node (lf 97926090784102505085681668) (lf 9371972904725949218860) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101272273) (lf 103363623280654) (lf 15101272273) (lf 15101272273)) (node (lf 3326231) (lf 999880490666328078) (lf 3326231) (lf 3326231)))))) (node (node (node (node (node (lf 155653) (lf 3326241) (lf 103363622649870) (lf 155653)) (node (lf 12013838499) (lf 1026943869269082208) (lf 7969930276531855818784) (lf 12013838499)) (node (lf 125907840344261) (lf 9372026947921477763116) (lf 125907840344261) (lf 125907840344261)) (node (lf 1859683) (lf 124809334865934) (lf 1859683) (lf 1859683))) (node (node (lf 1253521) (lf 95666571690012) (lf 120956211347476) (lf 1253521)) (node (lf 11611234467) (lf 1008901980485435420) (lf 127555966140478) (lf 11611234467)) (node (lf 486432745389064204) (lf 98964100251700) (lf 486432745389064204) (lf 486432745389064204)) (node (lf 1080992019110461640) (lf 138003608764448) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 5436219409) (lf 918828887084204039) (lf 792718200033984534) (lf 5436219409)) (node (lf 11216124826914795094032) (lf 139646433427484) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 5704933395) (lf 1080976068271833164) (lf 5704933395) (lf 5704933395)) (node (lf 1974385) (lf 124809065988158) (lf 1974385) (lf 1974385))) (node (node (lf 50031738740763) (lf 1026922978548154426) (lf 990888685379911706) (lf 50031738740763)) (node (lf 66524279119897) (lf 981871588239163422) (lf 66524279119897) (lf 66524279119897)) (node (lf 122610379350219) (lf 9371981935014948159574) (lf 122610379350219) (lf 122610379350219)) (node (lf 17114783959) (lf 990876589812301836) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1138823) (lf 3326257) (lf 6493974567954688507918) (lf 1138823)) (node (lf 125906229502117) (lf 1144039658604183652) (lf 8560118002699601379364) (lf 125906229502117)) (node (lf 127008023044291) (lf 837765196256067630) (lf 127008023044291) (lf 127008023044291)) (node (lf 134705812644037) (lf 972858890016981012) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 11476787339) (lf 126452897726492) (lf 6789122476433113088020) (lf 11476787339)) (node (lf 103915728511147) (lf 102260219002908) (lf 14899970110) (lf 103915728511147)) (node (lf 8707854107422429315212) (lf 9371972909123995729972) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941731) (lf 103365233893414) (lf 1941731) (lf 1941731))) (node (node (lf 1812127763) (lf 837765192095219717) (lf 122056796831766) (lf 1812127763)) (node (lf 3557187619) (lf 8043564129339985739806) (lf 3557187619) (lf 3557187619)) (node (lf 48934106587207) (lf 8855473095452583051340) (lf 48934106587207) (lf 48934106587207)) (node (lf 132507057660081) (lf 124809335406672) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 18143888236557) (lf 1035940073407561804) (lf 990900780007997466) (lf 18143888236557)) (node (lf 103916399648939) (lf 1144001175227400222) (lf 103916399648939) (lf 103916399648939)) (node (lf 15034196172) (lf 8486529217773582450784) (lf 15034196172) (lf 15034196172)) (node (lf 2089087) (lf 999889286625263628) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1155205) (lf 3342661) (lf 7674638246268285353998) (lf 1155205)) (node (lf 127005338427555) (lf 1144046255808168048) (lf 990910676418101286) (lf 127005338427555)) (node (lf 14564270279) (lf 8486466139891008454702) (lf 14564270279) (lf 14564270279)) (node (lf 131407277777063) (lf 15235530774) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 81000834017453136398098436) (lf 918821194328277022) (lf 846773496901402644) (lf 81000834017453136398098436)) (node (lf 8707655931444491223180) (lf 117653516222492) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 999913480043151502) (lf 1008908577555513402) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 925805) (lf 1022431476434206768) (lf 925805) (lf 925805))) (node (node (lf 99516071190675) (lf 1080959575597105159) (lf 127550328651798) (lf 99516071190675)) (node (lf 31339638464533) (lf 7896044219945569435678) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108004270019068102) (lf 119854821228628) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2056439) (lf 6124958620587021942796) (lf 2056439) (lf 2056439))) (node (node (lf 34636696870927) (lf 8053751813) (lf 792721499508572192) (lf 34636696870927)) (node (lf 1432179320012783646) (lf 837764096744439852) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 140202699612319) (lf 1144046255204139120) (lf 140202699612319) (lf 140202699612319)) (node (lf 3293443) (lf 999900281741705228) (lf 3293443) (lf 3293443)))) (node (node (node (lf 204805) (lf 3211625) (lf 7305793436785970806798) (lf 204805)) (node (lf 11879653543) (lf 86869471903772) (lf 999917876343930928) (lf 11879653543)) (node (lf 13758980291) (lf 9372026949020989390894) (lf 13758980291) (lf 13758980291)) (node (lf 66527500754985) (lf 1022407286104293408) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11745239183) (lf 1035914784774340638) (lf 122058408362004) (lf 11745239183)) (node (lf 96218744414351) (lf 1035947767908483100) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027432081) (lf 9371927876426256826426) (lf 14027432081) (lf 14027432081)) (node (lf 7584211047) (lf 124807724630084) (lf 7584211047) (lf 7584211047))) (node (node (lf 2214797333) (lf 1035926877187244037) (lf 720660606935629850) (lf 2214797333)) (node (lf 6936804533563976614036) (lf 1008893184392724510) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103972048137830297584074776) (lf 139646433427540) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 958565) (lf 7969660049559096819724) (lf 958565) (lf 958565))) (node (node (lf 53328528793625) (lf 117656804851798) (lf 120958896832544) (lf 53328528793625)) (node (lf 5033730115) (lf 9371909854331165917228) (lf 5033730115) (lf 5033730115)) (node (lf 15101321433) (lf 124809334849548) (lf 15101321433) (lf 15101321433)) (node (lf 3326223) (lf 990910674673270796) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 286727) (lf 3260709) (lf 120955808694286) (lf 286727)) (node (lf 55528357404707) (lf 123154228772960) (lf 990910676015448096) (lf 55528357404707)) (node (lf 1026932878448541828) (lf 7896017207143898185774) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 811043) (lf 124804502044692) (lf 811043) (lf 811043))) (node (node (lf 1646745) (lf 98965106622492) (lf 6493947549655459119124) (lf 1646745)) (node (lf 12550791339) (lf 1144009971319816220) (lf 120959568150598) (lf 12550791339)) (node (lf 130306155323589) (lf 8486466143189543338036) (lf 130306155323589) (lf 130306155323589)) (node (lf 1080992019110232232) (lf 1022418281489170468) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 14026940559) (lf 1026915279751708677) (lf 120956614033430) (lf 14026940559)) (node (lf 11879702697) (lf 7895981169550786134046) (lf 11879702697) (lf 11879702697)) (node (lf 14430134419) (lf 8265105227498765598796) (lf 14430134419) (lf 14430134419)) (node (lf 508967238281003056) (lf 1022431477776384068) (lf 508967238281003056) (lf 508967238281003056))) (node (node (lf 102815008776331) (lf 1080966172666970119) (lf 990893083426488346) (lf 102815008776331)) (node (lf 1405189058262794264) (lf 8855446048566051340318) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 122610245066907) (lf 8486511200076538052698) (lf 122610245066907) (lf 122610245066907)) (node (lf 2023639) (lf 6493974566855176880140) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1204363) (lf 3277113) (lf 7231844330904412749838) (lf 1204363)) (node (lf 8412526040113556504708) (lf 1080990361923141639) (lf 122058408493092) (lf 8412526040113556504708)) (node (lf 4899528773) (lf 8043699246124900122670) (lf 4899528773) (lf 4899528773)) (node (lf 134705543946405) (lf 1044959918052671508) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1155085) (lf 9060679708) (lf 7674566191972782178324) (lf 1155085)) (node (lf 103915460059277) (lf 1026922976333217820) (lf 8560262135479863541828) (lf 103915460059277)) (node (lf 14966988999) (lf 1080962874669400116) (lf 14966988999) (lf 14966988999)) (node (lf 1958115) (lf 1022435873809694758) (lf 1958115) (lf 1958115))) (node (node (lf 12013756563) (lf 95666437783598) (lf 120958090608662) (lf 12013756563)) (node (lf 1482931) (lf 783713204634501150) (lf 1482931) (lf 1482931)) (node (lf 531473140380483606) (lf 9372026965513663807564) (lf 531473140380483606) (lf 531473140380483606)) (node (lf 16174948529) (lf 120960775381080) (lf 16174948529) (lf 16174948529))) (node (node (lf 17594132414484) (lf 1144026464464650316) (lf 122060555894810) (lf 17594132414484)) (node (lf 1126003273486450842) (lf 8486285994806401679404) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 123710025195679) (lf 8855473106447699329120) (lf 123710025195679) (lf 123710025195679)) (node (lf 8523726910) (lf 846773496364531724) (lf 8523726910) (lf 8523726910)))) (node (node (node (lf 1105927) (lf 3260743) (lf 7305739393590442262542) (lf 1105927)) (node (lf 1384489) (lf 139647037456504) (lf 103365904678960) (lf 1384489)) (node (lf 15638012101) (lf 8265123225404600696878) (lf 15638012101) (lf 15638012101)) (node (lf 135805189808295) (lf 1022407285701640218) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 918813498284261508) (lf 86870478979102) (lf 990888684977258516) (lf 918813498284261508)) (node (lf 1433647) (lf 126450682986524) (lf 1433647) (lf 1433647)) (node (lf 1071978770662473870) (lf 1144016568389894202) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7315693645) (lf 124809469362224) (lf 7315693645) (lf 7315693645))) (node (node (lf 98966046916740) (lf 1144009971790233646) (lf 122059078811670) (lf 98966046916740)) (node (lf 522448346657619988) (lf 8486340030305348829214) (lf 522448346657619988) (lf 522448346657619988)) (node (lf 53332287348821) (lf 1080987063388209236) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056419) (lf 7674485122781442850828) (lf 2056419) (lf 2056419))) (node (node (lf 122606352326811) (lf 139646433132549) (lf 990888685782564896) (lf 122606352326811)) (node (lf 12685090977) (lf 963864884029325356) (lf 12685090977) (lf 12685090977)) (node (lf 17114587295) (lf 1022401787203895308) (lf 17114587295) (lf 17114587295)) (node (lf 3227913) (lf 120958896668684) (lf 3227913) (lf 3227913)))) (node (node (node (lf 598033) (lf 3285391) (lf 8560181040999756775438) (lf 598033)) (node (lf 12416524453) (lf 963864884028997660) (lf 122058408656952) (lf 12416524453)) (node (lf 1794251) (lf 8264979113515059462196) (lf 1794251) (lf 1794251)) (node (lf 66527500738633) (lf 1022418281220735008) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11745353871) (lf 86869471903749) (lf 122055723302932) (lf 11745353871)) (node (lf 1071953480082866318) (lf 1035951066443415580) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 15101206673) (lf 8486529196882861523002) (lf 15101206673) (lf 15101206673)) (node (lf 7449927727) (lf 118759873077336) (lf 7449927727) (lf 7449927727))) (node (node (lf 5972959257) (lf 98964972961844) (lf 7969714100451206758426) (lf 5972959257)) (node (lf 9002857884217955877012) (lf 1144001175227105310) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1008925627905540248) (lf 981902374564741206) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 7852564533) (lf 103363488432140) (lf 7852564533) (lf 7852564533))) (node (node (lf 10625473221738958618640) (lf 1144031962157006934) (lf 120957016981536) (lf 10625473221738958618640)) (node (lf 14161600707) (lf 9371927868729675431980) (lf 14161600707) (lf 14161600707)) (node (lf 15101321377) (lf 1022398488803180558) (lf 15101321377) (lf 15101321377)) (node (lf 3293461) (lf 5903624714399380570126) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 548875) (lf 3227943) (lf 6125012664882062114830) (lf 548875)) (node (lf 88253503491431971867082756) (lf 1144037459110920199) (lf 1044957170078908448) (lf 88253503491431971867082756)) (node (lf 12027736542807803314182) (lf 810743598491795502) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1859747) (lf 1022408384810631188) (lf 1859747) (lf 1859747))) (node (node (lf 1006739467) (lf 112159112134684) (lf 7305604288900155785236) (lf 1006739467)) (node (lf 6862972516324592599178) (lf 981883680853491740) (lf 122060287737944) (lf 6862972516324592599178)) (node (lf 130306960629957) (lf 981883682867068980) (lf 130306960629957) (lf 130306960629957)) (node (lf 909411) (lf 1022424878559035428) (lf 909411) (lf 909411))) (node (node (lf 11879587985) (lf 1035922481221517356) (lf 103364830691350) (lf 11879587985)) (node (lf 11879686289) (lf 8486276979910565527582) (lf 11879686289) (lf 11879686289)) (node (lf 48933972369477) (lf 9371909871923351961676) (lf 48933972369477) (lf 48933972369477)) (node (lf 16175194321) (lf 1044959921273897028) (lf 16175194321) (lf 16175194321))) (node (node (lf 120409073868939) (lf 1144016568860000314) (lf 936852086921494554) (lf 120409073868939)) (node (lf 1515689) (lf 8855464062964560855070) (lf 1515689) (lf 1515689)) (node (lf 9224371956933029609626) (lf 8486529214475047567450) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 545000433883349048) (lf 7305631306099873546252) (lf 545000433883349048) (lf 545000433883349048)))) (node (node (node (lf 1597587) (lf 3277119) (lf 8560009904213916385294) (lf 1597587)) (node (lf 10846892702916925472774) (lf 1144040758115811430) (lf 122060555976740) (lf 10846892702916925472774)) (node (lf 5436416069) (lf 981880382318870574) (lf 5436416069) (lf 5436416069)) (node (lf 9003056068993060733092) (lf 124806381305878) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 42334217674763) (lf 139647037456412) (lf 8560009907512451268628) (lf 42334217674763)) (node (lf 130304812916909) (lf 1144016568389681180) (lf 8560262142076933308496) (lf 130304812916909)) (node (lf 16040730767) (lf 7896125300132025040954) (lf 16040730767) (lf 16040730767)) (node (lf 1859787) (lf 1022418282294476848) (lf 1859787) (lf 1859787))) (node (node (lf 46731190509587) (lf 981880382318559237) (lf 120958627545110) (lf 46731190509587)) (node (lf 1532083) (lf 8043591150937750011934) (lf 1532083) (lf 1532083)) (node (lf 122610110881991) (lf 1026938369496236116) (lf 122610110881991) (lf 122610110881991)) (node (lf 974899) (lf 1044959922616074328) (lf 974899) (lf 974899))) (node (node (lf 18144022454295) (lf 123151745449989) (lf 846766900636844064) (lf 18144022454295)) (node (lf 12685107381) (lf 7896017206044386557996) (lf 12685107381) (lf 12685107381)) (node (lf 17114603743) (lf 9372026976508780085344) (lf 17114603743) (lf 17114603743)) (node (lf 1148555360443678942) (lf 7969786150348663422988) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 581639) (lf 3260753) (lf 999900281875922958) (lf 581639)) (node (lf 7046766631) (lf 837756396002066460) (lf 972880885416919088) (lf 7046766631)) (node (lf 8560262142083443769540) (lf 8486511175887282241582) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9076870067985174806694) (lf 1022424877887946778) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1171471) (lf 981871589245796382) (lf 7969822183543728963604) (lf 1171471)) (node (lf 34637770711055) (lf 981902372551442460) (lf 34637770711055) (lf 34637770711055)) (node (lf 62127843418129) (lf 8486466146488078221370) (lf 62127843418129) (lf 62127843418129)) (node (lf 7315497005) (lf 1022424879901212728) (lf 7315497005) (lf 7315497005))) (node (node (lf 10256777027746147745798) (lf 98964972666932) (lf 122060286918678) (lf 10256777027746147745798)) (node (lf 99517816152213) (lf 918821191039942686) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526426882073) (lf 1080989262411497556) (lf 66526426882073) (lf 66526426882073)) (node (lf 1859763) (lf 6051198665889813790732) (lf 1859763) (lf 1859763))) (node (node (lf 999887088878043278) (lf 1026938371845161046) (lf 7674674284960909033504) (lf 999887088878043278)) (node (lf 1548449) (lf 94566053740588) (lf 1548449) (lf 1548449)) (node (lf 6510280784) (lf 1022413881831981068) (lf 6510280784) (lf 6510280784)) (node (lf 3195149) (lf 120955674804236) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1187975) (lf 95666437472263) (lf 999917874062229518) (lf 1187975)) (node (lf 15637881001) (lf 1080958476085461020) (lf 999913478834225208) (lf 15637881001)) (node (lf 1679437) (lf 8265060178308352278580) (lf 1679437) (lf 1679437)) (node (lf 108807751456828358694338600) (lf 1022424878290599968) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 2214731791) (lf 1144001175226662917) (lf 990906277163565076) (lf 2214731791)) (node (lf 62125695688749) (lf 1080989262411497500) (lf 62125695688749) (lf 62125695688749)) (node (lf 132506252353741) (lf 9371981919621785370682) (lf 132506252353741) (lf 132506252353741)) (node (lf 1974511) (lf 16846127292) (lf 1974511) (lf 1974511))) (node (node (lf 14563877013) (lf 1144013270325116980) (lf 846766900234190874) (lf 14563877013)) (node (lf 12349489318) (lf 8486466131094915432478) (lf 12349489318) (lf 12349489318)) (node (lf 123159866572952) (lf 8855446079352376918102) (lf 123159866572952) (lf 123159866572952)) (node (lf 2023543) (lf 6125012663782550487052) (lf 2023543) (lf 2023543))) (node (node (lf 10805829785) (lf 1026940570734198874) (lf 7674728328156437577760) (lf 10805829785)) (node (lf 46734412161093) (lf 8486529189186280128556) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101305041) (lf 1022408384407977998) (lf 15101305041) (lf 15101305041)) (node (lf 3227927) (lf 666610814337318926) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178801) (lf 7231817309306648477710) (lf 77978150488493595035746308)) (node (lf 99517413499043) (lf 1080989263820882020) (lf 990888686051000356) (lf 99517413499043)) (node (lf 14430052551) (lf 8043618181331607306286) (lf 14430052551) (lf 14430052551)) (node (lf 4280131071041755430948) (lf 124807187431444) (lf 4280131071041755430948) (lf 4280131071041755430948))) (node (node (lf 10403029131) (lf 119855693643804) (lf 999883789603913748) (lf 10403029131)) (node (lf 486415151055323172) (lf 1080962874132037660) (lf 120960238354494) (lf 486415151055323172)) (node (lf 8707854109071898132676) (lf 9371954894725486215220) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 811051) (lf 124809335046180) (lf 811051) (lf 811051))) (node (node (lf 1204243) (lf 94566926450732) (lf 972865486348091414) (lf 1204243)) (node (lf 16174686353) (lf 6641611579735509680158) (lf 16174686353) (lf 16174686353)) (node (lf 522465940991524884) (lf 9371954907919625748556) (lf 522465940991524884) (lf 522465940991524884)) (node (lf 132507057856721) (lf 124809469542470) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 981886983952621706) (lf 963882479503720524) (lf 1044938477978583066) (lf 981886983952621706)) (node (lf 34088820293658) (lf 1035914783767707678) (lf 34088820293658) (lf 34088820293658)) (node (lf 123160135155916) (lf 9371981937213971415130) (lf 123160135155916) (lf 123160135155916)) (node (lf 544999333566283832) (lf 999887087601975308) (lf 544999333566283832) (lf 544999333566283832)))) (node (node (node (lf 106501) (lf 3195205) (lf 846767998940528654) (lf 106501)) (node (lf 11342766243) (lf 131950456012912) (lf 8560081975002093977638) (lf 11342766243)) (node (lf 7047094345) (lf 1144009971320127534) (lf 7047094345) (lf 7047094345)) (node (lf 4353927054535982596166) (lf 124808529051670) (lf 4353927054535982596166) (lf 4353927054535982596166))) (node (node (lf 42334217805837) (lf 783713205641134110) (lf 7231862348601457147924) (lf 42334217805837)) (node (lf 130303739076749) (lf 1035940071326973980) (lf 1044956074325377112) (lf 130303739076749)) (node (lf 14966907023) (lf 918836586618650682) (lf 14966907023) (lf 14966907023)) (node (lf 1663147) (lf 124806381420592) (lf 1663147) (lf 1663147))) (node (node (lf 46732801187861) (lf 1026916381478387758) (lf 14899707926) (lf 46732801187861)) (node (lf 12550824083) (lf 810734802398773278) (lf 12550824083) (lf 12550824083)) (node (lf 135804653068487) (lf 1144031961552699476) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023669) (lf 138004280344680) (lf 2023669) (lf 2023669))) (node (node (lf 34636831121431) (lf 125353251864660) (lf 990883188224344096) (lf 34636831121431)) (node (lf 34638576082975) (lf 9371756731943835041836) (lf 34638576082975) (lf 34638576082975)) (node (lf 140202699612375) (lf 1144039658134372452) (lf 140202699612375) (lf 140202699612375)) (node (lf 17047617760) (lf 846777894411108364) (lf 17047617760) (lf 17047617760)))) (node (node (node (lf 139271) (lf 3227993) (lf 122058408312846) (lf 139271)) (node (lf 3825606697) (lf 1008893184392282140) (lf 120958090723376) (lf 3825606697)) (node (lf 5167996939) (lf 8855473078959908634670) (lf 5167996939) (lf 5167996939)) (node (lf 57731273498665) (lf 124809334964250) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 9961448974183116652550) (lf 1026907583170199557) (lf 882808890990297108) (lf 9961448974183116652550)) (node (lf 97318524510351) (lf 1080981565829988380) (lf 97318524510351) (lf 97318524510351)) (node (lf 12396716473473078722576) (lf 8265123232001670463546) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 15906676941) (lf 138003474743352) (lf 15906676941) (lf 15906676941))) (node (node (lf 1677910037) (lf 981883680853491719) (lf 6125039693076896153626) (lf 1677910037)) (node (lf 134702591025317) (lf 918821193455861790) (lf 134702591025317) (lf 134702591025317)) (node (lf 66526426865689) (lf 126451891093588) (lf 66526426865689) (lf 66526426865689)) (node (lf 991349) (lf 846758103201513484) (lf 991349) (lf 991349))) (node (node (lf 122056462254222) (lf 1080981567239487574) (lf 8560118000500578123808) (lf 122056462254222)) (node (lf 1450145) (lf 8412679162496524402732) (lf 1450145) (lf 1450145)) (node (lf 123710025212121) (lf 1022424876948422668) (lf 123710025212121) (lf 123710025212121)) (node (lf 3211535) (lf 8560172032700990390284) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1187973) (lf 139646903238663) (lf 720657306387398676) (lf 1187973)) (node (lf 3959791659) (lf 837765192095219740) (lf 122060556140600) (lf 3959791659)) (node (lf 486432745389113412) (lf 981883680853753908) (lf 486432745389113412) (lf 486432745389113412)) (node (lf 132506789404873) (lf 1022435873407041568) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 3288473613) (lf 783720902088310828) (lf 122060555845652) (lf 3288473613)) (node (lf 62125695672337) (lf 126451891093532) (lf 62125695672337) (lf 62125695672337)) (node (lf 1728595) (lf 963882476215369804) (lf 1728595) (lf 1728595)) (node (lf 16040911023) (lf 127558584074344) (lf 16040911023) (lf 16040911023))) (node (node (lf 1269787) (lf 963872583764852794) (lf 6789194537325686030362) (lf 1269787)) (node (lf 16510288038) (lf 8265123216608507674654) (lf 16510288038) (lf 16510288038)) (node (lf 6107512858) (lf 8855464093750886432854) (lf 6107512858) (lf 6107512858)) (node (lf 8523800679) (lf 693631312589963276) (lf 8523800679) (lf 8523800679))) (node (node (lf 1008894837821472912) (lf 119855693889626) (lf 8560172043696106668064) (lf 1008894837821472912)) (node (lf 97926681079912863791333380) (lf 8855473077860397006892) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709622460577) (lf 1022424877082640398) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178785) (lf 693632409685639182) (lf 3178785) (lf 3178785)))))) (node (node (node (node (node (lf 548869) (lf 3178789) (lf 78069486501902) (lf 548869)) (node (lf 11476983971) (lf 1035951066443415557) (lf 990906277968871456) (lf 11476983971)) (node (lf 918844288368394372) (lf 1144008871808794668) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 827491) (lf 138003474399246) (lf 827491) (lf 827491))) (node (node (lf 1384593) (lf 98959536390149) (lf 122055722975252) (lf 1384593)) (node (lf 12550774955) (lf 1035923578652311580) (lf 972885284268736580) (lf 12550774955)) (node (lf 114912724082829) (lf 1144013269855010868) (lf 114912724082829) (lf 114912724082829)) (node (lf 1080992019110461608) (lf 1044959918857977888) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 9731956877) (lf 94566926155820) (lf 103364427989014) (lf 9731956877)) (node (lf 11216124826914660876304) (lf 6420241643651337650206) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 6107619411) (lf 112158239785036) (lf 6107619411) (lf 6107619411)) (node (lf 62129856716849) (lf 16846127166) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 50031738707979) (lf 1035930177802911802) (lf 846777895350632474) (lf 50031738707979)) (node (lf 1405154423310975000) (lf 9371927861033094037534) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 122610379350171) (lf 1080981566367072342) (lf 122610379350171) (lf 122610379350171)) (node (lf 2089207) (lf 999883789067042828) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1204359) (lf 3178809) (lf 6789122473134578204686) (lf 1204359)) (node (lf 6641602578041397330052) (lf 1144039658738401380) (lf 103365099372580) (lf 6641602578041397330052)) (node (lf 15503909063) (lf 9371783754641110941742) (lf 15503909063) (lf 15503909063)) (node (lf 134705812644005) (lf 1022435872601735188) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 13624270987) (lf 131948911755269) (lf 846764700808249364) (lf 13624270987)) (node (lf 97318390292621) (lf 963872580610506780) (lf 7969885260326791331908) (lf 97318390292621)) (node (lf 8707854109071898083468) (lf 8855473082258443518004) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056429) (lf 124805710331942) (lf 2056429) (lf 2056429))) (node (node (lf 10403094675) (lf 837765197128482862) (lf 122056931065878) (lf 10403094675)) (node (lf 3557187603) (lf 8264925058224903012382) (lf 3557187603) (lf 3557187603)) (node (lf 48934106587159) (lf 1035940072535146572) (lf 48934106587159) (lf 48934106587159)) (node (lf 16175145169) (lf 138003474939984) (lf 16175145169) (lf 16175145169))) (node (node (lf 15944730714125) (lf 1080976069681348684) (lf 7969930273233320935450) (lf 15944730714125)) (node (lf 103916399648923) (lf 7895990184446622285868) (lf 103916399648923) (lf 103916399648923)) (node (lf 123710025195735) (lf 8855464099248444571744) (lf 123710025195735) (lf 123710025195735)) (node (lf 8523792494) (lf 747674508118507532) (lf 8523792494) (lf 8523792494)))) (node (node (node (lf 1220741) (lf 3162439) (lf 990888684574605326) (lf 1220741)) (node (lf 15503515811) (lf 139646433427461) (lf 846777896827027504) (lf 15503515811)) (node (lf 15638012103) (lf 8855401021365870575662) (lf 15638012103) (lf 15638012103)) (node (lf 135805324288199) (lf 16846143510) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 112711552835723) (lf 918821194462494750) (lf 792714902438805524) (lf 112711552835723)) (node (lf 8707709976289488486540) (lf 119852807913500) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1071971074081079438) (lf 1035930175722389562) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 7584194637) (lf 1022435874480783408) (lf 7584194637) (lf 7584194637))) (node (node (lf 810731505810817156) (lf 1080959577141149742) (lf 120959432949782) (lf 810731505810817156)) (node (lf 522448346657734692) (lf 8043618172535514284062) (lf 522448346657734692) (lf 522448346657734692)) (node (lf 1108007568621101254) (lf 1144034160575987796) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 2023651) (lf 6493893502061884063756) (lf 2023651) (lf 2023651))) (node (node (lf 34636696838159) (lf 8926462036) (lf 7231916398394055458848) (lf 34636696838159)) (node (lf 1432213954964701230) (lf 9371783753541599313964) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 17114587351) (lf 16845865059) (lf 17114587351) (lf 17114587351)) (node (lf 3326211) (lf 103363488759820) (lf 3326211) (lf 3326211)))) (node (node (node (lf 335877) (lf 3228009) (lf 990899679691046926) (lf 335877)) (node (lf 12416524455) (lf 1144001175226662940) (lf 122060556075056) (lf 12416524455)) (node (lf 14698520779) (lf 1144009971320422446) (lf 14698520779) (lf 14698520779)) (node (lf 66528037642341) (lf 1022408385615937568) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 96217938911371) (lf 1080950779503951877) (lf 1044938477575929876) (lf 96217938911371)) (node (lf 792729753094504590) (lf 1080983764853276700) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 15101206729) (lf 8486511182484352008250) (lf 15101206729) (lf 15101206729)) (node (lf 8523751535) (lf 108864268427334) (lf 8523751535) (lf 8523751535))) (node (node (lf 3825410069) (lf 1035926879268028468) (lf 7231844337501482516506) (lf 3825410069)) (node (lf 9002857885867424759972) (lf 1035914782559600670) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709622509769) (lf 8265123247394833252438) (lf 123709622509769) (lf 123709622509769)) (node (lf 958549) (lf 990873291277369356) (lf 958549) (lf 958549))) (node (node (lf 53328528793617) (lf 1144031961552699397) (lf 122058408460320) (lf 53328528793617)) (node (lf 13356277955) (lf 8265123224305089069100) (lf 13356277955) (lf 13356277955)) (node (lf 123710025179297) (lf 138003474382860) (lf 123710025179297) (lf 123710025179297)) (node (lf 3178773) (lf 999917873928011788) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 548871) (lf 3309861) (lf 122055320322062) (lf 548871)) (node (lf 29140078370853) (lf 123154362990688) (lf 999917875270189088) (lf 29140078370853)) (node (lf 1026932878649892996) (lf 8043591159733843034158) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1876195) (lf 1022401787740766228) (lf 1876195) (lf 1876195))) (node (node (lf 1646761) (lf 102258473926661) (lf 6789095454835348815892) (lf 1646761)) (node (lf 11745452171) (lf 918833285130780700) (lf 120960239239248) (lf 11745452171)) (node (lf 114912724033677) (lf 963869284357554228) (lf 114912724033677) (lf 114912724033677)) (node (lf 1080992018976014504) (lf 103365099675684) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 10805715085) (lf 1026915279751708679) (lf 122056125661206) (lf 10805715085)) (node (lf 11879702673) (lf 8043555122140730982430) (lf 11879702673) (lf 11879702673)) (node (lf 14698569923) (lf 8486466156383682871372) (lf 14698569923) (lf 14698569923)) (node (lf 508967238280806448) (lf 1022435875822960708) (lf 508967238280806448) (lf 508967238280806448))) (node (node (lf 120407194820747) (lf 1080966174210916410) (lf 103364428283930) (lf 120407194820747)) (node (lf 11511308765289616048152) (lf 1008893186003435550) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 122610245001371) (lf 8855446081551400173658) (lf 122610245001371) (lf 122610245001371)) (node (lf 66528440164409) (lf 6789122472035066576908) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 1335435) (lf 3309881) (lf 7674566188674247294990) (lf 1335435)) (node (lf 8412526040113757855876) (lf 1080990363466727526) (lf 1044938478649671716) (lf 8412526040113757855876)) (node (lf 5436416071) (lf 8265060175009817395246) (lf 5436416071) (lf 5436416071)) (node (lf 9003074085041039229124) (lf 124805307432982) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 15944059559947) (lf 139646432673797) (lf 7969714097152671875092) (lf 15944059559947)) (node (lf 103915728511141) (lf 1035930175722176540) (lf 990906280519008326) (lf 103915728511141)) (node (lf 16040730823) (lf 9372026952319524274228) (lf 16040730823) (lf 16040730823)) (node (lf 2056431) (lf 124809335062566) (lf 2056431) (lf 2056431))) (node (node (lf 14161240211) (lf 963865983540641797) (lf 122057602236438) (lf 14161240211)) (node (lf 12550840499) (lf 9371729702649489375262) (lf 12550840499) (lf 12550840499)) (node (lf 4353827965996922093590) (lf 1144026463994839116) (lf 4353827965996922093590) (lf 4353827965996922093590)) (node (lf 8892402629997261095088) (lf 124809335472216) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 17594132414476) (lf 1144026464598868044) (lf 1044956070164627482) (lf 17594132414476)) (node (lf 1126003273486385306) (lf 783720901215895596) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 15101321431) (lf 1035951067651424352) (lf 15101321431) (lf 15101321431)) (node (lf 69826908110910) (lf 792710504392294412) (lf 69826908110910) (lf 69826908110910)))) (node (node (node (lf 122887) (lf 3293511) (lf 7674674275065304383502) (lf 122887)) (node (lf 2751782949) (lf 774706000279355420) (lf 882808892869345328) (lf 2751782949)) (node (lf 14564335817) (lf 8855419035764380090414) (lf 14564335817) (lf 14564335817)) (node (lf 9076870068535266394310) (lf 103364428587034) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7527046280383705464964) (lf 963857190602063902) (lf 999895884231999508) (lf 7527046280383705464964)) (node (lf 34637904994343) (lf 131948912214044) (lf 34637904994343) (lf 34637904994343)) (node (lf 1712209) (lf 8043744288718243676218) (lf 1712209) (lf 1712209)) (node (lf 7315693613) (lf 1044959919931719728) (lf 7315693613) (lf 7315693613))) (node (node (lf 98966248267908) (lf 1144009971319816199) (lf 120960238354454) (lf 98966248267908)) (node (lf 101716973740197) (lf 8855274911780210950174) (lf 101716973740197) (lf 101716973740197)) (node (lf 66526426882133) (lf 123153356161108) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056403) (lf 990869992742436876) (lf 2056403) (lf 2056403))) (node (node (lf 122606352326799) (lf 139646903238740) (lf 999895885037305888) (lf 122606352326799)) (node (lf 1548473) (lf 981879282807242796) (lf 1548473) (lf 1548473)) (node (lf 9371954918371161194654) (lf 1022405085738827788) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3260681) (lf 122058408296460) (lf 3260681) (lf 3260681)))) (node (node (node (lf 335897) (lf 3252619) (lf 990906276760911886) (lf 335897)) (node (lf 15637749925) (lf 981879282806915100) (lf 1044938479991849016) (lf 15637749925)) (node (lf 1663115) (lf 8486340042399976734772) (lf 1663115) (lf 1663115)) (node (lf 66527500738601) (lf 103364831240224) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 6420178585566483398790) (lf 86870345056286) (lf 1044916484390240276) (lf 6420178585566483398790)) (node (lf 1071953480082833550) (lf 123153356161052) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 16174948497) (lf 9371972912422530613306) (lf 16174948497) (lf 16174948497)) (node (lf 8523735087) (lf 124809066807384) (lf 8523735087) (lf 8523735087))) (node (node (lf 5973155865) (lf 98964099989511) (lf 990879889286758426) (lf 5973155865)) (node (lf 9002857885867424645268) (lf 8043744273325080887326) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123159866687640) (lf 9371927891819419615318) (lf 123159866687640) (lf 123159866687640)) (node (lf 7852433461) (lf 120955674476556) (lf 7852433461) (lf 7852433461))) (node (node (lf 87046200935750735069642768) (lf 1008926169741606917) (lf 122056528609312) (lf 87046200935750735069642768)) (node (lf 8338874188302428700867) (lf 8412724198492798189612) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709890961617) (lf 124804099391502) (lf 123709890961617) (lf 123709890961617)) (node (lf 3326229) (lf 6051198666989325418510) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 286739) (lf 3260711) (lf 6493947546356924235790) (lf 286739)) (node (lf 88255274378863047984037892) (lf 1144037459715145824) (lf 846768000416923684) (lf 88255274378863047984037892)) (node (lf 98531217821732469624815622) (lf 9371756733043346669614) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876069) (lf 792714904921833492) (lf 1876069) (lf 1876069))) (node (node (lf 1812045835) (lf 112159246352412) (lf 7674539170375017906196) (lf 1812045835)) (node (lf 1417261) (lf 1008905279020367900) (lf 14899970236) (lf 1417261)) (node (lf 121509793800333) (lf 9371927873127721943092) (lf 121509793800333) (lf 121509793800333)) (node (lf 909387) (lf 1022425978070679588) (lf 909387) (lf 909387))) (node (node (lf 14027071633) (lf 1035922479140667399) (lf 87965091233814) (lf 14027071633)) (node (lf 16174686381) (lf 8855211861385427648542) (lf 16174686381) (lf 16174686381)) (node (lf 48933972369429) (lf 981896877006602316) (lf 48933972369429) (lf 48933972369429)) (node (lf 16175194289) (lf 1022431477910601798) (lf 16175194289) (lf 16175194289))) (node (node (lf 837756402512576650) (lf 1144016568389681159) (lf 972880883940524058) (lf 837756402512576650)) (node (lf 1515673) (lf 1026907584512950302) (lf 1515673) (lf 1515673)) (node (lf 9224362949183415074970) (lf 9371972930014716657754) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 545000433883217976) (lf 7674566187574735667212) (lf 545000433883217976) (lf 545000433883217976)))) (node (node (node (lf 1597603) (lf 3309887) (lf 846766899428884494) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 1144040757645852679) (lf 6789194543922755797030) (lf 88859811084653856798556166)) (node (lf 5973286981) (lf 1008901980485746734) (lf 5973286981) (lf 5973286981)) (node (lf 9003074083391570215076) (lf 12617277462) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 24740957921293) (lf 774706006252159006) (lf 6493992585651732906004) (lf 24740957921293)) (node (lf 130304007577741) (lf 112155823800348) (lf 122060556337232) (lf 130304007577741)) (node (lf 14966939847) (lf 8043699252721969889338) (lf 14966939847) (lf 14966939847)) (node (lf 1859755) (lf 103365904982064) (lf 1859755) (lf 1859755))) (node (node (lf 29139004497941) (lf 981880385204600878) (lf 122058139172886) (lf 29139004497941)) (node (lf 1466531) (lf 8264952079822667284510) (lf 1466531) (lf 1466531)) (node (lf 135804653084887) (lf 1035945568885194836) (lf 135804653084887) (lf 135804653084887)) (node (lf 811091) (lf 15235530972) (lf 811091) (lf 811091))) (node (node (lf 18144022454287) (lf 123154228576340) (lf 990882088712699936) (lf 18144022454287)) (node (lf 12685107373) (lf 8043591158634331406380) (lf 12685107373) (lf 12685107373)) (node (lf 15101321375) (lf 1144037459111116896) (lf 15101321375) (lf 15101321375)) (node (lf 2089201) (lf 990888684440387596) (lf 2089201) (lf 2089201)))) (node (node (node (lf 1171591) (lf 3342673) (lf 103363622977550) (lf 1171591)) (node (lf 3288670245) (lf 86867055984668) (lf 120958896963632) (lf 3288670245)) (node (lf 1663051) (lf 8855446057362144362542) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 1022431474957811738) (lf 1908841) (lf 1908841))) (node (node (lf 25840603766799) (lf 1008893184392282117) (lf 990893083023835156) (lf 25840603766799)) (node (lf 4058562945784431853606) (lf 1008923970718318620) (lf 4058562945784431853606) (lf 4058562945784431853606)) (node (lf 62128917192777) (lf 8855401027962940342330) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175177957) (lf 1022431476971077688) (lf 16175177957) (lf 16175177957))) (node (node (lf 10256777031044749778950) (lf 963869285229969460) (lf 1044953867785797654) (lf 10256777031044749778950)) (node (lf 103916265447589) (lf 7896125284738862252062) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526963769429) (lf 125352379449428) (lf 66526963769429) (lf 66526963769429)) (node (lf 1728691) (lf 6124985642184786214924) (lf 1728691) (lf 1728691))) (node (node (lf 122056529404058) (lf 1035945568885194757) (lf 7969822190140798730272) (lf 122056529404058)) (node (lf 12416589985) (lf 1144008871808499756) (lf 12416589985) (lf 12416589985)) (node (lf 6510280736) (lf 1022418279878557708) (lf 6510280736) (lf 6510280736)) (node (lf 3244301) (lf 122055186432012) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1253511) (lf 102263507337223) (lf 8560262105793049591822) (lf 1253511)) (node (lf 8560118009301034123428) (lf 94566053412892) (lf 990910677626060856) (lf 8560118009301034123428)) (node (lf 44535388921869) (lf 918833288083767348) (lf 44535388921869) (lf 44535388921869)) (node (lf 108807751488355205487591464) (lf 1022425977802244128) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 3288473615) (lf 1144001175697211422) (lf 999913476418306068) (lf 3288473615)) (node (lf 62125695688745) (lf 125352379449372) (lf 62125695688745) (lf 62125695688745)) (node (lf 123709085556881) (lf 1080966173204283450) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175194287) (lf 14899708003) (lf 16175194287) (lf 16175194287))) (node (node (lf 12416458905) (lf 1144013269854748679) (lf 990882088310046746) (lf 12416458905)) (node (lf 135252279705766) (lf 8855401012569777553438) (lf 135252279705766) (lf 135252279705766)) (node (lf 1794139) (lf 1008923972329013334) (lf 1794139) (lf 1794139)) (node (lf 8523817079) (lf 6493947545257412608012) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805829777) (lf 1035947767908483077) (lf 7969876233336327274528) (lf 10805829777)) (node (lf 55531042054213) (lf 8855464070661142249516) (lf 55531042054213) (lf 55531042054213)) (node (lf 123709890896033) (lf 1022413881966198798) (lf 123709890896033) (lf 123709890896033)) (node (lf 3277079) (lf 7305577264003856629774) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1138821) (lf 3211569) (lf 990876589946519566) (lf 1138821)) (node (lf 125906229436579) (lf 1080989262411497479) (lf 8560081973902582349860) (lf 125906229436579)) (node (lf 15503794375) (lf 8264979110216524578862) (lf 15503794375) (lf 15503794375)) (node (lf 4280131069392286416932) (lf 138001326964756) (lf 4280131069392286416932) (lf 4280131069392286416932))) (node (node (lf 11476770955) (lf 125353386082332) (lf 8559982885914686996500) (lf 11476770955)) (node (lf 3984712917445207425036) (lf 98964099989532) (lf 122059749982270) (lf 3984712917445207425036)) (node (lf 8117504253868195217548) (lf 8486529193584326639668) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 614443) (lf 124809469263908) (lf 614443) (lf 614443))) (node (node (lf 1543675923) (lf 1144008872278605868) (lf 120957016735766) (lf 1543675923)) (node (lf 8855234388183685070992) (lf 6862972508620426952734) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 522464291522641940) (lf 8486529206778466173004) (lf 522464291522641940) (lf 522464291522641940)) (node (lf 132507057856689) (lf 1044959921408114758) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 981886983751221386) (lf 1008918475777507404) (lf 120956614328346) (lf 981886983751221386)) (node (lf 34088820228122) (lf 9371981904228622581790) (lf 34088820228122) (lf 34088820228122)) (node (lf 15034196186) (lf 1080983765390327898) (lf 15034196186) (lf 15034196186)) (node (lf 2089211) (lf 8560009903114404757516) (lf 2089211) (lf 2089211)))) (node (node (node (lf 172037) (lf 3227973) (lf 990883187016384526) (lf 172037)) (node (lf 11745435815) (lf 1144046255204073477) (lf 8560118003799113007142) (lf 11745435815)) (node (lf 7047159881) (lf 8043744282121173909550) (lf 7047159881) (lf 7047159881)) (node (lf 4353927054535982596134) (lf 124809065988118) (lf 4353927054535982596134) (lf 4353927054535982596134))) (node (node (lf 80999653353768227677749252) (lf 810734803271188510) (lf 747678906165018644) (lf 80999653353768227677749252)) (node (lf 130304812884109) (lf 1080976068271767580) (lf 130304812884109) (lf 130304812884109)) (node (lf 16040648847) (lf 9371864826031473524794) (lf 16040648847) (lf 16040648847)) (node (lf 9224444023323630321834) (lf 882802290632196144) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 83417800140907063963435012) (lf 1035923578652311557) (lf 127555966140438) (lf 83417800140907063963435012)) (node (lf 1482805) (lf 9371756724247253647390) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571270) (lf 1008926169741606996) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007267) (lf 127558584352872) (lf 2007267) (lf 2007267))) (node (node (lf 34636831121423) (lf 126450682986501) (lf 999890387479085088) (lf 34636831121423)) (node (lf 69823216705583) (lf 7896044227642150830124) (lf 69823216705583) (lf 69823216705583)) (node (lf 122610245099679) (lf 1080990362460094566) (lf 122610245099679) (lf 122610245099679)) (node (lf 3162371) (lf 828739301411323916) (lf 3162371) (lf 3162371)))) (node (node (node (lf 204807) (lf 3277145) (lf 120955809021966) (lf 204807)) (node (lf 7046832169) (lf 1026907583170199580) (lf 990906279042613296) (lf 7046832169)) (node (lf 6107521091) (lf 1035923579860729902) (lf 6107521091) (lf 6107521091)) (node (lf 66528037642343) (lf 138003474497562) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9961448981879765196806) (lf 1026907585385365534) (lf 936852086518841364) (lf 9961448981879765196806)) (node (lf 97318524477583) (lf 117655797940252) (lf 97318524477583) (lf 97318524477583)) (node (lf 101553901350691461164236816) (lf 8486484160886587736122) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 15906676909) (lf 124809469427768) (lf 15906676909) (lf 15906676909))) (node (node (lf 2214797335) (lf 1008905281503756340) (lf 6493974574551758274586) (lf 2214797335)) (node (lf 134702591025301) (lf 9371864810638310735902) (lf 134702591025301) (lf 134702591025301)) (node (lf 66526963769417) (lf 1144040757645852756) (lf 66526963769417) (lf 66526963769417)) (node (lf 8121131109) (lf 666609714825691148) (lf 8121131109) (lf 8121131109))) (node (node (lf 1318945) (lf 117655797940229) (lf 103364830937120) (lf 1318945)) (node (lf 103366442483872) (lf 8486466138791496826924) (lf 103366442483872) (lf 103366442483872)) (node (lf 15101321437) (lf 1022431474018287628) (lf 15101321437) (lf 15101321437)) (node (lf 3244303) (lf 990900779068473356) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1253509) (lf 86870344319004) (lf 828743699054903316) (lf 1253509)) (node (lf 3959808043) (lf 95663149137948) (lf 1044957171689521208) (lf 3959808043)) (node (lf 360330306353922060) (lf 1008905279020630068) (lf 360330306353922060) (lf 360330306353922060)) (node (lf 132506789404841) (lf 124809335013408) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5435957261) (lf 810742499852582956) (lf 1044956069761974292) (lf 5435957261)) (node (lf 11215841098488869093392) (lf 1144040757645852700) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5839167571) (lf 1008918473160163404) (lf 5839167571) (lf 5839167571)) (node (lf 2089199) (lf 124807723647038) (lf 2089199) (lf 2089199))) (node (node (lf 32437673631771) (lf 963872580610506759) (lf 846773497304055834) (lf 32437673631771)) (node (lf 16510238886) (lf 8412697169198452523038) (lf 16510238886) (lf 16510238886)) (node (lf 50033282596890) (lf 1026938370838528086) (lf 50033282596890) (lf 50033282596890)) (node (lf 8523800663) (lf 7305604284502109274124) (lf 8523800663) (lf 8523800663))) (node (node (lf 2617548835) (lf 1144034160575987717) (lf 990900780410650656) (lf 2617548835)) (node (lf 97926681115941660810297348) (lf 1035922480349102124) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101272225) (lf 1022425976594284558) (lf 15101272225) (lf 15101272225)) (node (lf 3211553) (lf 720654007852515342) (lf 3211553) (lf 3211553)))))) (node (node (node (node (node (lf 90119) (lf 3195173) (lf 882783596853772302) (lf 90119)) (node (lf 8338730055520019054755) (lf 1035951068523839584) (lf 999913477223612448) (lf 8338730055520019054755)) (node (lf 8412634141899923931268) (lf 6862999539014284247086) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 843875) (lf 124809469083662) (lf 843875) (lf 843875))) (node (node (lf 1646737) (lf 98964972404764) (lf 1044916484389912596) (lf 1646737)) (node (lf 11611234443) (lf 1080959575597105180) (lf 120959433932868) (lf 11611234443)) (node (lf 121509793849485) (lf 8043744285419708792884) (lf 121509793849485) (lf 121509793849485)) (node (lf 8855486620552901755048) (lf 1022408385884373028) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10805715087) (lf 963864887183458348) (lf 84666556301334) (lf 10805715087)) (node (lf 11879702701) (lf 6862963501421172195358) (lf 11879702701) (lf 11879702701)) (node (lf 14698602707) (lf 1144026463994544204) (lf 14698602707) (lf 14698602707)) (node (lf 62129454063665) (lf 127558583386174) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 102815008776339) (lf 1035930177937129530) (lf 828746997992718362) (lf 102815008776339)) (node (lf 1405189058262892568) (lf 8412724190796216795166) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 121510733439131) (lf 9372026971011221946454) (lf 121510733439131) (lf 121510733439131)) (node (lf 16577781975) (lf 8559982881516640485388) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1335431) (lf 3211577) (lf 846764700405596174) (lf 1335431)) (node (lf 8412490009117514285188) (lf 1080990361923141637) (lf 972880884611612708) (lf 8412490009117514285188)) (node (lf 8486466154191170060422) (lf 918829987132964910) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108474179749) (lf 124809334915092) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 11476885643) (lf 131948911755271) (lf 720657308400746516) (lf 11476885643)) (node (lf 103915460059301) (lf 981886979388424220) (lf 7969930296323065118788) (lf 103915460059301)) (node (lf 14966989003) (lf 1035926878395613236) (lf 14966989003) (lf 14966989003)) (node (lf 1941707) (lf 1022424878693253158) (lf 1941707) (lf 1941707))) (node (node (lf 12013707411) (lf 837765192095219719) (lf 103365904564246) (lf 12013707411)) (node (lf 3959840803) (lf 8486285987109820284958) (lf 3959840803) (lf 3959840803)) (node (lf 48934106488855) (lf 9371981929517390020684) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175145137) (lf 124809469624400) (lf 16175145137) (lf 16175145137))) (node (node (lf 18143888187405) (lf 1080976068271767559) (lf 990906277566218266) (lf 18143888187405)) (node (lf 103916399583387) (lf 8043564137036567134252) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101321435) (lf 1026943868396666976) (lf 15101321435) (lf 15101321435)) (node (lf 69826908110910) (lf 990883186882166796) (lf 69826908110910) (lf 69826908110910)))) (node (node (node (lf 1351813) (lf 3211591) (lf 999895883829346318) (lf 1351813)) (node (lf 15503581351) (lf 139646903238776) (lf 990893084902883376) (lf 15503581351)) (node (lf 14027399365) (lf 963865985822670894) (lf 14027399365) (lf 14027399365)) (node (lf 135805324288167) (lf 127558583386134) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 112711552868493) (lf 86870344761374) (lf 7231916391796985692180) (lf 112711552868493)) (node (lf 8707709974640019669132) (lf 123151745450012) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1071978771065159822) (lf 1080966172667183162) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 7584194605) (lf 124809335144496) (lf 7584194605) (lf 7584194605))) (node (node (lf 83572884127876) (lf 95666438078510) (lf 122058944577558) (lf 83572884127876)) (node (lf 522448346657734676) (lf 8264979101420431556638) (lf 522448346657734676) (lf 522448346657734676)) (node (lf 1108007568553951430) (lf 1026943867054456916) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023635) (lf 846754804666581004) (lf 2023635) (lf 2023635))) (node (node (lf 144132232251097102) (lf 8053751815) (lf 7674638256163890004000) (lf 144132232251097102)) (node (lf 1432213954964701214) (lf 8265060173910305767468) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 14967038111) (lf 1022395190134030348) (lf 14967038111) (lf 14967038111)) (node (lf 3178761) (lf 936852085981970444) (lf 3178761) (lf 3178761)))) (node (node (node (lf 204817) (lf 3260777) (lf 8560172033800502018062) (lf 204817)) (node (lf 15637749927) (lf 837764092583575580) (lf 972880885953790008) (lf 15637749927)) (node (lf 13758980235) (lf 7896044232040197341236) (lf 13758980235) (lf 13758980235)) (node (lf 62129454227529) (lf 1022413883174158368) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10671480971) (lf 1080950779503951879) (lf 936830091722735636) (lf 10671480971)) (node (lf 1071953480082866342) (lf 119854821228572) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 16174948553) (lf 1008908579166224442) (lf 16174948553) (lf 16174948553)) (node (lf 7584210991) (lf 114361826566224) (lf 7584210991) (lf 7584210991))) (node (node (lf 5972893717) (lf 1080962875541815348) (lf 7305631313796454940698) (lf 5972893717)) (node (lf 9002857885867424759956) (lf 1080950779504394270) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709622509721) (lf 8486484176279750525014) (lf 123709622509721) (lf 123709622509721)) (node (lf 958517) (lf 999880490532110348) (lf 958517) (lf 958517))) (node (node (lf 53328528777241) (lf 1144031962022789206) (lf 1044938478381236256) (lf 53328528777241)) (node (lf 13624713411) (lf 8412697176895033917484) (lf 13624713411) (lf 13624713411)) (node (lf 15101321425) (lf 124809469067276) (lf 15101321425) (lf 15101321425)) (node (lf 3195157) (lf 122060555780108) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 155659) (lf 3162407) (lf 1044913185855029262) (lf 155659)) (node (lf 55528894308389) (lf 1144037459110920197) (lf 122060555943968) (lf 55528894308389)) (node (lf 1630279) (lf 8264952088618760306734) (lf 1630279) (lf 1630279)) (node (lf 1892579) (lf 1022405086275698708) (lf 1892579) (lf 1892579))) (node (node (lf 7379454317793767374980) (lf 102263507337244) (lf 846761402273316884) (lf 7379454317793767374980)) (node (lf 12550758563) (lf 98961684070428) (lf 122059750867024) (lf 12550758563)) (node (lf 121510062301325) (lf 9371909858729212428340) (lf 121510062301325) (lf 121510062301325)) (node (lf 893003) (lf 124807187562532) (lf 893003) (lf 893003))) (node (node (lf 11879456909) (lf 1026915282100977708) (lf 792721498568917014) (lf 11879456909)) (node (lf 16174686383) (lf 8264916051025648255006) (lf 16174686383) (lf 16174686383)) (node (lf 14698569875) (lf 8855401037858544992332) (lf 14698569875) (lf 14698569875)) (node (lf 16175194345) (lf 124809335308356) (lf 16175194345) (lf 16175194345))) (node (node (lf 120409073901723) (lf 102263507845178) (lf 882808891392950298) (lf 120409073901723)) (node (lf 1515701) (lf 9371954882630858309662) (lf 1515701) (lf 1515701)) (node (lf 9224371956933029675210) (lf 1008926171352268890) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 66527500640313) (lf 846764700271378444) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1597579) (lf 3162431) (lf 990879888481452046) (lf 1597579)) (node (lf 1368103) (lf 126452763656294) (lf 990910676283883556) (lf 1368103)) (node (lf 5973286983) (lf 9371864819434403758126) (lf 5973286983) (lf 5973286983)) (node (lf 9003074085041039229092) (lf 124805575901206) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 24740957888523) (lf 139646903238684) (lf 990879888884105236) (lf 24740957888523)) (node (lf 97318390243469) (lf 1080966172666970140) (lf 990910678565584966) (lf 97318390243469)) (node (lf 14027382927) (lf 1144013269855305780) (lf 14027382927) (lf 14027382927)) (node (lf 1958091) (lf 124809469280294) (lf 1958091) (lf 1958091))) (node (node (lf 945853788618653843) (lf 963865986695086126) (lf 101159230963734) (lf 945853788618653843)) (node (lf 12148170915) (lf 6862999530218191224862) (lf 12148170915) (lf 12148170915)) (node (lf 122610110882003) (lf 981902372551442516) (lf 122610110882003) (lf 122610110882003)) (node (lf 974965) (lf 138003475005528) (lf 974965) (lf 974965))) (node (node (lf 15944663597068) (lf 117656670355540) (lf 6125057710773940551712) (lf 15944663597068)) (node (lf 9224218816401005428890) (lf 9371729710346070769708) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 140202833862871) (lf 9371981940512506298464) (lf 140202833862871) (lf 140202833862871)) (node (lf 17114783967) (lf 7231916387398939181068) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 188423) (lf 3342663) (lf 7969822180245194080270) (lf 188423)) (node (lf 3288670247) (lf 783713199668314140) (lf 891816092124102704) (lf 3288670247)) (node (lf 15638077641) (lf 981880384332185646) (lf 15638077641) (lf 15638077641)) (node (lf 9076870068535266394278) (lf 124807187480602) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 918828891447050372) (lf 963857187447488519) (lf 8560081965106489327636) (lf 918828891447050372)) (node (lf 26941189316623) (lf 8053751836) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843418185) (lf 8265105217603160948794) (lf 62127843418185) (lf 62127843418185)) (node (lf 893005) (lf 103366441852984) (lf 893005) (lf 893005))) (node (node (lf 10256524826167014998022) (lf 837768495663366196) (lf 122059749982230) (lf 10256524826167014998022)) (node (lf 103915996995749) (lf 837756400163045406) (lf 103915996995749) (lf 103915996995749)) (node (lf 66526963769431) (lf 1144037459110920276) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056371) (lf 999877191997177868) (lf 2056371) (lf 2056371))) (node (node (lf 122606218076303) (lf 139646433132551) (lf 8560081971703559094304) (lf 122606218076303)) (node (lf 12685025441) (lf 1008900880974118956) (lf 12685025441) (lf 12685025441)) (node (lf 1843297) (lf 1022407284762116108) (lf 1843297) (lf 1843297)) (node (lf 3293449) (lf 1044938477039058956) (lf 3293449) (lf 3293449)))) (node (node (node (lf 598057) (lf 3187075) (lf 999913476015652878) (lf 598057)) (node (lf 12416589993) (lf 1026915279751708700) (lf 120958627594296) (lf 12416589993)) (node (lf 14698504387) (lf 837768494790950964) (lf 14698504387) (lf 14698504387)) (node (lf 66528037642313) (lf 124807187529760) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1187857) (lf 86869471903751) (lf 990900779605344276) (lf 1187857)) (node (lf 1071952929991475342) (lf 1144037459110920220) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 123709085556937) (lf 8855473085556978401338) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175194343) (lf 14765490275) (lf 16175194343) (lf 16175194343))) (node (node (lf 10805780629) (lf 98965107179572) (lf 999887088541499418) (lf 10805780629)) (node (lf 12416606375) (lf 8265105202209998159902) (lf 12416606375) (lf 12416606375)) (node (lf 119311374549144) (lf 8412724221582542372950) (lf 119311374549144) (lf 119311374549144)) (node (lf 16443547829) (lf 122055186104332) (lf 16443547829) (lf 16443547829))) (node (node (lf 10625756950164884619280) (lf 1008926169741606919) (lf 1044923081460006944) (lf 10625756950164884619280)) (node (lf 1613893) (lf 1008900882584829996) (lf 1613893) (lf 1613893)) (node (lf 15101305049) (lf 1022405085873045518) (lf 15101305049) (lf 15101305049)) (node (lf 3162391) (lf 6124985643284297842702) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 548883) (lf 3309863) (lf 846761401870663694) (lf 548883)) (node (lf 88255274414891845003001860) (lf 1035953265466703877) (lf 6789194542823244169252) (lf 88255274414891845003001860)) (node (lf 12027736550504451858438) (lf 837765193840148526) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 57731139018789) (lf 1022413882368851988) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1812062219) (lf 8926167068) (lf 7969687075554907602964) (lf 1812062219)) (node (lf 24741897609229) (lf 1026919677798285340) (lf 127558114312296) (lf 24741897609229)) (node (lf 130305886822541) (lf 8486511179185817124916) (lf 130305886822541) (lf 130305886822541)) (node (lf 909355) (lf 1022431475628900388) (lf 909355) (lf 909355))) (node (node (lf 14027202705) (lf 1080958477495304236) (lf 882793492458504214) (lf 14027202705)) (node (lf 132503030833297) (lf 774706005379743774) (lf 132503030833297) (lf 132503030833297)) (node (lf 48933972254741) (lf 9371927886321861476428) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507191877809) (lf 1022435875957178438) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 981871590588432522) (lf 112159112200268) (lf 120958896783386) (lf 981871590588432522)) (node (lf 1531963) (lf 9371972897029367824414) (lf 1531963) (lf 1531963)) (node (lf 9224371956382669815962) (lf 8855473103149164445786) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 4464643554372395663416) (lf 7969714092754625363980) (lf 4464643554372395663416) (lf 4464643554372395663416)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 7305649321597894688782) (lf 7158066364012550996100)) (node (lf 10847144904496058220550) (lf 1144040758250029158) (lf 846773498109362214) (lf 10847144904496058220550)) (node (lf 7047028805) (lf 1080959575597416494) (lf 7047028805) (lf 7047028805)) (node (lf 1892455) (lf 124807723646998) (lf 1892455) (lf 1892455))) (node (node (lf 42333143965709) (lf 774706006386376734) (lf 846766899831537684) (lf 42333143965709)) (node (lf 103915460010125) (lf 963882476215304220) (lf 1044956073788506192) (lf 103915460010125)) (node (lf 13624729743) (lf 8265060181606887161914) (lf 13624729743) (lf 13624729743)) (node (lf 2056395) (lf 124807187660848) (lf 2056395) (lf 2056395))) (node (node (lf 46731190542357) (lf 981880382318559239) (lf 12616974358) (lf 46731190542357)) (node (lf 1466515) (lf 8486313008707584557086) (lf 1466515) (lf 1466515)) (node (lf 135804250415303) (lf 1080981565829988436) (lf 135804250415303) (lf 135804250415303)) (node (lf 679987) (lf 16846143708) (lf 679987) (lf 679987))) (node (node (lf 34636831121435) (lf 123151745449991) (lf 999889287967440928) (lf 34636831121435)) (node (lf 12685058221) (lf 8412526040109193527340) (lf 12685058221) (lf 12685058221)) (node (lf 140202833862815) (lf 9371981942711529554020) (lf 140202833862815) (lf 140202833862815)) (node (lf 2089185) (lf 999895883695128588) (lf 2089185) (lf 2089185)))) (node (node (node (lf 1368199) (lf 3178841) (lf 936852086116188174) (lf 1368199)) (node (lf 3825541157) (lf 963857187447488540) (lf 122058408591408) (lf 3825541157)) (node (lf 5167996995) (lf 1008901982096457774) (lf 5167996995) (lf 5167996995)) (node (lf 62129454243941) (lf 972862188551864346) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 81604190059559036492267526) (lf 1008893186875850782) (lf 999900282278576148) (lf 81604190059559036492267526)) (node (lf 4058499894839557275662) (lf 1026938369496236060) (lf 4058499894839557275662) (lf 4058499894839557275662)) (node (lf 12396644407632368042000) (lf 963872582892437562) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16175177933) (lf 1022435875017654328) (lf 16175177933) (lf 16175177933))) (node (node (lf 10256777031044682629126) (lf 981883680853491717) (lf 14899970070) (lf 10256777031044682629126)) (node (lf 103916265447573) (lf 8486421095098641645598) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332287332377) (lf 1144039658134208596) (lf 53332287332377) (lf 53332287332377)) (node (lf 9224480056518695862450) (lf 6493920523659648335884) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 999887088878043278) (lf 1035945570965700694) (lf 990893083829141536) (lf 999887088878043278)) (node (lf 1515697) (lf 8043744281021662281772) (lf 1515697) (lf 1515697)) (node (lf 6510215200) (lf 103363489062924) (lf 6510215200) (lf 6510215200)) (node (lf 3260685) (lf 1044912086343729164) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1384583) (lf 126452897726469) (lf 122060555796494) (lf 1384583)) (node (lf 1400875) (lf 1144008871808172060) (lf 999917876880801848) (lf 1400875)) (node (lf 42336231399437) (lf 9371864822732938641460) (lf 42336231399437) (lf 42336231399437)) (node (lf 108807751488355205353373736) (lf 1022431475360464928) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 5435957263) (lf 1144001175226662919) (lf 990910675210141716) (lf 5435957263)) (node (lf 62125695688721) (lf 1144039658134208540) (lf 62125695688721) (lf 62125695688721)) (node (lf 132505178579089) (lf 9372026955618059157562) (lf 132505178579089) (lf 132505178579089)) (node (lf 17114718439) (lf 15235530940) (lf 17114718439) (lf 17114718439))) (node (node (lf 14563942553) (lf 918836587491065914) (lf 747682204699901978) (lf 14563942553)) (node (lf 16510288050) (lf 963857189729648670) (lf 16510288050) (lf 16510288050)) (node (lf 6107578442) (lf 9371954913417183887446) (lf 6107578442) (lf 6107578442)) (node (lf 8121147495) (lf 6789095450437302304780) (lf 8121147495) (lf 8121147495))) (node (node (lf 123705863954577) (lf 1035947769988956250) (lf 990899680899006496) (lf 123705863954577)) (node (lf 55531042086981) (lf 1026915281094344748) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101304993) (lf 1022418280012775438) (lf 15101304993) (lf 15101304993)) (node (lf 3293463) (lf 990873291411587086) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1204357) (lf 3244337) (lf 999883789201260558) (lf 1204357)) (node (lf 99517413531813) (lf 125353252028516) (lf 846777896021721124) (lf 99517413531813)) (node (lf 14430036163) (lf 8486340039101441851438) (lf 14430036163) (lf 14430036163)) (node (lf 130307766132933) (lf 1022424877485293588) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 13624254603) (lf 126450682527749) (lf 6125039689778361270292) (lf 13624254603)) (node (lf 486415151055323148) (lf 1144013269854748700) (lf 120960775290942) (lf 486415151055323148)) (node (lf 8707800064226900869260) (lf 8855464075059188760628) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 495455339215929386) (lf 1044959919126413348) (lf 495455339215929386) (lf 495455339215929386))) (node (node (lf 1812111379) (lf 1144008871808172039) (lf 122056528363542) (lf 1812111379)) (node (lf 1466419) (lf 783713202218582046) (lf 1466419) (lf 1466419)) (node (lf 522465940991410196) (lf 8855464088253328293964) (lf 522465940991410196) (lf 522465940991410196)) (node (lf 16175177937) (lf 972891875365814352) (lf 16175177937) (lf 16175177937))) (node (node (lf 8043618172539877081226) (lf 1026932871938015239) (lf 122056125956122) (lf 8043618172539877081226)) (node (lf 32438948806682) (lf 1080950780041494558) (lf 32438948806682) (lf 32438948806682)) (node (lf 123160135155916) (lf 9372026973210245202010) (lf 123160135155916) (lf 123160135155916)) (node (lf 2056411) (lf 846766899294666764) (lf 2056411) (lf 2056411)))) (node (node (node (lf 303109) (lf 3260741) (lf 846773496498749454) (lf 303109)) (node (lf 15503532199) (lf 1144046255673950320) (lf 120957419634726) (lf 15503532199)) (node (lf 13490512069) (lf 8265105211006091182126) (lf 13490512069) (lf 13490512069)) (node (lf 4353900032388126785574) (lf 15235514390) (lf 4353900032388126785574) (lf 4353900032388126785574))) (node (node (lf 81000833945388945089052676) (lf 837756401035460638) (lf 990883187419037716) (lf 81000833945388945089052676)) (node (lf 6936768500368374268044) (lf 112158239719452) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040845455) (lf 963872580610719802) (lf 16040845455) (lf 16040845455)) (node (lf 1941613) (lf 1022424879364341808) (lf 1941613) (lf 1941613))) (node (node (lf 83418980732527781374738436) (lf 1035923580867362862) (lf 14764458006) (lf 83418980732527781374738436)) (node (lf 31339638579237) (lf 7527109338470707314718) (lf 31339638579237) (lf 31339638579237)) (node (lf 999917878962176198) (lf 1035947767908483156) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 2007251) (lf 5903597691702104670220) (lf 2007251) (lf 2007251))) (node (node (lf 17044242358287) (lf 126452763508820) (lf 6789194540624220913696) (lf 17044242358287)) (node (lf 69823216705567) (lf 8412553061706957799468) (lf 69823216705567) (lf 69823216705567)) (node (lf 17114587355) (lf 9372026979807314968678) (lf 17114587355) (lf 17114587355)) (node (lf 3195139) (lf 7231952416195958210572) (lf 3195139) (lf 3195139)))) (node (node (node (lf 335879) (lf 3293529) (lf 122055320649742) (lf 335879)) (node (lf 7046897705) (lf 1035914782559158300) (lf 999913478297354288) (lf 7046897705)) (node (lf 6107521035) (lf 9371981913024715604014) (lf 6107521035) (lf 6107521035)) (node (lf 62129454243881) (lf 124809469181978) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 96217938927759) (lf 1035914782559158277) (lf 972880883537870868) (lf 96217938927759)) (node (lf 131403519221927) (lf 1144031961552699420) (lf 131403519221927) (lf 131403519221927)) (node (lf 15101206733) (lf 8855419042361449857082) (lf 15101206733) (lf 15101206733)) (node (lf 15906480301) (lf 12617277502) (lf 15906480301) (lf 15906480301))) (node (node (lf 3825410071) (lf 1008905281637974068) (lf 6789122479731647971354) (lf 3825410071)) (node (lf 103915996881045) (lf 963857187447930910) (lf 103915996881045) (lf 103915996881045)) (node (lf 103971162662587912732344344) (lf 131949449314388) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8121131093) (lf 7231790286609372577804) (lf 8121131093) (lf 8121131093))) (node (node (lf 18144022470673) (lf 117656670634070) (lf 936852087324147744) (lf 18144022470673)) (node (lf 1597507) (lf 8855401020266358947884) (lf 1597507) (lf 1597507)) (node (lf 123710025212065) (lf 1022435872064864268) (lf 123710025212065) (lf 123710025212065)) (node (lf 3260687) (lf 990906276626694156) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1384581) (lf 94566925828124) (lf 103364025303060) (lf 1384581)) (node (lf 3959775243) (lf 963865983540641820) (lf 14765490238) (lf 3959775243)) (node (lf 486432745389113356) (lf 1026919677798547508) (lf 486432745389113356) (lf 486432745389113356)) (node (lf 132506789388489) (lf 138003474546720) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 3288604689) (lf 837764097616855084) (lf 1044957169273602068) (lf 3288604689)) (node (lf 11216124826914795126824) (lf 131949449314332) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 6107603027) (lf 1026932871938080844) (lf 6107603027) (lf 6107603027)) (node (lf 17114718383) (lf 124808529051710) (lf 17114718383) (lf 17114718383))) (node (node (lf 50029859676187) (lf 981886982274367546) (lf 792718200973688858) (lf 50029859676187)) (node (lf 1515577) (lf 8486484145493424947230) (lf 1515577) (lf 1515577)) (node (lf 50033282596890) (lf 8855473100950141190230) (lf 50033282596890) (lf 50033282596890)) (node (lf 7986798679) (lf 7674539165976971395084) (lf 7986798679) (lf 7986798679))) (node (node (lf 11208532131) (lf 1144034161046044762) (lf 999907979665391648) (lf 11208532131)) (node (lf 97926681115943860034904068) (lf 9371981911925203976236) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15101206689) (lf 1022431474152505358) (lf 15101206689) (lf 15101206689)) (node (lf 3244321) (lf 792711602964185102) (lf 3244321) (lf 3244321)))))))
set_option maxRecDepth 524288 in
private def p37576 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e322b6c56d271a15b49818c9312de25ac0bd8187271e4eec65786fd27621e0c9e1cc8d277b14142bc53bba606324c0bd93bd27754f06653877b0f494efe36c87baa77b1e8437086ed0dca1af46098cab26f203ac39184c68adb4c0c64987a10d620a2c609856d02f61a1465786ed27771e949dcc7310af14ede2a5852a8adb15b464692cd07464db41e581d48adb4c0c2b652cd8f424b322b6cc991906152c29085690b3a4ae22b4c569011615b2981c7a112de25ac0c785970eaa4c0c9dac7a107614ece3d08684a7631e843d953af8f42063c9c345458f160df229fc5450e8e14fa9d6c6f30d794eae2368469006d4ea63bd93a78dd21e9a320c6070c814e9630786f9084a1e1c329538b88c24e2a9d1c76519054e8613382610c5d4e7e307861304914e762389398a73702a40c8939988de00da9cbc28525ad119e2338463006d4e560198196a7270ed496b53918e621e929c7c6110c2600da9c6c7a106660ec29c3c5070b7a165a9b2c77d0f494d8e9bf8ca70c1e4d949b1828505162ee49c3937d0ee61df4326842519194e1e60982f30d8e1b949c2c6550e154d8e96b936326ca1e84307938d0dca0ed45dc870b0caa4e1430787a126ca25bc4b58333048a091c3c483b1182619341e084211676061c0c58036a70b1b941179386a6c74b5c9b19384a71b1afc36286bd08c231d29c5c6df26814e260bf8a9ca70f4dd49c2c24718254e0e37287a6a7031b6c35e537f8ef64df637287a4a6f303ac9bbc28b05d54db63c58376a6cb08bc4b7896b0d421aac35686b10dc24d9413382610dfa32bc9bc937f27024ddc637937d17724e0c60983c104f22cec11f823b0666329c9b683b10c0e324c0c3818b006e18f434f845918ea1bcc6558657194210043185383847a4d929bbd37f0dfa32bc9b283bd26ed4e069b286fd195e4dfc35886a10da21b0c5dc8cab23f61bd41da8c13077a31ba9bfd3650dfa32bc9bc86e10f4d4df61da91faa6f71d542a353798ef608fc6535377847a304a9bac27905e60b529b9c6b10d5a0ea29b5c31505814d969b2936b048a329a9b8c6570c794dae9b586fd195d4dbe283878b0b7a151a9b6c6b10d5a0f041de8b3b18de063c1d8536b8ef61b843d2536983c22a729b2c70126c94d9e2f881d8a6cb25bc37c8248a6c70bcc1da8bb8a6c309f41de82d8a6bf0e2c038935d90561f3643587cca6b70cdc1bb436d808e09840ff822886c70d8c3a0836c8193010c15880c8a6b31f9c9abc8710ff94d562838590a6a704a4093875680cb01a4032809501794d4619683a8a69f0cac1bb4145808a0cac19b8144a57b1e2495e45358e921d5429e452f8a5e14d43ab51dba3b646fc12f91cea3b7096c12e91daa69b01140b8808ea6971dbc1b3534983fe089a9a3c36706c61dbc1368688a403015c1408283049147ee1318261058147c68f89201085647ea8f8c431086e47c29a2c20505254d0e25a9343084e12ac1f2849aa68710fc220849aa6831e8414286bca67f05e42289336a67b1be499dc4610d7946be1278255235d4ce602182bb0922033299bc05704ca023a99ac12502894cce12d8384a66304940b88144a65f0a0436f932d88ca1af229cc53b0a721d5a995c72509f14ca602c8445011d4c9e0219322a64b0adc98e5323824a0d640a25321a63a032c36f82c0a63f113c392868aa63b010c064480790e2201a98dc3d50796492a98cc013000e000403884110f8e2116437884489df13bc0475317873e1cdc2be5315889e023a989c18f26014ba63cf85a725d14c4696d869d09014c3e041856aa61713f42a58528a58b1c042654a2d8312063401b457fa58a365c2bf8b99145a36fa972c335072608ec1ba4a2da5ca06240c6818f19de11ac98585c10b9e28b451492ff18b603ac38084c709961104986930f011e138c2d1530f847a0c2c176530d83e60762985c5c10f3e28b4514858f0a1a00dc95183bd18b64c2607587010512090417753078b9e168a972c79f0b824b942e085071afe1df43d286ed18b603ac0ed53058eaa165a981c28f05224afe95f8596a6031e8414283b507594b6e36992daa5ff0ef497152c59b7e4b1457c52d38c0a1dac36692d2a5fb13fc97dc13b0a354b165168d5909fe15dc2bc869502f606043d28cef0ee61e8419983b106fa0a3c14592c4a5f30cb41b552f78a96174a316c60d0c594bd63f9886d0fb94bce3c58756a5e31e7c2328594a5971e7c96552ef82fa4bb613d839ca5c3084409d90b6a5a30ccc3ab457f9b7e15fc9688cef077e4b82975c79f0a0e16e4974c46b0b1d4b9e3cf85070b724b962358596a5a34b4496b828b18b64b8e37687aaa5af1e8419983a8a5a31e8496b457f9b7e15fc1e083bf18b633bc199828b07661e841d88af9194a05ec0f092d08aff36fc2bf879f0f42365c67792dd83064b722bfcdbf25c233bc3d487ab06661cc43be86950dda35fc62d828b076205ec2bf8d970b722be40f083d323d94b8657c92df82fa4b761cd87330f514b6e05d82a0a5b30c841cc52d78782316c96ac33305160ea2969c2110c394b460d5813b1ab14b3e225868a8743060c13e85790e6e0e82966c33307554b2e23585070b2d4b2627f8576a58f060c1ce52c586ee099412452c38b2a1d541d752c18b2a4afe286850f006d4af630786fb048e194a342c7850f651a0e341808d0d09) (ReplayFast.packedGroup 6 0x332068c04301a105260228148829b01140a6462f8c1a18ba319c60d0c65194630786508c9f183c327464d8c1e1932112c047044908b6023822c8453011c114422b808e08aa203c049080d1016024840488170124205440980921022206c04908190ea63d083a887571e841d543ad8f420eb2318c60d0c6118d63068634a83f1b64a0f53e78f3e4f9a9cfc057273d1ef63de801aa89b10b4a0940a581da028c05286bca89701c409e87e70f9151262c2819887d7109c30883eb0ead511e35a8291051e1d5ca22c5090a1600daa21c6e90c790ba602a805705d151063668211053550fe19985448f5b1bac3bd87aca87b184c35a8229058550ee2d88540a8733f4c87481a723d550de221844907d950d60d081a71f0550ce3798461098d50c6a01803104920df28b2d0fb034e3f9a88bd1b721620d0c8ec4feba0223cfc0d28feaa05740ac88b81bf22c950be8b6911d037e40baa16c023004a065aa14c3bd285150ae18a82c8a8531bb4280542782ca4d7aa12c315050a0b0aa11cf8f211d456e0d28e48a143457485081a51f15427e13e92d89f13456c7c481a5213d43b615186bc9faf43b47eb81a723dd3e3e7bc8f8f034a45827bcc1a1034e3de2298c5310ead508611782e6a83f010c023830905020b0aa0ec2111d1d506e1268eb0a83304e49af54178dde193aa0ac6e90c751f2e43687cb00e1504e26d93efa7de01c2a08c7630d9218141b482090c35503e42b87ef90de1fba9fbc17527ed50360f693fda7fa1fca42cc8590fcf21c43f3540b8ffe07c2a04c82110c21f82a03c11d02a15016181838b26af20a440f47d3a6ae1f4aa01c05706f950063b58738a7ff1fec3ecc86f0fb14ff643687fea7f721c43e953f982ee4fde089808ea7eb015c1bc53f3822a023a9f8c79f0b391f3603887cd10b94fbe9f787ca90b7216c9f7c86d10a14fae02a82ee901321b44044a2594462894047419b82f2023a0ccc19b005606629e0c31b0632023a98bc309258f1bd4175496da7ce165435e850f0a1a0a1c141803692d307842eb486586760ce423347c3822e023a33ac181262d140e18382e687630c1c175420b8d7e1aa435083b1195e4f04637820b1926140c65586d70e421b6436a8c751772328422c827b0c0a1a7c3768c130cea2cec07582ea8ceb0efc9634503876232bc37293c118de1aa435087a50f564fa43b983bd194e304c12382e707ae0dea105c3b1195e1afc35186a104162ee436e86d90dbe32846558c750c0a1d8c37293eb191a320c1fb86190caa195c6538787084a1932280c7a708f71ccc1cc420b876232bc9e08c6f04f61afc4b6896919061d949f786950d261b943748cab0dae1b5463a8ca107ee11ec30c861d090203f421d8259041602cc33a886510d221b443088510f9e1f0c26d80710aae1464280850300354fbe1d88caf278231bc35386a527d632349f7873307320e7c1df817b270e2cea9f7c3b10f4a32ba9f5c3b126ca32ba1d8c3b1192616fc9f553ed8e160bc417343b1876231bc9f585cb0b8a2cec646818327794fae35286a10d094f5e2828576a787060c2bd43b1a7ae324c1d885cb16764e249eb8c93076217149e153d787624f042df8caea7834f5c9cccc1327821a8414587a106660ea49f48ca7048e1e249cc82e6a7d31dec9f2c6e90f494f069e093e4a7cf1acc3a88594a7cb4f5c60993e385164e329f0c46b0d794f060bd93d718260a2c1d887a112de25ac9c88c930b1a064c0c8938f0d7a1b8437d93c0a7af1bb49eb87aaa6e70ccc9b953df89c213129cec46109354b0e225808e875f1e8496083af25860ce419d939ca7bb20049edc7cd00e14b063d086bb051e0a44960482990da20a29ebc3c116761bb49eb936519194f5e2e383b0905b218441653cb8a0a14aa9e3c6490d114e661e48374a6c71b647f0c46b275915b63d0875506720cec9cc859687631e844b7896b2796324c9eb856d07621d5419c833b273a165a2b6d3cb192615b49b1859918ea17cc2fb85ef153a25ac4b6896902f6063c0c98b3b278e1ee41da83d1079a32ac5dc80cf017606bc7cd8fb71f863f947f0816302020be421c935ea78f4f1c94053d78ada4f2c64993630b3231d454e87a112de25ac35d8285051e0a445dc80cf257e02ec1d38fcca6c74f2c64987a112de25ac9b186bb051e0a442c9858f03224f462868036a6c715b49e58c930f4225bc4b593d127ae0ea49ed858f0e8e1edc3dc83cd195e32ac9b18374a7b74f2c2358c92a7af1e843aa83392736163a9e8c7a10b221d541d853cb953a4f4465793cb02f605fc59d856d259a4f5c2fb81d701d6304c37687a50efa0f3464693d986664db29ebd3cb153a05fc59d817b0ada0ed45dc87b907a20f4c655926503ae0bcc0758c12a7ab1e8414583aca7a70a2c35e53d18f6e15b29e7c7b7195d4f3607584c6a79715b43db8caf272315ec2bc869527214c163d0819308e24c149e4c7a10522064c1d753c5810e022c0fd5369884a4af22b6c56d167632649b493c4a7771bcc9a05369a6d215b459d8c9912da25a49e383d307a20f348ec93bb23994f1e3d092d518260f04657833326e61a1296ac7a125a94f162b68b3b19322a740f091ed07a64a029ddc25b0bae1754081843902da4d76038935d071915b62b68455277605ec0c7857b19254eee35d938c8adb15b4981c2910316)) (q (ReplayFast.packedGroup 6 0x559e3e49565906a19daab1cdb50cb236a2ab0c50509fa3512aafd1cb24c2174492e555d995e1db46b1555ba88a1502a4ac7672929554e3aa8540a85710fca15555183fa084aa9bc2af044d54c60248043093d36cea9885dd2a1e1614aad95371b6635cc3be87a90782554aa9bd55d2a6e07849f19550aa6f557456d877d2a6e1e92aaecb0103c23584a3e8d86aab716e4a8755598f420ccc979555782e60532aaac08703f5554e9f18c54aaa34b8c61b947d1889553e2a5813b2a9b13f428d554b821a0342aa4c6f9048a194aaa3c13d0fce1fc2aa2c6f90d79550e0508196aa830414068553f8dda1e9a814c1bf205154ee09d8346aa6317742ce85bb0f5e54c4a9f81e115b62bfc3ad953b159954c6a98953f9ae636c43ad8d4b2a771de42a6953aaa7b0ccc1bb553b8f2a0ccca8a5531aa7654c42ea553b9a6e3614a9cc5550ba954de19986ed150e54d614593b4aa674f6ca994511825a14440178196aa6721742b055318a9e152c6af552f8efa1ea2a96c24706f915de34a8576aa5702ec0d755298eea1ea2a93c0bb2a4b04ec0d755238106051aa90c6f90f0e1094326551f82762c02a8ec2110ed6186aa8dc18329f554661e087a8a5c70f04971551789fe52aaa58c3b5296154561bf8376aa271ddc39c5511866a0922a87c5dd0b39543614082c4aa170a0417555098ede1d5aa83c2810d7954160c1839eaa070f641bb550184220d125e4c6cf179153fe36486d117e953f60bf94fb89fe15e2a7cc539098953de9d586bca8eb1dbca3a54f583020e6aa79c7870ead53c626f94ef88c2528637c94a0a9db1b6ca75c76f0c5953a634c8576a9cf026401b54e58dfe1eca62dc6ed18b5538e2a6852aa9c3153428c54df8da20a6aa6ec2230c5d2f263688bc8875b0a441d654db8caa193aa6cc28b293d535e21d94d582024f769ee81eaa9a71f2c3ee54d1811a02242b953b789fa4edaa67c6bb05895336086849ea997021404481faa993021c20354c78d261e92a62c421006d530e0be839aa2a70cb41b35073a2a606e483954c185721af2a44c4fd291152fe11194bd8dba18d2a5dc27b29730c841cf54b78e021af2a5ac4fd0a3152ce1df92dea9630a141d454af865a1d5aa56c27b073d0d0639c851b06821e529f7c43b04be4fbc26c54ab8eea5262a54c285293d529e04e931ca94b086c16054a389fe5262a2bc46528ad528621284c0a93f0ecc9a8549d87d21012a4dc76d0e71210e4218850a93315dc34a87a4a92f1954207864ca92b04ec28e549382160baaa48c17d28c9523e40783faa91b106c2b2853ea9170fe441b8070a91315342945487814a1312a42c17b0755100e36d84030c59520e05080eca90309cc343547f84e61a2aa3ec54b0ba951ee41087c8a8f305c40a4547785160ea2a1ec7c910420c0a365c6cb287951d61118364a8e7097c1289322a8e305fc2bc546f8f7e1f6aa36c15328d71fbc3e2546989be11842605467861a0c2c047546584fa0e72a31c5550ba5518608a81faa8bf14cc2b8545d8a0a516e22c8576a8b31954207863aa8af16642c7545584b64d7aa29c2710d0d51461898311011d513e3af85550f2151363e488210609510e2d285070b1d50f61fb8618a877153c3c8543184e21a2a261c6af098550ae1f28426a84b15343c8541588b24b22a03c053289925b63cf896c87430eec1d040a580aa02929fbc60d28794dd619b94308ceb116433a52bf8f3e4afa990c04326414d863769360a68701649a153238c0e510a438c78b287521be027940690db181ca0a486b8db250aa434c6d92849219e13793f690c31b9c9ba485582e24c8a31fc6070c7d18663028618827b00f409e463b8c0e18ea10ac03f0429085e01f8216842700fc10943fb80820fea1fcc04107f10ff602083fc818300ec06040bd807602f205fc03b017d030e01d80c282a7013c0a94151809e05420abc04f02ad05560278154829f013c0a74141807a050206bc04d01ad036e02680da81b3013406c40dd809a037211ac051046908de02882368467014411943ff80820ffa10cc03f043108e60288238827f00f409f441380a6104a20ac0530829104602984108833014c20c441780a6105a31ec6070c7920fe435883e902b21ac40a480b90d6202a3ebc86b0fad214e43588668fbf21ac3ef484b90d6214a424c86b10951f0643687c0907b21b441e481390da204a3f9c86d0fe5210e4368848906f20dc421484f906e215241dc837109d20d64308868905f218441a482190c2208240bc861102d2036430880c8f7f21c43df480f90e220ea3dec86f0f791f46437882e8f9f21bc40740718fa201c23e4c7cf00e11f1e3e480708f8b1f1c038401b8f8a006a3e0c7c100351efe3df801aa6e31b8c3039370a5bb0efc96e461b8c0a186a30ec6050c3950de3089436a82f183ca0b543389c250ca98bc281262d032608780c8a74318349d053798e024de29c3c79f270d4d563cf9354a6a31e849a8534984c24d22998c04526614cd60229334a673044499c532782e24c9a98fc273263d092602b8248884f016421347b38f3a1eca342c79d0d09089e02382268b271e7c2c945918f3e16422cbc79f0b2d163e3cf858e8b2b1e7c2ca40cf8086033a065c0430195081e309820687db18441f6414b808a052a0a3c045028d194e307865281db015407640cd8086) (q (ReplayFast.packedGroup 6 0x5a763a2875306ed5a6e306860f2d332bd457f865715f55a5e0b8814cad2b18343079695159909d611e8274ad2b2b2c32b8ac8ad135a2454756939bc6069c71356259cfa378c0d381a31c4e589472d55cd82225732b48d47b05f95a3e1b682e6ad1b06340c4938ead1709ac11456899cd6398c1a18e0ead0f3c6c79885271c855a16092809b271d5a0e37e85cb0d095a06372967f8eea1e9aa6ec76f29b94f1e22293c68f9b1f342af48439086135ab3ec7c9105a4ccab3dc6a10d520baab3cc42f07c2145c20a856110922172b3bc36d2cd659d636e862cace70ecc9665671888615ba9e3c267278d28863c78617144159be1f28408acdb11ac263566b83fe0892b34c10f263959961699236aaf71414abd566386661e241bb565986720a3c1d456378c6a09b43165173a2e63e7c0d290b6ac671b7c163562582e64cd2b04c75d2c1148ae7e6922b0532495aa66c1152999584e818911f038a47b29e8c10729054ec602a81da875f58dc54396250de20ebc5454693831e15b4b3243afa76229fc3be96252c2622044418a7d09fa528c54083af0f4a1a4c37086e90e722a1418f860f08d61e249e89663076658dc54387a1074e161c35e92d10daa1dc29e8c7890b1e164c286850f032658cc1be43afa76229fc3be8a7d29462a04b12888111064c14b2c83af03224b5c35d828f27a2163ab2cd637150e1ee49d88a7f0efa29f4a518a812c4a2a0c2d192f708ca13343d286e12cb21302b33c4650b32164ab32c18f2cc759849da456d8eaa15b2b30c6bb051e0a4495f46f18de24eca9d8d637150e4ec43dc8a82a7634ec453e565f88c21384a5053b1a7622a2cb0993e9150a2a243ba85550f221954a9053b1ac4a58dc54386f10f064ec2b2bc26b0459589653e96571516589453f8a890eea528c2dc8a80acbb1df4a4cc50529315896b1296372cb71ee45435659881e4c2ab12d65715162a0c544854f0efa4fa454283330f125454b125657ac6e1ed45435655838a409ab29c7550b02162c96093b4aca31edc54556398dfa172c9d85637ac722a2c3c29636a8771de4a1d5637ac722a2cb1b8a810dfa2a24b288a7f0ef21414b0996531506153cabd8791081e195432e864d1509594e37e85b327615946b1c8a8b0b8a58e454587832c9f1bf43d956438c761e4420785490a7958deb1c8a8b2c861dcc54487770ef22a14b1b8a7eac8f16ec3d95643ac8e590ab26d38f25a1591eb1c85bf1515590e54496471506590c53f96391516584c2a795d3150a592e32e8790ac93103c26684c0aba71e04ae95647ac722a2c2d496458dfa1a12b21d639151659063c185bb0dfa4ec22b6c59708e215b2b1fc5070a7958f621287870a79502e3e5940aa75f4ebc0c786bb276958ee3328790ac734df43ba8a88ac6f16ecae95635831e0eaab19c245006d4cf6307933ca5a31e84968563188ca4e1a9c9c285272558be3b782232c5b0edc1b2562b8b4a4d52b14c18f2b15589e2d29456ac4b584c3ca56238b8e14fab10c18f2599587e198935306d558763d386970731145639c83470a2a1e52b0dc79d0f0a56cab0cd3e91509585e37286c509a21c22b0ac27b0731584e3b28a7cac231e243ab560f89be4e72b06c5a50a79582e19692f906ca05c40a356098cca1862a6ec6dd29b9581e195936c8aff15fc6d55605806200acaad5603a6a657aab00c2d3046557fe1a18212abfb4cf421355fb8f120cd41228374abf30264082931d019603b4afbc4610e02541a3f1c83b0fc557d637d82e6abe70654a6c80ecabe357943e255ef8a2e129608e8140893b1294353849c890f126424386bcabdb04f41c2882d0fd557ae0b78146abd3214426b55e78c7208da99dc409080a1b6c99d55e58fde1f3c0a7823303620b2c07655e3807603f43e255e18c8a14dc21355df81f200ec027811d0f8e1f9caed55dd8d521aec25052c382ea041c9614711889e13e438d87110d79576e0d3813eabb3047c0d0813eabaf083c1fe55d590761fe2264c51707c20fe2261c4c30991452e029804f2295574e37b87b2aba302242b855cf822e13e2ae6c48f09f1572e0a780150465572635086af09412f2eae485550a9e2f2aae4cbd30a962f82a83c6df2a0d571e0bb8570ab8b1b0c38555c388621f2a9bdc78b26f61512ae0c7890df6091c32755bf8d4e1aec1604485890a124435e437b84ae00fc027815f27b50dce1bd874906e556f60b3811d0a4e054aaddc06700d21e3c1c455b98256026c1d2819cab6f04ac3ab55b5823a04faad9c32b0ead080e101822886c309b4018935306c256c63128228ab5f14dc2b755ad827a003c05e55ab8bf215caad4c5210ad5569e0928146ab4b189c20455a38f161502ad0c4890809567e08f81a5027d567604d80caab37029c0cb55998fde054aacbc09301b202fc9fd87daab2b0f942025593866e00daab8d5710fb95646311840886f31d4c3a28378ab1f0274ac6c1110195562e23585c10b2d56261348228ab0f09ac113558583720574aba81230fba1fcc0a852c380924b0a00bd3db00e21fd441d8153002e1042ac1c6270819560604c931caaff141c2a0557d8dda312aabdc7790a9e14a2abcc123029d55de07a80f3238d55d604b80d8aae7040407b9022aae31fcc0a750bb807a010401f90baaadf1e24329556d8dda09f4280556b88723ca2ab4c1fd046d) (ReplayFast.packedGroup 6 0x203cbc9925700de14cc92783e107f611cc2f185a324a95e4e75c8eb70eae5c1eb839252af233ae475b8337072201943ab803104960d34114862b249a1854925912700de01b408d977d24a65e449279793029e0714bc357938062092c114862b249a1854b83d2550fe2203c0379707218604bc28b83ff08e616842c29256af230f8429381530fe2203c1fe85172e0e430abbec5690bde4952032d24b224e01b4125811b00621cfc094850b025a430c8be81c1029e1fc43f3806524a65df4bc7833d027a15a40d091c10be24952bc7c2252cea08a2bbec179017b11242b7406580da449c08d814f0fe21f9c0158065067a57bc09e924d03424704bc8925480cb01b4893811b029e1fbc3fd87f127f601a4125802b0062089411482950dba18b492a8065238206840f680bd0ba23eac9289257091e111cbbe4065af220194bc75791834a5e3ebb08faaaf0b3eac92a9761821a567e24a80ca87230cdc893806f00da092c08d802b00623adc75c836121860e4411497610c2a18943138757249a142c096917d0382053c3f887e7101e5e2c92985172bb2567c1ff91c12f0a3eaabc5c1792f190e4675b8eb906c2430c019833d069a0e44285812d2b4a45f4926978b24a65e36228856eaf17449c036811b2bde1f943f795bd029e493cbc4c1bf2f0f495c25d903eaec33adc75c836121860cdc893806d00d2092c08d8031045218943ab812d22fa4c6c8e081a12ec25a2a9f9c025003e111c9f9578588e65e0e08680caa6b304f49ac81eaaf03043498e577f88e611e40658faaaefb059c0199779023604fc3f387fd0fca01a40f885d124a21fbc08d84b1095640fc927977b2e4e449abbdc1b9224d5de628b9777880a4932a84c32b2a115dd61f2843f08095dce3c7976caee3025405f576f8f061714b27576d87b24912bb5c42d082150360ae81b3281a0542bb4c273011d5d9e0af825f029e0e2cbb2c82d0fed5d8e04980f101b15d860db924aaebf3adc75c81b1037257e481f4d25a38207bc3fd87ef1a495d7604c810501955d6e1369328aeb323e447a808eaeaf026c9905755824a5c42ae1c0532b855d4e00f8025011d5d4600e8023011d0d6e9a98146869b0d6c1a68756ab5b4fecad6574f8106021c2b955a9809e056c3e287ef2b52054a1f3c3e7080d5d3624a8404a917014c1f0948aa657113c2f9932aae9709cc34457498df2193aa03c257007e05a40809406abb3058caec5747813a027c35e55a588965692ba2c2d301ad59ae130966aae87021404680cd2e8300bc202573f837e55d2b7cc03d2df15cf601e816708725be2b9dc3e10c72104ab9cc09308f20302b9bc10526395cd6021810d011d5cce25484b30d795cc621583e108220fe44078846ae5f17042c7572d896e12f435e572b85b60b8435e57298852021c41c84c908e6032ab93c52702a15c9614c80c0ae47022404586490d155c861288384ae3f177c0fd571d8f925c6e4168384ae33205c11b571782ba048c0d9940d029d5c5609f88590abd5c4e12b8384ae2305cc0a3530f810e4c3ab87c24d03fa085a002c84927b600142085315822e4c52b86c041086a4f6ab85c4472b415c2604b80d6ae0f0d74b4b4f799ef23d6ab82ca6514a60ef452757038d6a183430996eb01960214087822905813c0e2938e469dff3c0c2e88efeadff39642e88e54add71ad4b7f4ed1add63b42b80c0f31bfd5bfe163958905895b8e3838e76ad2b145cb4a4d518cba3542b64c15b1a4b04740a74c9f8c1e327cb6483f71a52328632b8d24993f199432c8d2307ee356264ec60d0c1e3274650865d193d506eb718f1308663ca2743ce8728363a7ab7ec01504251c9e3938682adf705ac0b18e24adf34f6c3f4813eadef041404c80ecad175a2c0f556f59c9e068c6ec56f3808e010c16356c18d6a1d4c30686130e7a0b1416096852d815bc6015814687134f6c3c78388817b03e404a80bcab1318343099588addf05cc2b956ed828e0d9ab60c3670451329eb608ca6add7386c1a18e8e871320ac1c456e98112087c0a656e79dd2174477656e5891e032a743c25904a63a1ab71c43b086e3c2ab70ce1b0342393ab6fc0f902023772ad6c7e72b592ae655d865915715b3624a840a9af75b346be865d1af534ce6998d38adbb37640d38e1aadb7008c03980caadb30d646d556d79e5217447994eb1871e36aa750cea11d9a093c7584ea184ba094c750488b8886222ab6ace250ba23882b69c179088615cab68ce730342394aa40c72929015b3e3838ec6ad9b18343078d791b0219946bf569b8c1a183cb4d56cb82de0532b64c60d0c1e357cb63cd550cae356a67fcd051a02196467f56c582a2503c2af56af824a052ab4dd69b2d5e5b0e32e866515e15b0632b8caaad7f1f6406b568b8ff61fbc0a74dab8c1a184cb454da59db21e3c7964da39b4a368c3328daa9b4b196432e8da4ad7b00ac06556bb8c2e39cab5cc15d02a15ade41f87f49c73014c0278e38ad6b032cb59c02b02912b265658659159134ce306860f1a6a196469956b18e8a1d442a184ab0a815abe306860f15f2196457956ad81c2131ab55ce7d2d533c8c2e88f2cad4f1834309826d04515a9673985171cf55a8e30686110811222e30786110a66109a443c8871116023ab50c8811106023ab4fc489088e101a9fac7450ea64fd2b42c0452d09)))) (q (q (ReplayFast.packedGroup 6 0x404928414182b6046c10c95fd02f21fc492287e70686050210cc15b2ea615cc07785cf1a49084e8619717224e035490c925504265d4c10c961f24a5086608a925101de056c027803d00ca046c21c93db0fd205041a1976c8427430c06a9717224e5e1c7d5925502b6013c90c803d00ca046c0bb817524a649141b1834302821fa440582c904260864aa880190c2a48dc63993c7249d31ce217977c8593019405a80bb27b65c3421c924d24a212242fa8c730aba31d215fc2bf0d520b22bc3c15b2432019408d802b004a5cd4086931d02ee05d4990829524a649141a181410fca1fa43f7880b2aa248dc90086492b7a493ab8bd12706c31144929844b249a111492783e1089e4944214852706c22114bb540d581aa449ab0fc5f10ae50356b0f924f2e2e493406a84332f2d4d2e04981a700d64fec3f380bf07e6576a11cc177022a5d4a06ad61f249e5c5c92684452186056c027803d00ca009401880d50472020c07787c50f961fbc3ea97a32bde4704b9a8115020e3eac928903f2e720a54112822706624d2a11cc15b009e00f4032801f265257f43fa823927b557f60bb91c12bdf046c995d257097640fcbbd814e847305dcbd940d5ac3e493cb8b924d088a430c018925301aa185411c82252bde188430a8517088a056c027803d00ca046c01580331d6e3ae499583ff1072203c3f787c72f0e0aa406595fd0a42054abc3cfab01fa03c4bd8532b805611cc0658fab08f249549959250abdf145c0ad804f007a019408d802501de1f1403896f90fde20dc1ff95ef268e4702af7c0832e6a04547d5847924a14d1e0d38fab0c4b5d7c0a7423981aa189430a90c32c3e493cb8b924d0a2e056c027803d00ca00ac00f833d0662088caf783670fd220fc9ed83ff01de11cc99480cd02ea3eac07c91c081ab587c9279717249a1114861815b009e00f4032811b006208a419e83312bde1f943f487ef0f9e4f6cbda93470c6e192491b814f04720354bc357b5803e03bc99481752f67470408080f32f634944bd7c4af207d5eb607e9250af57149c0ad803107c2145cbbe95ef067a08a430a83fd2d6e20e2bbec5270fca5ade4228410ac3f587c21597172499587e861815b2d6e494cb8b924d2c3e5df2bd4c4b1207d5e962479254ac3f0f8408d85212c3d5e8e228804f00ca046c0bc97532f1603bc290946caf27054cb94d5d508295c5e01995a4ad6f00c401997932b7a1fc43f3815b2cf257bc30a833d04510d860ad804f00ca00ac227844b24a24934af197291f5501968938065248a097c92c8361088a493c22892530a4e112c92683e100de01b408d961f82a61fd4424841086c30194922825f24b2095c90c8251246e449c037806d00d2092c08d803100663adc75c961f024a04a41b0917d0e76191cb0882cb0f161a24213924b0c2a1884313924f038249341f0814f0fe21fd440787df07f65c24239903f05c65d747d582c508f20894928814302165d4ab0fc065248a097c92c82572432092c01880331d6e3ae486195a5249a5e9411495b10c2a587c19b96b72e2e1d5c3c5977cae2f01943a3935aad6f01949228031066e097c92c912700de00ac012801f00663adc75c92532cf2493c1a694450f1614e42a056798a2e0f84ade96b707f9587e0198065248a095c90c825f24b2569492690c304a248dc893806d0c6e1924927971724a6587c29383812cf15c5e0198065248a095c90c825f24b256949268251246e192492783e10062092cbd286470c6e56c4861912700d23adc75c97a30ade15a40bb85cf23825ea43ab812d2e2d5ea6893806902565c5e8be81a12e2d5e8e032924504be496412b92190062092c11486212b6208941289237224e01bc036811b0056009400f8eb71d721484a2284152f461d5c41d82c502561fe48be815103664704bd3c1772e695e960198065248a095c90c825f24b2569492690c304a248dc893833d06620d9c9a3873b0e7e1924097924f2c3e494cbbe854724aa17bcb8356118062092419b9610af47480432383370ead5e86154848701955e7e3138688ac3f149c03695ef0fca2114b0f579d839257e2bcdc02b26395e662e89797a4a212ac92b57078b0a16721c8c1f103de069cbaf8faa80cb019490c824d04b248dc92c83910c921114a3f97070f725b4ab83ceb91d6e019490c824d246e0dc419b802b0062007c012803304b249641c88649069a51143ab93c70c46493430a811b224e01b4290970702a50e460329219049a48dc1b8825924b200ac012801f00620e440bc84512f1651142a385e30ae50e46927839124a5587e03795d787c210421c8c11b224e01b429381530fe2203c3f393fb00ca4864126923706e2096492c83372c3e5e5c92683e1072201bc03695ef0a2e575abcbc06900663adc75c844b08121014311847326a61d5c861812d22fa495424a8fab2f2b0694bb8561f80ca4864126923706e2096492c912700da00cc75b8eb9067a587c3b7835d218657bc926979188961022032d12700da046c01980650f120dc43c5923704a64964bc59253069a493c29381530fe21f9c4079791067a0d6486195ef2f275694926579180de092c01882290c2a189c92683e107fa145c1c8d69721850d36222842680cb0cdc893806d0496046c0188eb71d720e44032834d0eae08a430a862b249a5e4429081530fe2) (ReplayFast.packedGroup 6 0x430c03280332aaa49449f9844702ea49143c792550bea1224bbc84f9080e158438186152aca217aad0c48d0195555601595552b2f3eacac7d59f24a9555606a92590186494c027843d0282019408d932bab32578a10cd25924a610f401581a718e608647d5925508a6021cacf47d782021f5a63aceb71d7203f407b8fab207e0734afc4219807a019401580330342069c639917d1f564954928821904261f5e2e887cc8723449c63a839124ae12ec3eb903e98eb013c06a92590186494c21e8141218600f403287f527b6495c264c4ab0976494407b903e8723449c0a083908187035492c8c7524a210ec26491c101860504861932b224d4d1ea699574a6570404927803d00ca046c02787c50fde4caa63ac0c3249e12bc26480c3249e050406a8c7524b14ce62028473091a565c7d54c75a38240fc079977b009a00cc01590c318e6110c032925518ea10dcad0924c98eb00f49ee40c3a24e00ac86184c92382030c9288c73089a050408d8025003e00c475b8eb907fe31d407780f901e6023c7d5814f207e05e43f892450fce04f419e834324324ce411282a92e6531d626491c1018649441ff90c301aa49642188053028231d2639c1a71f564954323c1112dc90ffebbd97a924ad0e4608d814e8187014c03280d524b210c40a090c3007a13248e0810127b61fa4ae187d500660e44045808302f2449c9228647249a31cc1ff80c298e7069c63940c38992470408081412186046c0188033027a0cf41a19219044a0a540618c739f565d3492a4647a18600f402980d524b210c4032814102021f1c407802b07c25dfc32383fa8723430c01e805301aa49642188065028213248e081010f8e203c01583912ea6112492683e12efe0fec893864780a6019406a925908620504861803d02024f6c3f487c50fde046c01886150c2e4864114833d268e04f21c8c06501aa49640a090c3007a13248e081012b861ffc04386470b9e0e4489347eb834206cc0f64647a24e035492c8431218613248e08101007a019408d95a88993050406a9259218600f40328025003e05dc11c92510876449c02784c9249e495c2f283610c8e5cd40478fab01de041caf1903f0fb2024c06c87d7838a492a323c1772aa90d860d881cb039a0d848be44c9a4ae110c0bb85330bca15aa1ffc47308090d8681f80f72b861f74aba4239889a08e20a0cc7321850356861802506c203540b181672382563492940d586c2050406a92192186009400f83ff24a61144ac691c10992023c2b780ef020a148481f977b0c4a21bc89346258fde1fec0f685cf0ae51326012958d02f2449c9228343023604f43f287ef0c4a47021ffc3610282430c032811b00661f5c09f87e50fd21f3c41f864708e6563c926843509920ffc1fc924f0c2a006422293c70d1248dc31b82368c8f430c0a0864706c200cc3eb87eb2d79349638d868c8fd7019408d80ef02225cf492847d78a2e493492a844b2e990d8686181410c8e3eac1b087d71a4a494c0b395df023604fc3f4806500661facb9e970d24a24934311868d09c2101a3f5d25301fa03c492887eb207d577e032811b0852113cbd696f89a4b191c032811b004a007c01984512b224934893815b027e1f943f78d25011e15bc07796f90856493c29992569a4b056c03281772bfa4704927842b2bbd1f5e86187d718e7056c89347d79f560d840a090c3023604fc3eb80f901fa03c48e09251207e113c11c92530fd7349489387e50fde56f23ebcfab06c2050408d90c30c8e035490c806500665be421487d708e61fac21a97768fd7430c06a921902823eac1b087d708e6191c08d80652df210a409f87e50fde00cc9299777085210ac219924f24a208e48e095ef224d1f5e323811b00ca5be4214813f0fd620b43f487d7004a007c0198eb71d7202fc0098095012645f481f812d0256449c3ab8c7324a65784927842d24a2042c0478179248a4b0e1a1971298e7046c032813f2e7a31cc9288d25895e493a1b0c6470282035490c90c3007a019408d802500660d8492981670a2e493492a844b080a11cc244925101fa10e49ed87c70f961fa49fd8851027a02fc1a18093248a40fc96191c10ba2135a323c04f224d0d860a080d52432430c92a912702b6114401e811b2e2e470407c8647027a0d0c922817906c1191e027845100ca00cc3f287e90fde4f6c1b095fd249e10ac216924d2b4249421b0c5730bb6495a0a0c0d52432430c0a0813702763494b0f8fab034a45f492a812d0256449c1b0864724a65c5e2f881770ae5191e1b0804f007a01940198eb71d72145cbbc924d0912102492886150c4603f421c875727b61f1c3fa88072e1e48dc323878b2b7a0d34927561f8056009408680cb2b1a494c28b924d2b1f125492a558d88a25e9a692c137007a019408d802b006647040d081a722fa3eac92a8219224e013c1b0975f0426494cba6924d1a4a494421993db10021fd4b5c85210ad2173c1c84d258222123cac793208427145cbbc84952499050606a9219218600acb8b9127042647040d081a722fa3eac92a975f0282494c10c8d25087210d4928924d09125632692c15b009e31d601e836380ca046c164d3db0fea053a10cc0ef02025674247925082834704baf815b007a019401580332e9a49340a0924f0592032c0418218859310ac239848f2916)) (q (ReplayFast.packedGroup 6 0x10241ae86db0c5d006600c80330432430c093812906c204948be804f01860214032811b00563adc75c87e5249a20040a887f50fde1f7c9ed80052bc65cfc01f924f1f564c74065903f243212f425b849710170aa435e4801824a45f4027806502365e24927800504711f9600c804f00ca046c3eb8238803300cc10c90c3024e04a41b080c3010a019408d802b1d6e3ae407e80f71f5640fcafc931d2eba06c414a847302a21fdc3f8880d101e1f9491b826104ce486492c92552b3e493430b83fb003208523f2c11b1d7203dc81f80fd1f563adc10c90c32bf206c40a887f510921fdc40680c3010a00ac98e82950112019492a959f249a189492784bd2f424864aa8833d029918961f0976a843300f402780c300ca00cc312880b04321f5c9ed924d08764964133826d04e648dc90c924503fa0d0c10b86152f21086606a91c11d6e3ae407e80f71f5640fc10c979d22f9086607b903f01fa3eac03586251016212406a91c10186021408d802b0fca05443fb882d24aa567c9268219100248da10cc0c3010a00ac98e82951d6e3ae410c921904da5e8492c84bd2e76493a10cc0c3010a019401581fd10b208549228617043121661a19551052a4c72400c0c3011a09941308267248a486492c83432b76494cb8b92548fcb070492546258fea046c0a943ffae3e495210cc27324b103560278065023600cc0ae821922fa04b40958125218600f406a925102020d84a3642398fea054a06ac21922fa0494861811b07fe5ae40ae802b18e61fd41ff803d009e030c044808d00ca00cc06a903f01e64ce49ed924d086a18949294219847240fc10c80d524a10d8e0fe82328433013c0ae811b03665ae43fa83630fe24fec061808d00ca00cc08092550fae4934ba68fab043210123ebc04108664f6a1b1c0c3010a019401580330342068c8618fab24aa049c094958f01964934247804124a204041b093da847303ccac240c380ca046c01980c3024a45f4893804f047247040d9815d06c649443f2903f01e62004929885902223eac01d885f249e31d4b5c87f527b610ac3eb924c98eb148492b85e1261d217e1b19796900308e48e087e5207e03cc1b192510186449c0ae812522fa06cc027806500664954b85924d008210d49a347e586c6494408587e51f565e94bae47e581860d8c928885924a61f949269127047247040ae812522fa06cc0278065023603e40d1880103da5c343fa97272f32493a42cc025003e05cc226808e90031f9492680410186449c11c91c102ba013c03287ff10021f2cb86842924a605ccba947e586c6494401987d7ae1649521b1c2392382030c893812522fa04a40938065023600ac019836105923eac1b18041249a1f5c082958e8faf030c11c91c10202449c0ae812522fa06cc08d903f0ac355c4aba43638066030c093812906c208e48e08101224e0574092917d0366013c1b144dd8886023a1b0c429087610b492c8361249d0b2601d810102ba06cc02782c886c33adc75c8433087249342b092528473030c0948127004a00cc75b8eb902de08e492883612ea65cd47d584dd087610cc21c842d24b24934929924f0ac35644af0875689bb04948be9127020e40fc0df8095007603bc027806501b21f7492a87cb02c2494c2f896ee87231f64aba43618722494c221924f08924934020845124b2021c11c9251018605bc89383d9248a057c2fe81fb00ca0d8492b43918852030c893804f024a45f4032811b02c20e44927843f249a0104bc4925709920b221c8c23924a2137492691270a4e05842148087009e019401583912bc6565a26ed1270a4e10a41f096b70082449c0b0804f00ca1f1463a92568473030c0b7912700ca009400f8239022a494c0478161089e110492c924f0a4e0e4441296cb067a5dcc1c6838f24890e46893811b2b31086623997708427213c26b4141af5e493a06ac4b124ad030e06a92590186494c21e81412186019408d9127009e0864109924d0a2e5be41c8852724ae13249274391827e56643f242138432449c02780d524b2030c929843d0282430c01e8065023615841c891c1042604fc3eb87e524a21fbc1ff886e842710f426e8561009e084c42c44dd8ac2013c01e80650236111c928810128d9084e92a843d007a01940199779042611cc2448fab24a203e42e895e32b864f6c42287d510a2217405f84dd0ac6004c32e841490b3495421e8561009e019408d8033249e10fcbba821309123eac99592508ac3013c01e8065023600cc2939257249e10fc26484ab0f965be492888510a965de423984d6872300acbc2885f249e10fc10c9127009e035492c80c324a610f40a090c3007a019408d80330ac249140ba975301de041c3e396f9207e4fec1c84561a49e10fc21e8065023600cc3c785612ef22164928848924a92166027932a8ac304fc42c856090bf0864893804f01aa49640619253087a05048618065023600ac019885f2b7a1fc43f787e7027e4954acf8fab2bc6494422384892ef155562c2859a90bf10f401e8065023600cc04380ef021a041cae196f91f5640fc3ea8391aef2024c23980be8433449c02780d524b2030c929843d0282430c01e806502360e44927852704324704aaa924d10be03bca3655558186494c06a9259087a430cbd592190c2e59e242fc0d524b2030c929843d0282) (q (ReplayFast.packedGroup 6 0x5ecaa70c4fd29c1600634e839ea7c31c049f057ff87ee58227bcc1a31ef15ff604d819caff70604be357f98e021302a12c77928495fde080940cafeb022c044868cafe716acb3384f514595fc6266849a905f20bc3fb57efa4d25a5c87057ed8342462a34cc57d0d321ce2bf5c18117095fa6b5781d4afcf1dfc39c54db845e536abf2c22f06fe0dd2be6c6f70f02193a2d4c54d0a3514563af851485131184be642438b525f82103c2890486081abf1c04700860afabf0c6ff0d095f7e2ad8212afbb00bc019819487d30fa4bee54e38ef2538abeec44b08095f6e26f97d988c21282996c6d726595f5e05d86d3053d5f568708fcb034e478abe9d13b0372416a198d1d9066244d2be8c1712b4d5f3e32e870aaf9b137c26353b38dfa4ecabe5d3b50d624ecabe3c4ff2f8d5f268c591d703463f02be3c4590af95f16ba380caaf871f643e257c188c24f32bdfc10f01a15ef6373870aaf7741648f181b922715ee6bdc91c0a72b00bc9ca57b99f56068c8be4213842601c2bdbc62f0c6610fc1f286db08095ed60bf9182af671de42a68794af63472c86581a123055ebe02c8423006d5eb6199936d287e5eae1328248af531bfc9d957a782220d82bd2c70105cd521e35886b50d76521aafac2472be954b63c4952caf4719746db57a189fe15f2bcfc2c52eba542abccc05503b1547ea8f8cacaf2f0ce4b9793b4ac6f58dc345862ca7434e84124578984920dcabc3d2d70d621a12bc2c6c7053d5dfe0c785ab2efb59842b693b4aef70ccc9f181930a1a0df41208036aef31b5c379846128661304b3c962f093d4f3638093ccaddb118436b94332cf21282b05c09b019d561e196960b024a4be4ac38366ac170cb4b058227011209acb7654a585065292bbbc2470f1257041ba865506fe1e4abb9c28b26a15db607084c2aed72b3c68280bb17a55d7e36487630c3516462c885930a1e5d36238803689eb1434237858e89df13d4277573f82fe4e42b9ec6f30b4e131ab9dc2730d194fb637d95c1048e19549f657398dea0a0418486d905ce0db416057378a0e21c2b9ac2810db21af29ddc6d908d64eeab13c5072c4d5cbe0168031032d5cae22c857aae4f09e41799440a9870c84a615615864258526a8c6651aa1000e0278002800b10bc002534b82c64d2aa45c42b29155b0635196c0abdb0594af654478f42511a1f5c05907d5005e0b68016a96b1d94a5a4849837e2122a06c12328195c4e0ae9712ac234e7cb0842c982460b223f5c15d0fd55c0e3519702ac0b01f4b0253f78d464fdaadac1612b6921661c788588923123c248557581ee55d2b92c0fb2e495c5621b973aaa131834a84570d82c25c9ab75c0f72e71576e0b195daabff095caff55af88a256baa46c5a7291956de13695b6ab1f09b4ac755b184da56c2b72c46b2e5d55461269550ac131b04b0456bf8d465baaaf0c4512bc155263c49548aa6f09a4a9b557781ee55daab9c1032ae551ce3bd947297931b0c5e454ff8d8653fa991c77b264521be0ad886e90db1dec4364855808a2152b5bc0f506065afc40d4a7b875e29eab3cc0992e6d59be0b795a6ac5f10fcb3754bf88925a8a3b7c76f297d4d260239348a0a71c0407582ee866306e4829432f86620cbab16c1672e295436184950c880719fc201561fa726330ab00c7b51a9d57f63ba87a4abdf0cac1c7962eabcf11442b9419b84de066aaefc26904491f1621c81030f8956ee08880d0ab6f112cbcf55b58a4e048c0a9438b8e0203b211cc7012905005e3c7838a800b014c2938003802e00140018238ab53013c0b087caa9d70894a758226ab43094c30b959983fa0852acbc6a7098d564638084c4ab07112cac1558f8c4e08a2ac2c16d0f9555c636c872caacb043c1b054af8212520a9a3c6b10d76132a99cc111091e5672995c1b52e114c6e2469774a62b09c498a52518152029c35e524f822e09c4394831ca497045427c523782225682197c32f006d449e1f2970a9d731bcc23086d70d7931d695f8c73832200da42fc7a1295d2176b95810901492166195962c90935cfc091957085db1f643f780d9001e053a172c2ed0d620b92416c6070dc61a7a248c79f0922026c9f397468433086424d44098c221834045840890031d1c1bb47e5871e4d3a2b0c7030f7513263a08376892f0f6c39643ff821a0d8604d931c86bb1e8c3dd42198dbe4c7424e41578dde1932061c15b2b6901969ed885d0ac5006689380c30112023400c852100ca05840ab406580321484061808d011201940abd25324ae178c2b540d5825a56da032c019009e019408d8527249e495c26484bb095640fc928843901aa45f409290c3007a4f6c3fa814f0186022404281b12ef60ffc8e041418126055a06ac01924ae149c92784bb207e132408d81bf0ac1006606a91c10032050492240198032494c0b0811b02a61fdc416801924a60584061808900ca0e141c5833d0f1e4964136921906860534861401981aa470400c85fb29a2030a0abc0f1017d050698d80c304ca48dc135921903fa09cc92c801900ca055c3fb88172bce58040a041578236054c0ab815b0382430c092917c8033494400c815b2186057c92280d523820864092917d0236055c0e0931a8433030c139925904d648641329237011a00cc3fb880d0432493430b970f067a5b2a10cd6cb080a) (ReplayFast.packedGroup 6 0x2bbc0d68d7709fa1534bd9851b06fe04c409d8c9b0c830ecc1f8c7e50e76454a0d6cd7113da02b46748aef06661e2c3f28c9b027604cc1e68d71015a4f64674413387565fbc2c296af21c502b66b8875f0c8215a46bb84fd0a9a2bbc28d97b3284a04ec09b813304be0e1441287ef015a053ca7140ad8ebe13f42a6851b026e284c50797b3284a097c28c843702760e1441593db104e326c099817d13de077c19381ad016a02b45f887bf2bde0fc46d446419ae228444f6875f0f162bbc62c8b8f26de16f4c60840f0a925b4c221934f06ee0dcc2b98c9b063e0cd419b822f03e604ec0ea851b02f60634398839f2f5e1a5c3208dae98b31d7c6b88aef13da05f46c88bf131be326c19094c302760e7c1dd8349035e09dc62c820901560c1c9df82c29b231e2c283879f04f64bb41cf83bb063e1ccc1908c592eee326c6d7838f2a120dd4ab1822f0c7e1e4420785490b7214f2648c6d9058927be3bc854d09fa1d7cbf38739284a36bc78086550776570462c49ed93da35c44f7859d192213fca558d909e571964a8e4d918ad21d7c6bb854d0ef23cac94883410766326a648c5690ebe36446b2877509fa1534795929106820ecc64849ef93da35c42ce967d09fe52ac4f758958dd21902bf7c3ab2d5e43824f7c78b06662bbc3f289ef193559f63c5833315c21f9464889ef82764db41bf83cd2fdd27b6c4c98950eea528c2ce85690ebe27b44f78d6509fa15349488f2b079a0f441e983412cfa49d2c4acd71312a63846c8567da84a4984905851904be03fc0b484372cf950a613d9428b13335c4c4a989909fe35c4a5598e1a9f6060457758999ae2637cc4c81b10b3a14843af8cdb1b223244570832102760d1c1bf838307024db419b814b21d2420c87083bd02aa1eec1dc83d10fee1c0c14a90cb10420bfac4cd8993129637e195838f26d96266c6f951b3131637e6c88b7b19221dd41df988b86425872bdac3bd2a7d35c63c298b91ae1325e64b8aea9ae74b54b2c82489ae3622cbb7859d2d061e143da86fd31be35cc0bd8d709ae74e4c96693e307a214a46b28ad517b235cc61f8b6f05e65ed2c6fc3330f0a636cc6e92d7259a566c9ba839306ed63763c298d8b1b71e14199947731b30f341bb4d718a5253ec6b245358eee609c32e981d045e18ec3c8837f06ea103c2a48534992f1d7c64b8d7131af04ec2d458d58a825b4c2a347c58f9e1f12c69c32131a309f41cf588bb19a622ac67c25b2cf963363c298b8b1171d7ca4b988b19b631ac55484ff0276146c2a6976f199d622e3c2976f31161bdc2948d6515aa0604a7d588ba92e5dbcc6696832a36622aa4bc7850fc914a63bc854d09fa14a4a4b9424b19b1d7c66d8d651b16324427e87790c0e632e1908738b1930a0418395f4b18f0eec84f58c584c60c72c61cb350276296ac60c78b0a0e16f42a05593866a564ac4fd89f1ae1164e23585c10b2559362de9354a7930ccc9e492cd0f0a5934bc358bf8b464baac5ec1a121bd62ee023804506d5591e37f9646b17316fcb2756478f06591ac5bc5070b7a1e2c9b6936f2da61502820d1c3225206e482058b5819e582cc59c291271962c633c9520b15f03ac17258ad830615e2bcfc2810db20c24bcf58ab831e54d2c54c6d7312d629e37984e10e5962969f4852919ca103c95e58a381d650cac50c77527521e9c6b886ed313f5ddc61f54178f12505ac2dc4e130b6621ac4ec2610491626e3cf86f5265d62665c7951716f5625e37a93d2b12b336ca8b8ce8ae6b1bd4b9a58938f3a1bfc9e958918b7e5f82c47c79d0dfe4cbac2cc4e130b162361d386bcaddb1384b76588b8ad20e5c2ce8b7b0332296c5b781810a9a46a2c44c6790e59621e36b84e12fb162160bd94fab107417489f81b923d56206270987f88c2127ac3ec22f304d551e08e815b2a8d61ee32c8b98b0f31bdc32658778f061bfc2e458758a5e15a22e4c5c90f6561ce02480470c6961c608380a4b0df08241a445a989fa16a2c36c4fd29c561ae23284a0a30306848c058698a1604bac33c78906e9619633c95c0aa27181ca8958638a9a5094c1cd8390a31618632a872cb0bf1d343a88eb8b0bb1d14199938d0316500c0c3938eb0b3118437986d7098250ccb179859093d511e3c59446b0b759e42625859818a031c0765857ae8e033ac2acfcb053248a2c29c6b30ead61463069380b09f1d54ac557f38b325fcac26c1810af95f062da97c0b0971be432658498eca611e27e97e6b08b060c0be8ae8b08710ec3e55841834a3e62b26c1910b165932c1fc13b12e560f638084c6b077063c9c658398caa0fbc31658378876135abe0c4df2f8160d60b2851aac131e442899608b06713fc0c098028ca7015c02c8652b0631aec1614815846620543fa57cf8dc65f3ac17c65d284960b61f786308b5f1e0c2d794e488ff116423f582b831e5f2ac14c1ff0491609e371865d0eee18f2c12cceb29da31b2c11c6db0c59551eaa3814eb04300f4020851cb03f214441e83fa8a5b5b24296581d8cba1ddc3c9581b8db618c2c0ccc192a42307abe5c3332f955f9e30397e6b02f06046d0817b02fa599c2d58ba2b02b4d4c0a5581388d6169c2c9581188d64f32c07c6950af960363668618b0171ddc31d58098a0e1d5ac03c5b103a960160bd839ea84b1d7ca1258038afa1a741ce57b38ebe))))) (q (q (q (ReplayFast.packedGroup 6 0x26142e3841b03ee07640708395011d07de3c583770b8e05d404781f7020e076c0ce85733181219e3c585c70e0203ac0ed81d917126454120823d322e556cb118541014e106c3aa82eb10ce0ddac8bc177011e110c22684c2b22b171c9bd854520a6107c1469592971303ac380811502262e22c37c13b30dd644e01680310339644626084c501d61732ae5c7f31026572ac87c09301ad64361589564b2171d5c06a858703396426156966aa7ff112402480550212066a3f5c1b901e61fac9ff9708b20f05bc99a590588c2138424d59038e2a5d1aa5bc28b296d6406371863ab1ff0604b9558fd88b21a7ac4bc7a1312d4cbe3cf932eaf2f0a3cbcb53e18f3e4f82996c79f26595cf6274973c802f097c00b560580ea5812c44c6d5311153ce3cf94f2b12b1decc4a58818dae6202c2ec6b530b91b2e3b486cab0231704c0855f180a257c21a0c76106815476366951ca2cb459490758fb8d5e510ac7cc4ff29d161e63c09878b1ef59e4a159880b1eb138426058f389fe13f46b658f18cf218c2b8bd3c52e2d63be32c944eb1db1694283846b25d658f42f694a0b1d703ac96254dd9b6e2ffca6e8ca8b1d3199457b5839b072513ac73c27d0731627e3c3989eb1cb0f9420358e38de613122c9c5a30b25638626886c50e19635e3728708b1871e7c30786fb265d622637798888c5b1bbc33c862d09121cb2c5bc4cd0ba553de37994f6ad8b0584b6258a988d6169c2cb563b8eba58eac52c0eb060e6286380950a86130a0437a830905cd1a660c08698b13f10942a358998de61b5c27083d10e5953c62d694f0b0c754845a544678db6119cc318036b117197443658638802126a795c75f1e55613e13c984b85e65f5a667c461199d0a7613c82f3053953ce30794f296f706045bd5779804a612aa84c75f2a125de22d4c75f0b510ec637f83b0aa87073caa1584b80ea0522c16c26f26995e0e041831caef3181439c574d883e0fb2b3ec17503f5598602a81d0a9e7141ca795609806206529a3c5c701d64d1aab1c0bb02763d72a74d4e90e714d1e3809521084a4b149a384c308c20bac227830f2b9d4d56283859726aa11942d155098ebe1994b0454e3ad5e052c19d83aa8adb063c2de856d275d530e2e18692a7fb5114bd785432bce19329dfc65d0c754c8e3729364a5f749440ce52ed89c25de2968c1810af1454e3c4984a9e5713f4c314f0181365e0a6d7c3210691364637295fc9ae351142a14ccf8de61384c2d962f0935325e37787890a51314e3bc8c529913141caac4c6ba4a2065262cc3bf0f4d314e3af8c0f89fa1ce25c7c61b067e1e4a425c84b09ad2e2e075870117134f3435d82ea96df4d241b94b3586560e3c1ba4aeb851a0bba509d7e5303927b63fd81ee92bf1cecb0848d789fe0c840c098010af914b618782e48a5703ac0ec41ada7fa0552099c6b1058902b64f6875f015a04cc46b81ad121214ac27e854d0a5a284cc1d818f0a3604ec4ae895f0b825982509d8c30a3514b61998a5b315609fc1d7452b86662dbcc558c3f04ff1bb4afe41ad91ae02b44f6875f04fe13f42a681ad0a5614b455492fb18d514b61de854d09fa1dd43af97b3284a195412f851b02ca630c509813b181e0e14075846b0b82209496287ef081e14b2509ca9515060c84ae0984915d514ae13f88d7015a0cf42a684fd0eea1d7cbd9942504be146c0b28385104a1fbcb64852a8fa71b54316427f91ae04cc056877513da35c43af8ccf15aa2dbc59a83bd1712322409d832111b20d24104827f08e6168c2c9817b2d5e06bc1cf90e1015609dc1dc87bb07a21b64161427f96de284c0bd81ab035e0e7c07c827f04f607bc3e980c097130ef43ba832b27d2627a5c3c24106e92cd63ba98a1063e5872587c7552b2611bc2cb4a138eea4fa4c27989e91af04cc056875f11ae284c0d683c1161e0ebc61f98d7181d2c3e19987750ebe5ddc9f48c969427235c484d4a906661f941d9838f29b2527c39d87892cb20eacac386a927420dca46bc0ad02661dd40d683bf0782333c60e84fd0a9a62920d6d529015904ce056877513da1d7c3c58133035a0ccc9d78a5b0fca2cd409d88d711b224245928a038dda1e92484c39705964f8c1e1817b0fa206ac0d787fb01f207ba46cc75f0ab60e0c3ca48d78eea4ea43d38b890dda5ddc59241ad93da04cc3c58507015a1dd43af98df1406296c5a38b35121204ec19083bd164a0d241a38209035a0cd419b85b9168e236446b851f0b4611942cb817b032a0e7c04d80a704f62c3c36f8a07860e0b0a28fc4f52e9a163a0d6c37f0eea1d7cbbb8375171208bc0d69323304e2e1c32a878f1716147c36a982c94074dbc2de98c1316e0164221857300fa07cc0ea818d083e564a49cc3b907b924265a3988b166904ce3c580ad13da1e7c6b88a130666500cc6f8b8f07824bac97385a3032606449c98909075e303c49c813b271e04cc1d38eb90f752426973819103264da4629860d271e24244ae8a03140e31563688f2a98a70a2c3c585070f3e4b449f086db0ee12e3e4f680ad0eea284c3c5833328061e7c6b8846b0b724bac97387a72d024ea42d1819303221bb45c78c552cbe314a5c7d369140e15fc9c798a8942702b43ba8a130f520f0460e93e926d23392509c0ad141f1dd44f7c3bf0f5106b632c9322815b35c43af80ad19d2) (ReplayFast.packedGroup 6 0x2bb46a684ff06964b446734da789fe526a64cc46d01ce132a62bc5c52fc11a3e30286c90d3d120e13e992e88fb120c347847c97df183c3068688941b15846d88db50696339c50683bd18ae64b4c6498650f1257041238bef1b4e195459a951d193128365068db49f471db4c37456d830252b2281c2810a050d2e1a5856d259933c61368226971b0ce414793b48adb4e4c5f78aed069615b47d18c5707a20f4c5c68db10f6a33c46da4b8d84f20bccbc28b8d22fd3e8e1a593e29b5b5d1c0644d8f9f7a068c8e84b8d8346470a1a5cb8d1b1e2bb41a58dad193215b46a696af027643a42c290ea9b5b0ccc669838f07660d921a5c90904122bb464c8dad06fe35343b3813b069536b69c9966b06663e8c6da856d06ea1dcc3c493a71b593e8e5c68d75b19a363a677c46319dd346682a91dd037244da5c6ccf11b6a15d43d08aed1aea0e941d98d19171a1cec3a38fa2971b65c4b1c8b8c9f471e143ab4d758ada167493f4d19993215b49c98bef0c2618341158da704223a42678c56d141b1eac3d493e90dda1df46d68c5726d235d2505c505301e4d922b6c56d1932536462b8a0b171a0f04a4b8db4941715b464c832d323e363c678817b293e334c5068a0b288e4ef46ba456d8ada2e34bf78db50782315c57693e305164e4c5f786d10f422834505870132ea5cfc6c7846b032606449c786bd1a3236c437293ed325934665768bef067a0c3c99686d505ce3464b058da706da02ec1088fa2b2eb4f8c0bd8db532ea35d42dc93911b1d65d6380828b1b6a4e4c3d08a0d141614843be85cd08d6064c0c88585271e1af4cba937d1b6165d6576833d17de0c3c99686d505ce3464b058da706da62ae05d82111f415fbe2b68b8d0f0a62e46c7997115d958d61e683748adb0ccc2b654c388de0fb22b6c33d15da353409d9635141a282cbf794c3315615b46da8c571aea65ce3be8a02afdf5fbc6ba83cd26d95fbe6c78d4d2d06646c6da5635ac6a1674bf753fd86661e2cbd6991527f9140e37f8502b2e305fc2bc85052ede35d2c04c79f301165be10892dab2db64ec6da854b1b1165ae0ea80a103b1536e6698047008a0da2271c4e32d59218637382f310c2536cae25969881e55eacb3c1e128f963d623098f4b2cb0fd43358618b2c71ed46a053c3a7861a740c1950532c31cdc2bc595f84125d7aa86c6d92a1965760818212b06b156cc1a879ab2b716b42a058ef8eee63bacacc08501d9655e1008292b2ab05f41cf56438eee590aca9c6c90c3152461dd9490b2a31aec24d54898ef25222a31c4cd28c5653e3dc8b00b29b1994ca5c6e705e65712a5ac54d07ee52d2336c66d0709652637984c0b28f1ee45665945854203ec14d466d8cda650e12b975eb283040c07e829eb27f053cb8dd71b0fed64f63ac87410e7e4db41bf879510e31524438993b8aaa02b2c9cc41f0981583639f873b2c1964de0928194b26b11acb9e5077a54606f483b593383024e42c98c77d15b955362a5954cb25f0eec1ce592da7d236b214bc69d052d64ae087959cb0b30efc1ce447b8f561ea434b847aa5db6164976592789fa649ac94c73f0e7616c42a359278a961462c92c17d0f4e1ccc1cd59238b9e1eeac90c6571735647e1d99634b23b168cb72591b8efa528ac8cc6e50f554d660b19358a98b1be412284c70982039ca6259178ef6528abf2c7770eb21d0439d863d2fca1e4ac12c6e92bf95db637a932caed311ac2cb56c7b02217ccb72564b88ca165aa2dc49f0b454f5e029805131294dee20f85469aa71edc0564d51a93e1ac43d94cf187660eaa677c6d7312d339637a830f0e59334e39d87e4998b1ddcb254cb988765c725a5cd531abe19646ac49879aa25b1a14bc297090107de0fb8cc5130e645a0fbc98719ca07dca2d8b4a955b1bf42604987955a337466989870efa33bc65c937b198933766778cb92c4e337466289872a2e33c2677ccc519de505466e4cef99de4f5cb38d2eb0bde1694a2bc5072b454f5e6698cef130e1df49be945699e7110c2134cef998a07dc5a58ce527ae334c97b947d09a233bc678877930da06ec3da87a919e5516e0f08aaca7af11ccc5f4c9181420652636c3151921307ea1e825b04ba1e4a398c73128b52f062279768930b11acc7541f7930a33940fb8cd31782152c6624bc1930a33942e984cd2d0633cc0fb8cd30efa1e9434a86ed27ae307cc088cdc930b26144c3c7b719e526160fb8cd30efa33144c294a319b926165569825197207e44c2846b0b56261c60f85f32799261e66281f719a6261c67583f7296a1534678498783ee334c4c38c6d027616a46784987abde2f0413c97d705e6515a4c2c1f719a611ac2d58cc5130a261cc0996e509ea28b439f87550e8e4b94c8a976d09ca18043dc967119de33c4bff84c119d61a84795576d884e023c275976cb22b0e541bb5825955a33140fb8cd30efa4dee678937b28af1ee4677537b8a9a1d9427e851b0a325094b1d813b07de1954c124b898b56515a11dc5ef318107de2e38985130e07dc9bd8545083e0cdc19a8b8883ef1e2c2e38985130e07dc132823b26da1d5419b8547083e2e2601b80e703b605ec5168cdd29f633120fbc987130a219c2e38249005a00c419a8b8926de14fc662991503ba07dc2b2991799ca54e46785915806200b42e3819d03a92e263c58377130e)) (q (ReplayFast.packedGroup 6 0x64b63fd81eab01f603c73a556baad610f421d8f20aad755ac799569f8c1a1844b4f580f9cca18e474256f38c1e18442dc8426862f456ca9a421f8d461ad4b7986ab011e0c5cab8821f05815a96b528e0ead770d5cb4b5481ad763a128adc18703164e3a70bce171d893836306860f089e52026d4d15b1937069c0d18e0c8a2b09c45f74135ad3a145413981350c1a183c1c786892eb611446d583cd1d1e4dac30687b907b239bcb738da9193608445f84515ad3a1454c0759299b560b029b5c6b50d464daac8fcdd91dc611e477458ff9b9a399c14c8e62b1d7089c1aa82c4b167099c124515ba2b6383ac47c45117dd61be131939eab2f021c0428beea83b3b1c74d82991bc535ce12b825b1d11355e1878d72843f011c35a86a3058a087c088808e99db123420345158a2a5a72301c7450ea60c64187939f06e914561eb85150d461ad4306860f0c260e4c1c783cd0452565c160941d180a19645ff45158c1e18346db8dbb0eee0dfc35a8603071e0f34acb92d719da0c8428a8d56ad775aec7315869adce39bac2ec0890299614e57685a08c7b1dfc31e57a3876e089a09ad8532f4604d2c29c60d0c1e1a0cc1fd69d301f0f3477d4e179c2e145c75f56cfad9e3ce2bd1c60f2f46199432b8dc0af47183430797a31b750ab63068613055a09a411356e39d0a5b8c73357efa6920de2bd7ce9b0c2e3c3a107c4a1081504d610781350c1a36e43078dbf04861e5e32c8efa841f18343078682826b183c30686830c1a36e451e8a410c1e36fc3a9969d06fe0e3cbd783c9048636ac65687770eba196474f820f1d9a084407f8c03296233dc58083210d920d1c09a944d0c3210d43cb57af8c1a36e43078dbf0d6a1a8c1c78683048636ac65686591d3e3a1410883cb07aa0b0460157ad868648a26b8cd7106955e16c1f88aeaa3f547c6b0575b889e2fbab9dcb03195e04ec6b15597995e328c32c8ca8aab32c0c57b865915f954c65d18ba1287f19745ce53fd95fa2c0c32e8b00a7b303e40b181a703d535ce37a93769ae302b46a74d5fa60635cc199952d25c21e2ca018d5f1ae6061c970985d287e09143c5833328065114aac97af325200dc6b893d92a5a4ff42b986af286d4f66970878b0666500c9ec943f02f254c40c581871ae135cea1f93d904ca0f346b95531a7b205c40bc92e1287e09943c5833328064ed4a989869052235c2ab1c0ad069535c63c582452f5e35c2a98d535171a09229d7c6a12b2d4b8627992d5079a4f6257fc07d00f601140238081115e25cc51292e11399226e05689b489e74f64a1f878b09e600841328249084a1cfc03e80810a8664a42b944f3a7b20f641e6943f27b20994010824915fe05ec0408333275e4b5c35486bb2a4261ccb9d889b0b3a168427995309137011402180492faa128c44d88972f8e224a57fd3d906660eac1e58afea93764ec3ca52f3ab264bcaa37c50529555196367865d0e11501626f84c2a7bf1d6c6624fbd88d63ef29e6c6fd08c2132a9a3d3e903ed4c26379805900aa11849ef46f78dee1e043294dc3a79a35d4c754dbda42618e48ff459189ea28b42c84d9d808e5d6a6c2c32d323d357e2e3938d171a0a44bd69445313d34a602c854699eb51bc06c4cab87a20b0a630d3932c1530062c285cc973f032c06886d92e8d2bfe2e381d489bb016426e4a3b88c212341f284c48f5762cc06742438f56648c12147ab8f5663346ce4a3984b650123d5c7ab147233d457f8cab02f605fc5cf85cb2f9528e63d58aff03025dbca4d47ab95fe1eac67a818119551eae51c87ab1b8528e66e18a3b1472300463083c10dda2e7c9c887a502f61dcc3bd877d271a2e346de8d8505221094a2285c70a8d30066e18c01272132aea7d8d5e9803090c57f85cf02fe2e7c9f4965d1b7a4d1c6c2457d866654b216cd28721c2145c94842439abe0d2c1218d9d05b22e7ca7e8afe85b30d2c57f8cab0486367416c8cf5030263fc69497c118c20ef4a3242d98b6a0b640fc81d485b316d40bd82431b3a526c9848c612726300413c81f90f6e370c376943f045e0764069857d05b14c261218d9d147628e49f1817b277a219c6c24db384de0c72121ca3b1472090c5cf977f04862e7c9848cf5195617cc97f981118c132ae3db8dc284872bfc6558cf529223184a5982431b8532ae98485991b665e146af8d2915fe28ec51c890927265df465596af1802582cab15785a61236cc6af85991a522bfc51d8a392efa1edc0bd8dc307823184a6c93931956549c60053098b4e4c22b1cc7470eaa6452984c7b726122e7c6e187ab07820efc6308cf505164b541e895f527d236f2984d81309ea1edc6e18a3b1472063c5168cf52c720ef4984563989ea28e451d8a2d031e33d40bd946526134c2463050538482414ab11c77d2a7d15f6630817b0afa588c67a827d077a370c3c287e5297232aab11c17b031e4dcc6ce83cd27b2526e9de8d848afb31840e7817b14721a146e183bd19ea063c1998d9d277a3614070878b26da1514c8a93370836151cb1184fb089a15f422a84c0a74f2424b5752d1a1b247740d38fc4a0ab03b4a4183ac9f7b1bf426547ab8f561ea49d486ed0efa36f463093691b0936d6134831c9b631184c1e4d758882109a6a6c77d0f4d283617882e4869728341a58d7499cf623c3a298b895db1e7cc2985968697) (q (ReplayFast.packedGroup 6 0x19673980651e71102618a872c80cb37ec306813d0ea21024b1780d32df633b4739956b2d521d147968e271e3200f4029854328b618343078ad900ca2b5a6fdc13d081239cc67680d31e7237ec72dce5b0342389a032c65b0cb201926fdcf230d561a8c778990d0e5a0f34a874409881205346fd83571de137eeb888e73027a33b435587530c1a1a8c309873d2e4a1cb4a9b8dfb06c95c9609e8ced1ce63c8c79c8ef107a2543a6fdc0c9005637eab88c14d0813102409e57018872135c42d855eadc703fc07c8dd2ada3516c78c56cf82d23b5ab62c24b273e3a1aaf8c1012e0156a66a486591a8d3ca67308f291c8e5fdc781cf331e063c72a87cda52d9e090a653ced11df632763078c9d194e65dc3328ca481a7506c06953ff82465b12739ce730279034e069813d0c1a18446f797911dfa3a14a878e6304b200fc73b843b27fe52fc73d95851cce040caf895a91c5957c698f8e490faa39f430686112d9a102c6e68473012a5c92ac2c3d72d394ffe7428e770876383cac28dcd01fa5b44af8816502ce39ac9ff8e7aabe3543c7318e0d1cca07f40288e8504b200fc024860d0c221f1c9fd95f11c92573cbca55f19c1a399408480550c26184405080371c5a046caf856d19cee56146e680fd1c1e3a1421d950f1cc6096401f86ab0d6a1a8c73396e30e5a63fc16189191c5a056ca2655cf88e6102aadece0d33015616bae84951cf9543e742950f1cd63bf4a5f8e7b0f1e56141568e6eab0b1aac35196e30e5a090aa87cdab06aa39baa73c2732699329e3078ca71939368e6d1834a9e27024cb5b40d3827a3bf409e80d30d561acc78947e1902e1f82a29c60d0c1e514aa64c42f2b09514e3949452a8b73cb42938e3ea80f13f428e4f139e1a1312788c5c30b393c3e70d81a51bb13c36306962e892f1aac351849699db1834308844719d93c2e3b199529e131834308809b092a5324acf4efd888e5a8a771c5e103963b4e08a8ebf82ee07ea753c10d03f539ce30686112f21394e2c2950e9c6f17742cf4e1f824a37eeb51808b028d04f67878ea70279376e3a2875100b2150a678c05529cd114e39595ce87931acc351945a827b04f470f86ab0d661a8cbc58cf11ce6114c1a583c91e1617447868f0f2dde5c4422885a300561eec24f872d01923b8a1e4c453069633c47398f112b7a5e2c09a8e3703c25b4476983c91e1e161472987bb03461c0c3958ddb1d7e123c323975d1dfa02446fd8e9385a25ada71bc60f18034fa457d445399e239cc6008f0908a656f478885bd0ad23c34c9d8f0f1e2256f42c28e531c6e149c5618d31034617446ed8f0b1093123c2d14453ab7a3c4422985b90ad1114e4248f1109623c34600884900aa04f470f86ab0d4661147498f1308a61cb43c78109305a3b4a749ccf11ce63c2c2e8984518023c243818f0b1dc60f340a98ed3280e3a4a600ccf11ce656f478886ab0d465bcc445844508823c347898f0b0ba2368c3c7872d07ae3b4a424ccf11ce637ec079978b2b7a3c442dc8e3702ba21247298c011e1d65fe22696eeb08b1eecbc5cf110b7e56f26d1c60d0c1e368a55cc60d0c1e2ae2badd6f126395b461e68ee2ab7b167478755038e4a1a0aa0dc7450ea6540a99fc48f2b754cae04495a6a63f0154c224d758c1e18446ba52c397b202ec6854ea78bba3c4209ec13d2d39383613182dd273d33c61e98ee287931834307824b04be096c7898ebf0e52113c343426f82ca4b0a0a9c60d0c2633c41db96a6827b183c13795bd1d7e0f647398163027a0f243ff8153263e3c4a1e4c0ff03d63bf40de8f11096237ea0a9d5bd1d7e09741ec8e7301fe058ccbf803d330a1f2a09ec13d04de069c6ed93391e1d04f6729811f32fe09bc0a987e72f1639ccb688163027a0cf46d58e931d4e0f2412a82591d7e38347894ea7aeb609ba1e4cee31d4e0f2475f4ea79ce6058c729803d01fe1f2c3ee8ea71bf64cac1688efc9d4f09bc2588f1084df00f4785933f04de3a9ca0d95bd1d7e0f6473981631dfa093c02882cd330650f2bc5c3cb1dc556f61e48ee2a8373c2c08180f701fa3afc6fd8ddb32f63b8a137d33f1e1609949cf826f020603dc75f82dd1bf54cfe214941a84df09bc71b815b1dfa65fc01e93db0fea5b240dd83d91ce509be132939f05963bf471b826f0fee1fd441087df267e3afc16e8dfb038a037299fc265273e0b2c306860f0c26095412e8e931e26089c34182950e060c02137cefd1c6e09949cf86ab0d6a09bcb648ebf05d606ec12a825d1e2239cc7498f13020e12ec0238f09267e56f47864153807a1aac35a87f133020994137997f273e38dccc28ebf05d6056c08e81531e22148425884bb1e163c2408195bd0f8e3c3412e978b1e256616214941b2eb75d6c78984311e1212ac788575b84e65d6aa0dc60d0c1e5d2ca0d59838c1a183c38187070d063c4acc0c7450ea60df2137c26f273e0b7477e8e371bf60714b64597f809e38daac4c7530e7a0ab41b39588a8970474a25597d8c1a183c393597b81320322cbcc0f301fe37d25fdc6e50dd22feacbbc6590cae090acb8d971036606d46f653eb80aa015c1774eff8c1a183c3dc86829ce33bfc7384317862e015c35586b527d60c5e3a98316b2eb536c4b959719c5a06fc6f75845808a184c30880a1024a00dabf5d8452fd62992c97c1a71b9d) (ReplayFast.packedGroup 6 0x1cecc9d8cc503ee593c37e85c50a522a92107c20f0f6e2aca164c7b5155d083e5588aa30eea083c1648aa531da337437487b9155e1974bf242c98e821ceca8a97b2841f528c55341fd8b46592c2ce401581a60054a0d8e2c802b5a741ec8014830b3b1c07a8e02802b005406987510ea6183430983d51c92048c10780d307aa392409180150592034c7248015008603bc3068613016e37bc07a80971cce54dc0f88e63082207f402c8d7508820614b5844118c261834a9b801307de07c4a408e49016e65c402186ab0c22015cc37803727c607445a48a5d030239bc5be82b1092256ea0fec01301a639d41f08e8500b6010473281fd003620ecb8a43d581a6005420883d51ced104606980f7020637bcade8e6687ab4ce473e42c98056191c73e420f9cee03dc0818def1cce026405b96792a6e04bc14a820f01a6398c7068e6503fa019c03480ef067a5544af28804841f5a5cb4e40b78086184c3088cf0802b0b2407d8411041e15acb588d75002a3b0471980fb1d8a149c0788df501a6399c07780b702de07ec0e68eca816f03ec00983ef1c2e2b0c05b9730802b5a7416480f101a6005470683d51bdd0056b4e856b03e2083cb588d7501a6019c035806900261f1c1ea8e7b1cca603c73a83e10a4e1054bc9884d002a5c623e3d69d01a60f54716456b8ad60b22107c2c9041e15ae07e80d31cee03ec1ed8ec2841f083c16480fb01e237d425787c702ee113420887450ea212c42a3856a841f083c3e3c2c901e2034c6f784b101a63a02208c2c901a610443e385fb0bda39f23e3c0fd01a617f473b44118e8a1d44cad82c901a610443e387e70fd61f7c71685f51c7d1fae73d85f51e591f9e00983ef0d661a8c2f984a28fbf173c07d80f101a6019c03580130c1a183c2ff8def1cce39d40f88e0d07c2149cc0784151a1a35e442283f710ae157a3e3c2c901fa034c73b8f230bbe3c9a208c2c901e203f46ba8dff09763c9a205c16f03f50b260698dcd1bce0b246e381cd0822102c2ef8de2882305d4b4e440b81a6373407781fa8593034c6e680f507b6374a156c16f2e3d083e1ea969c81a7034c07c96df01e6371c2588de6827b5ca443740d381a6040409e95f132f63ba20cdc1fd00d25c6209ec0f3027a066c06986130c1a54dc6f8804301e637f400980d303e2382430b87450ea218346f6820f089a139470085430a4e35bc0f48ad6841f03cc6f6801307c2034c0f88e090c2e01ac077860d0c1e083c70096b10a4e10446bc89d3108e18e44078df307fa098c28b969d011e05c46f5420f81e6004c069806901de083c6f997150c72213440b9568841f015c0c2419b81e604f42558e06830b066cb4e413d830a4ce409e418580aa010c04c938f0236034c0f886130c1a54dc25884af0ea61cf43a2875115da034c706805b0026010435a860d0c1e3abc74e8e5f1e363cf40fe83e10c2e18e4b8a8d93108e1efc9da818519d507c6227945283db20540a7413d89623cd2069c0ff020265e4b718ec30132191c76340bf8496097412f82590f8e3aca032c60d0c1e540a009c13d297e04f430686112f22034c306860f0c26004c12581f100ca3ccc05f825d04b2094c7628eab2a6e0ab4164824880cb04f4032860d0c225b34009820f04a607c4b4e813d00ca5a7c069840b1d5217440f6440b81a607c4009820f04b25a74125825d0f8e0ab4034840a855b5b74156992f1c211f1e35a860d0d46184c74498eb1b55102e307861304920b2c0698e0d059238446e78e911c5e37c40dd990f25ea5b22164c60d0c26089c156950d2d3507b60368069049618343098e131ba23a1c71881a71b56089c19e82952b5a1ff40f681bb1d49083e0f880132d3a04f4032969f01a65b5c715820f1b560d5477d420f80d2034c09e8e872d8a3a7c16582551e0e3b3472381bb1c1a5b2470487f50fd61f7c730990f1e1237a20f8c0132d3a04f4032969f01a6183430896cd2db205c4b1795a7017e07c4b6b8de91c3e3ca20f8d6d900d209646768dcf1baa38bc72585d10346503205fcf3304b23a62009d69d027a0194b4f956b01a6183430880131e4202fcb6681711bbe569c72c82c91c7902fe0098e731e2e02fc069813d00ca5a7c79081011e66183430896fb1c4a00f4ae187ff081612540f88dde817f04f4032969f2d3a034c1e696e6802704f4032969f01a63a540698e3b027a0194b4f956b1ce638e40b5860d0c22083c01e87c700e24fec3f3883b081604f4032969f1ce6034c2e88f1508e612546ee81a7017e003c00995db0a961042107c0d31c761744b4e813d00ca5a7cab58e731c7205ac1bf860d0c225b54b668171081638841078ddd08e61f1c9fd8ed49c7704f430686112b9e019409e969f2ad65a747398e3a83e3034c0d381f09c7738e4069816b06fe04f4b4f860d0c225a8c205808b092a5b7c10787c700e24fec42784d71e2a377476a8e21034e02fc98c85271c753b560d19770841f00f401f803b041e372272ac1a11ca93a5607795f12dbe0264acf4e55823e5be270fc0d3027a069c0d18e2b1c3e3982710ce212b4e3952739cf0d0279019609e8efd00c937ee35586b50c1e184c1328249266e045ca494dd5adb23a542938e2e841f373cb6c8dd480cb04f430686110d460194359820e99db097c12c8ed52db23a5a032c0d3027a33b403281011e45)))) (q (q (ReplayFast.packedGroup 6 0x91c3c48655166a25aca8e8a1f30ca090c991936913bd2696ae082470f12632432a8b35120a54744a9499fa5c227424b0c9610cca259a4a1c04f28d92466489951d12c9245618793789207507c02d83bf116a091c075852c91eb1814a00489b8a9e1de43ca4879a15a3e5c0d2916a85470ed4151471b808a010ca11461f837e447a25ed1632052445202fd0af308245b202dc4bd139a291c022871b00b6017c43a861f2f0a438243ac045008622bcbc2880f9eb642940d1908e8c3f07742fb8a113276175202dc61f097a27341e6880f067a016ca0f83b8902b05a4869405b948e0f34407833d1326016c1e88a3f0772010c023828131920b0c51986dd0eee5424511480f92e60caccba471b897a291c30f899302f61c6c3dc8a3f0d86203c1e683d1102a0e7c02dc31f00b52056021804704ee1a5c13d93ed123a28cc16198270d425082407c05f054625cca5d891c8e3712f452389cd327601f404085730c3e203c43a83cd10f2205438d978490f3007c00e8585033921d60228043008e017c9138fc921be0a8c4b9891d06860a6493383d724a5205602290f6901f12f452389cd327601f404085732572010c02487bb3102168a38ec7832afd12f638e84bd0c3e263cbf096830b7e23b4a8d89fa897b1ed438e8043009201fc040880f2fc21edc44d881510ea269425e86db257a12ac25a849e90eb50542df89f8902b01fc040868d14365704c778a28901f1c746a9871d101e1ddc32e944e901f5f842aa875f0ba61344407943b0f360dfc40a881d848e0dca40ac5c513ad203e03f80810caa1994ae08a19097a268a38ec9c50f6e1ed44da89c10eb65f8438e86550cba57044df471da87617144d7471b8656536a30fd8db0c3d1a1e3c085288c531d6ca1d46218666637230fc9cd148e4f8c0bd94d92726247445797850b5253ec0d781ab13ce27fc05d92e1135623d4b1381e1142112f602380490db61a2c318448bb276331221fc78b19a60cacc0442a3860e5f8a060c5fd23510186195838f29b5017e669832b3175016e19099748097015c3aa874706f9002602b80550d761abc177400780a201348a59125201a012c00380091ede017c03086d70db64d2402d912322b203048968299123224341518617229e122c8a340c182126312030c04b2296018436a84bd0182453c028912500be012c03086d52692448c0048f6f08f2240c4cf82990c2e44b438e915881830144892805f0096018436a9349224600247b7914b08821c8c38d98e5225a45648a382990c2e2432030c04d201a452c43c806122b20a8c060406180c2017c0048f6f000e012c026900d00a24494133861f0c42451c891847912060a6489681090639030602f80091ede24644d380bb114d018602f80091ede0144892914b2692016c8919159054628744d38617087e63948a3405f80123dbc0258051224a452c36f86d90dba016c8ac805f088210fc8a782a3134d017e02586dd0dbe0134806914b31ca451c43c914b00a2449402586d90dba016c8ac86df00123dbc1518479134d0026025804d201a0144892914b095e453c00486df05761b6436e912300b64564151880f1439016e13384450c921a1a004c04d2cf24032003c04d201a001c7b7810500b5001e0038295227601348068051224a0b74896804b001a002402e806100be0a64891966b26920cf41aa835f0c2a18a489a9085228e4cccaf688270176523a02dc007052a0134ac0900c800f44ec025804d201a001c7b7810501320af440a80cc800f01348068051224a0b7489682cb000e016c02f82fd103a4fec060914b009a403443a8879895e453a43ac43f08e611e4aca9146887f110421f914f08f2451a40ac051224a091cbf0804b0dbe247c9f48914901f185c25ed147096f10fcc72404b809a403402580e3009602140289125229612f410284b70c96092225ec04d201a452c7228e432e5912de026900d0096042489691410216453c0828f6f010a0144892914b1c861ac435d82050d0a092432491590e5a0a8c4a18a41077a1f944c59341123259ac14c9122809701348068051224a452c0258e451c86203c25784bd096e5cb48a780a5040a2054515864922b233741518ceb10ea250c43c94c5011e4d844c59663030e05d40ea487599d60144892914b1c8a01348068e43101e5cb451584210c9212f4257872d22820144892914b0c96013480680a307ae012c1bb96632b2621cc1de887499d7452c026900d1c8a0144892880f1456390c25e80a52e5a081466e96830842192c40a80a3009621ec047959332290a8e1518707225933760289125047e28ae8a58051224a203c722804d201a390cb968205097a0294257914f0492098c1339683225a1cb48ac870714564fa45204815811a1074124480f809a403402891252296391472182e32e591ffe0c3833b2a690a8e3818051224a098c026900d02120b7418e8e431c8a452c3ff972d054644ea3ffc70300a24494026900d05ba098c084831d056644ea3f5c707087650f23f3c08501125acc98e47dfaaae334c1ad47c783660574b45456ba5d616e4c6080eb26cd1246ab18ac6841f083c5598ab10eea124455287a527d21bb40fb936914f512461078ab309224c8c55744919562083c55993470de61cec2948aa288230a94a5343d586864392107cab1041e2a8c3da8aaf0eb2) (q (ReplayFast.packedGroup 6 0x18c451986550dd65f9245fc043008e21ac19f891d0422011c0218f9f008a42dc19f83d92366069c45748b98086011c43588b50f6a0cfc48e92d70d524dcc02d894b04f21d0439d802100fe0dd412489b514460844912951d2882195417882d10e5a19342579034916b0cfc44bc7b512e5224e0d381a11ee921fe199837c8ed71daca8043d587aa49b2439ccd32c3521c619f89ab07ee2732347d0c51f5a069c8e144f38dbe127a23bc3431f750d1666992f8867f016c23b86e510e20d144d38345067e11dc372887305e6571432a84f32e4e21fc97188810d1e27cc46e991b133d22060238049303521fe439847709e65c9c36186e505e60cfc1a2870d099a010c0248465093e1aa436d983b25c62372279c4770d861b9443982f3067e0d1438684cd00860124279895908ca127c35492e3307622f2279c953068a016cc8d895509e64b8c45e487388ee0cfc1a2847510e64c8c4834873867e0d1423a805b09e64b8c45a4345868a21cc43f92ff11fd21fe19f846108ee0cfc372887f0d8621cc97f89830dbe010c024849f099a1c24332898e90ff21cc030887f25fe253a43fc87325fe263c4bc833f120611dc3ba887325fe1b943d3888f078204ec45f85a9327a25ea439c345067e11dc372805b008e0124495892511f61b7c439893b120618c44a386550eea316444b88b890e7016c4398061124121ce19f834500b623ec36f84770d861b940218047009221ccc6b870b099a0bc4c18849e90e7016c4928321067e0d1447d86df0086011c439839904ee32acb19487380b611dc492833f068a23ec36f892b10fe1b0c372804300920efc45c887305e21c34266987e90e70c8436f805b00fa01ec021804700fe020416182772d420e7c09d818102f60d2449a86172c62501c4974345867e21fc23b86c30dca016c01c888110e624ac492827b0a020efc03088b912420c8444982f905f6230c49d891304225474333834528320d22461c05b12560cfc02380490db6240c31889470caa1dd444bd93d284a24ba449c05b008e012438594410caa606c49d4881867e11dc36186e5008e0124a1482f300c2253cb9389830db64e14318487f8eb21d943b1890313751a3e4a99727137511d60218047050a0ed4b19433f88ee1a3c44089290782225c3b2870300b601ec022804700fe21fc23a88c312a24e4c9708901063a266444982f30efa13f48618e15216a0f3439c833f218121fe4d3868e88eb11dc34788810d861b94381805b00f6012403f88fd27260c7443f827905e61c3414f847508f23af434f48fd88ee1a3c44089052726613c47e490588ee1a3c44089290782225c09d984f120a4e4c45a490588ee1a3c440889725c24e4c48385a91235225e4cb9393120a613c44b4929b23211da440c47700b636444a3468f88ee1b9402d868f10e357f44a3468fa5fe0184440868f1302253c49483c1117e21c44bd8979131e223c4a0c13b0b5121c60fc89790eca601c0bd97c712fe21c43ba898e925311dcb40898e91034bfc4bb4869876a0afa347c5cf08ee0d76381835c88ef2504440805b008e012423b86d50c6226944e2892b0c6a19544df86ed2fc911de440805b125621a4440890500c222044dd82790dda24a403e807b00fe020434789a9017611dc9698886935324a413c86cf11020a84108895290d301844e088692ada22040218047135121a64e0805b12421b64021804710d20c5449282c3064209dc1cc49c191022702494c881125225024e0c05b0086011c49583bd135321a44bc492980860124c40899692331d6c3b3896a91032504030805b11021dd43bd894712d628bc49489a9135e263c9c9891b1232287c4dac6d5134924a60218049310122064408a0300b6010c024988112512206501888090e3016c03e802100fe020427985073182263c43885730f2a63b41bf9788910311cc030876500b601f4010807f0102251c4908881027616a449789b5117213cc49297fb064224d4a9d98c106fe15cc1b998ed049126d602d888100f600740d8973f01da24d4975846b2e7a168a4a0c05b12821bb4afe8242935f0ef484f49a7808a011c66983b325f12696023804931e1268ec4293e2931311dc34f4893912604ec4a8491987ee4b4a48bc3bf08f5240e02380490db618d238dc6e50e15144e14595f485470114021871b1f1e429402280431ef1016e151890300b64fa44d289be8547240c151805b134e1dd4021804927d2528c6c885130caa570451489f73102268c1fb94b500264b4c4eb843f12c9144e02d89a70eea240c3ad93e90c0a0a8c14a980d0f261e441bf85130e720c7cbbb94db1231244ecb2827b0eea0c84108944111b25424ca28c1e9207016c9f489a700b636443ad87751226240c32a8791122e61944df87b93275245e4d3805b1b22240c32a89bb143250949b489d09227016c4d38d9112062704514865526d250944ed4903808e0124ae08a2914321b5431842a3934e016c1518905283e36444e042a380b6269c3ad877512060a8c19993e92eee244a481c9a70086011c48188ff0502507c183898905861b7c36e89772ffe260a481c05b134e1dd4afe87a90dca1ba44d789171206244a4d7c05b0dd21b94a0f98c91451269e0218047138a269c48d8281283e0c1c12182c30dbe1b744d48a1f0d96195cc648a2e934f016c9f48a2f2b82) (ReplayFast.packedGroup 6 0x16fc7de491381e2643a42fccd310bd2166669885886cb334c1b2436b99a60daa1b3ccd306cd1dc66698770800f013c003490783924f42482ccd32b6108f6185823d05c9240e669958692031184c2d48ff8dae333a47ec6a9290d23eeb51933a91f3334ca08462d8dae18b2476c3212a7523763b6953a800b058400248cb8082522a463cc9f00250ec614083b091870074228827127f122e61af99088f5b0abcab242a388f20a8a362c76d2a9d00a602a805909861b1401485cd08d61314ac886f30df222e43d686c527d21b14014805900aa130c2e6846b098a1be499189d89173016402a846b098a1bcc4688895a64623a2014c6c525d6230c01488c511a61cc49f487a511c61b8446540298052230c03c8405118e4bac476807500e601540fd942d2db6225445c942f11ba469c23c8f8291db01d4039805503c207eca16942e91bb01540d988cd836a402a463c8c3118e2672465c7870ca5231e97589f1282a26e2461c05900aa118426286f92b224bac46186c48f5b25143d6857e9187230c46988e3322e232a461d3e925c624fa3d6c3c10f591b1636292eb11851b1646386af00aa016445f86c5135a126c37986f913d628dc5218a1500ea01dc03c8a4b259e15c432e854f25751b1646386f314861b1450a84d10df228dc370805900ae490495686390e11231e02a8059098a11ac461c8f9142a01d4039805503f650b445981e1285d22fe35086a7098922f60de81c5223122e602a91f720ca06e48a248b582d605a43ca48af837a06ec806488f80ae01541b983d705c922061ec837290fb00741478c7285730a9c15c887b897e12e435e436999a60da243ac87532760d2c2a58b7690eb2d8c5af854f16d121c600e95930a8921a600e8bc090cb4f142b8482f836605423efc6170a2e31fa1efc3df08091d660a7882f07851c2eadd80cb056a5d1a33ac087010a1a2a279c3732a220dda23ac7750ef63662229c75b0eca350a1f9c75b0ece4e8a19fc44d08a50a8e07c8ed4853700f401d8f50833f05cc3ef415582061f32040d76502a901fe16882cf247d01f6822903d059a417203dc6c704f20bcc14d4061803a1d3c43293d280b700bc019819c809305840af9274808f1b7c14380c5058501160b0815080870a2c1734039857e0b141008228804303dc06e401d80c2007200fc6bb093d007619f801d139a0cfc02d801d1296007c4c9827d008a28fc010891d05e61d640cf8a11010201fc03e807b213e0eecbac8321073e05ec0fc83b910e9008619f805b003a252c00f899304fa1d641908767115e0084508839f02f606044ff92e7139a279cbc2954c8043007419f8043115e016c4a58045147e0bd417b801f132609f43ac83210ece21ec01c8021135619d41cf89ff02f662a497389cd09f6279cbc2953b292a146c2d4816d07e64d7a021c33f00b600744a5801f132609f43ac8321008a28fc3b3807d00f601fc04082a31422008484f839f077605ecbac81f90086601c36e89e7144a27344389785280d010e19f86c300b6252c373807d00f6011c024807f01021c2c32a8631144a199452340218086012426f802085470cfc361805b12961b9c02180490e1a133426889ab00431184279401f867e011400e8a3f0d861d6402d894b0dce008400f8a11033e247423a89ab09a21c320cfc33f0d86016c4a586e72e4e288c386870b09a2195444089aa80430cfc02d894b05e20bcc0cf891c803f0cfc00e805b12961d6403e807b0086012403f8081003e26ac26f846108ea127c48e86db04f25104512401f867e011400e8a3f003e4e4c19f8045147e1b0c02d894b0dce01ec021804900fe0c7448e82791d6a49344c48faa803f0cfc02d894b076a2474c2788ae803b5a0c010801f003a1e1419998b906ee0f340cb92cc833f010c023886880435a0c37e875900b601f403d801f003a01fc04087852ede62e4010819f079a0f64151887d111e631cb504897837a071488740218f0a1d6402d802100fe0ddc1b983330492225c45a98c711da233429488c6916b016c4a3892f0a5224aa44bc98f12f214a44bd4759867e25cc3db895d123225ac022807d01025dbc4aa85710a9e1d643c098b912b25174a1d89510caa22044b047598eb222f400e805b00f603b44b5804512ce01fc04089650d1619749509075038a45523acc33f2d0625ca022c33f0f6a273444b875911720ed419f87b5123a09e45238333116a016c03e807b008a0074023807f01025e142d489e725c203b445f8a33136a2894108944121720b447f648bf8f16016c010807f0c6e0924b1a48b98eb20cfc02d802100fe22e43da8a230daa26d4c3982490e821cecb1a48b98f6a225c45a8759067e264c1dc827d06420cfc523807d00f6010c023807f01021b6418a88af05861aec96c83bb2eb20e7c0bd818113fe4e1c4f38779139a13f447a4897867e016c3da894a8eb30cfc3ac87b5148d1d6619f88970f6a1d64021804710d60cfc024807f123a22e496b86a90c6a2bfa45cc043008e21ac19f891d13260c8419f805b129609e403e807b008a01fc04089cd07320eecbac839f02f621d40fc857332765e1486f4759916a1ed445c833f13260cfc19087590e821dc44e689b52f0a28cc1a3984906fe4db44f348b9808e22d43da833f00b6252c03e807b009201fc04092d70d5222e445f8a25136a))) (q (ReplayFast.packedGroup 6 0x183436e86bc80c31d4c030450184f614025fac20104490116091843927fe64ec0224bf384be00f40b295c297db059c0b5816d21452f9e35986ab09892f6e05080a705d52f46219981f09ad2f0621d84d8977f13fc4e0c75f13812ede2e988b50ba9187e0da861e97530224bc14b7ba02a45740dc9102968f00c4015829296231c04c884b0fa75235fa57fd09122c6069c7bd4aeba3d643a40d0919c95c350bc0d981b9203929be0b2816920f5292ebf58b50948f06940d190a6947f65ac0ce4a37946e296c5bd8b46946f28dc554817f19b528de0be818315c128ce9d48d4894631184517c6f9098928b602b837283b74ec40ed81d5020e023a275c05704ce023a272c4eb09ca023a3b4c7690eda328a515cfcd21c6069c8f24a298c2e1e02513c6a90d424faa512c18127790c2eb35822d06160b9a511c9df03ed287e12a944c943b5d44ba9819c943744340dc901e9433185c21b95669423301c1e08b2e921f0eec60a490d877a0efc58f490b8de659b23c0c78112162c423c0c78117f224345df94b314dd242e3c08bf9121a2efc5fb890f17da2f4448592ff176e2ea4c6f87b917b6509450d8bf4921f24345df8bf70eb61e045fc8775121e2f6ca1d97b527d2195450c8ba8921b1e045088bf892171e045fc87750eca242c48697b5175223643dc8bf529fe1b9450d87932b8a635c3c8838102060bf421c947a921f1e045fc8775121e5ed44338ba88f031e043db8bec8f031e04bb78bda8f031ed45fb875b17ea153ca1d93df0caa2fccc3c8781081e55ecc5c8be69437195432e8a19ab822fca50bc3ef002528464878a111622357c5ed965d17ce28562e0869294234b8c9f48ba90afa2fca31dc6572a39148e3bc95130c76148c3c84a0583d25c724ffc33b030e0eaa3aec75f2935186e3ae861b0f2608241bf836485df028417749fb9b861aec829895093f319e43e94853848e214a4fbc6e90dca316a4fac78b0f1250aa4f9c0f903461f1a4f8c48d080927ae01d80fb27b5279e02795b5085e51aa022c1610ac6503c022447f8bae068c23f49df8a0e16e4c4f48b582021e543c888b527dd27463be87750ef627424edc25f3285275e19583648fd709743f541ed849e572c3ee80d7001e00440f648538df255bc21080eb05de0a344c9952c8cef20ac429867687371cdc1cd49d5a6d233524e8cb9b1abe36024e6c16d2e390e760c0839c938b04c41bf836693831554c1c421d843a4e824dfd915261a039c4c949bdb2d6264a4ddc4ed2d590336ba380cc8cfb08fc33e941692a764544a94711889e13e2236c7890df2194c9d284252a42091413389bb313e1d344b3846d2942132c227810b0146029438886db1a4926ee64c89670a8d26e695e82470df654b4211899301ca2baa4dac1f503e6023a4d6d42b098926ae36980bb262126a617997bc88c7118c1f649a1819e0344015952292c700ec0208fdb1f7e1e3c7ec461d8ece187249ec09b0329244619d895091bf043c18e489f853a1edc9f48a4490ef1d94020803d280d187601f803d1b5d1476364887689031d9c6d74459871e0f7214ec03b0082227c4d086cf053a11644fa429d937a11ac44f89a10d9e0a7451386f3007600fc020803d0eca187423e84810a3a501c50b84cd0d3a1cdc4ea82a1069216e4488896309825dd43b7489f91be27d414e8a270de6010400989ab0da22444997893d113e4eec0fb9491135126ae4de8765053a289c37980410026237c4fa932d04ee00ec01f803d05421474a0389110e6e27549dd92e7300a07da46fc9bd0eca13fcc104877807e01043b1861c890705ec2bd429d913e0a744d089b913ea00ec020803d08fa06bc268817b140a62a44de84fb0eca147214ec04100261c0c14e81f7135627d43cf86c308c226b448895f7127a1b7c43b92ff14621bf42df86bd05060a1c4a3817b09065a0c46f49ad807600fc4da429d935a11843618041002600fc30e8a170db624a449e829d2726244214ec03b007e0a724dcc6c30076010422c49ad8eca26f24d5ca270d8600ec01f89ab127a26b448889b584f60a824d6ca270d8600ec02089ad1342116622c8480935b010400995f70f3a28c496e98a511bd26ae1d089a991be5a0c97f8a30934f07040af840d2eca4cca4d2c125039e065200ec01d1bf50c5e00e8316933f00748ad44dd803a13724cec01d25e5266600e977c8b2300742c84997803a53da233c01d08cd1a4e00e869293270074ac9498f803a28b228fc01d0a3d262600e8b0e930b0074a234983803a4f224c0c01d2fe525fe00e977e92f70074bbd44ef803a13ba197c01d065d25e600e8c7492ef007498a4973803a5a324b6c01d2ca525ae00e955a92cf0074a224965803a519a4b0c01d27ed257600e945092b300749604955803a25b24a9c01d2781254600e93aa929f00749cd494b803a4e3a4a3c01d257d24fe00e9328806f007401b408f803a023a49dc7a10f3e066249ac2c5050e0a140ca4867803a219a3e1c01d089a1f0a206c15f029d0886046848d2e860884206486582ee21923e3c1230f8d1a4602994c8852f1a4414b49018de6240247ec6b911f924beb4a801290fb029c43e492b8e9a067a494c7a1296d24963af94e089c7118427148ed8eda23b2490c42b2bad0d8e12683628e3b16ec38e491d8b82261248dc61119dd1426284974c9233) (q (ReplayFast.packedGroup 6 0x3af48774d1d856e4c940428226994334746504fcf9f9e469a7fbc99330cd3fbe7f7810101fe497a7f7d1cd0206481a09fc163027d3fa60d08e5c9fbf0404079906e9fbb43848f181a1232d3f6e86690ff0e0e43d27ecd25725321c1c9474fd182d205748994fcfa3061c1c8d64fbfaaca5f527dec16321a93ec67d892049c773d2c70387071c763ec687981a71fbd3eb601e94269ec305141bb49ad88c257244d6849c9eb3042ca414ca1994234827a9c12503393d36b5e95ea9c0f3d4c9084dd19ba2484a6face072399374e6e98df49c0f381c8964ecd9d9a068c0d08f588f331e6484a8f4d22d11e663cc8f4d03463d823ccc79921553da67b491e89f3b1b7c15586bc9127224c8504f9788c256427cac76531f1374e07f8dd292970154afc8099129537b636f8283058532ae6558dec9f1f0d0c66e4f65a4ba3d9407a906c83db03d40f64f579eae478a7b2cf6524b93e2e0d090e49f0f46b40d18fe89eff068c7ef4f7b80f201d42b84f2981960af4ba34ee984b64f72718d02b1c6206d40d990069c5f0ac4bdf4b7b96f638bc0da81b31ffd38be81181bf221d2b86b5382c280bf3ba402f48cda34e43cc0d0920480ff38bc57088cd285d01f603f807d1e52496a7bcc1bb037a400a7bbd11d038a40ba7bad1c3038245727b4cfd1034e439a7afd1c11ebe430a6e8cdd120f13d968a69271248241b40f6c15f03d93d7e0d38faa803f1aa400f4f579f96068c8cb4f53a1fa069c7f44f4b9e96472a6e5cdcb23cd3b5602791489b5336a47a9909c91273b5444981a31ead3d4e0d38f869ea3466c87281a51f9d3d360d081a71efd3a467488ff69e973ed40d390ca9e8b1a8c359849a9e7f1a8c35984a2875b59644ff83ac9e6f1fa492a4f2985a648e2793c32b06cd3c6e141859092971d4c3a8894a9e2f0a0c4a34f15865e0d9a786c7b70ad13c2651b91969bab013c6ea4efd810e020c2b74e2f95c2442a159c2b321d938b67168e2f242e09649244e3b9c764812774d4352132068c7b24ed59126422a766cf77034e42326e5cfcf034e43926e4c08d2ba136a60d081a31ed1326e6d48dcd193637240d08dca9d971b74b1b4ec59eda069c8414ec3a23a47ac0e0916c80ff01fc03e4ec191162f9a75ec1a71fb93abe0b4935c858f1a8c35a82c69d570a9415a86bc9d531a8c35a82c49d4b08640654e9fa1ba06848c94e138d4e533a099c6a102653476332865d1a391e6e381879a83d707ac7094e95a1663e740d291708f375b0cb4c42a7854e53023ccc1a51f291cbe3cc872f0f353a460d38f4c9d130cac1b44e87840208aa13ac3732cd628b413a808e9ceb486492283432185202e15d880a9cc71a9cc184e2b8d861c22662c03d008200ec7af4203af1e080c715436f86de1d5c35a8cc49c1b38347314dd580a63752709ce1320f6057c8514e739ce606dc0d991289ce745fc0dd9102955b109c5564e6592a21302716ce2f1c59383607f8e0c9cc7383408180fb1f29396601e803f00763d4a724c1bb21d5391e8198e4922412e567238b950cba2e4272ac44328bd392e23084c49c9307148f74cc585d64e7a25eccc50979391e33299209c8b1aa4ca84e438f0a13ca6d9c0971b65252e097894a9c7b07048b04e3ba3961c1c9084e31a03606e48844dfb820210eca054cab81fe37ea25ec4bd195640440e291009bdb37b46fd4dff836606ec8cf41eb82c637fa0d6c15d035a07aa6f6c1031bd938be12e825504b638849114e2d9c42387a715c6130ead3886125967719dd387e12b825f2439385e02b8263011d385682481bb20010e2612f8388902b2fb440a4e1382ca058c0ad91109c23015c0474cc5995633140de81bb1ff5383670680f902023ec2706cf8b01fa471a6facdf5204603c47c54e099c12384470648bd917a40b2708c0fd01ee3cfa706cf9501e240b2704c0f9020203cc7a548bd917a47a2703c1b9208d37fe0b4815d20f937f602a8105011d37eeabb9573208537d607c80f31e8937ce22885709bdf038c08c4a6f82be29ba37dc6fb0ca5370e0b18dc29bdb03d48164deb83764f726f4c16303d5377e95b85d12575377607f810324113756026900894530a645144dd381ea03ec79f4dd1837245626e7c1b92109371e0dc8f6e9b87059c0ad911a9b6703643ec992c9b5f05740b590809b3306ec80749a7837206f48a14389887a0e2241fc2cd05a23fba3f4c123134d0f961f2803687f31b5cc82400d82c6576472a87e9001a20fc1fc4d938e9e1d0c1bb4d798b9e1e7c2ce8f369adf1fbcb644d538f3a1e7c2e647e38a421f8a692c6a30d66127a3f1d5750fc62482678ccf1248e09549104cf184ae096c90d4cef99de33c412e824f247933c6677923504a64922677c25104be096c91d4ced824a4bea675c25f3085105e293970d2baa105a413c2572e26209441387ef100e5bf40a74cdd82b65c6cb6443ad875a00da4c2c333130926a632e89a899b7298c05d8b16999f1e1c2a14911a8ee24a4b2c8910901f3e3c4074cc5a20e458c0dc9018995732ac0e181b703823ff2655c4bd036a06cc80241ed859e07b230fcca30c3e06cc8064ca3a2de187c8184c9f82222e7a64cc19d298600da639cc732a9131fe0878db298eb1974b214317862e24a2639c41d048a023c327827306e9316e669860f0f1256ca434c175022a21a25fcc28117ef) (ReplayFast.packedGroup 6 0x3e7282fd3b507711abe3cf86a70d5e1194be24711a0be1c448f65141945a418a89fcdaf1b8642b2482c201120944a6222972309d50db612e836c9a4b004c1f78d24a247475c85783432369417613583729eb700f401d8f5a9f3f096c12e926c88c728b41bb90630eaa118a6e7cdcf20b911de7ad84771f3d439e664854f197d417667d85551a21402e805905d227e06fc8ce500ba1ce40740e0900a98f331e42aa854b191931e663c854f1905285e36f9507142e127a0e1c1c31fa20704806468197f20a04b47467f8d0219fc04743f58cd60fd4785485d888e527238bc4a90e461c5c42e41c383863f42872c09703863a4a83bc1bd038645b282fc71122453f4682f919f037e450211cc4c10472130a7a9c44b09d537fe166824f2d21371e6bc84868e23371c6ff910c822f045c39487109e2f04ccab84f158d521ac43964dcf8a9e152c6824dc7836e06cc8a04db3836a36ca56ac79f08d63c5c7f94aa9821e3aac0664a959b9e3fe2541cef10089296e7cd8dc71e9d0e4682f9141037247b2022c04525290bb604d8f52808b41dc541804505da59e47ab849085db478c948816b232e41640da80f303de0e443fd4045950641dc1768a5b0b9a06c425d84b1232e4a4489c928b008a4a3252dd07715064c0417685c10f3e57e47ab8aef15aa2aa452d877d13dd2a0e83b8a9505da073c2e684bb1e2a0644b3c92d5295e0f741c794792faa2bbc52d92e315053c5649d912915aa3f449484a9585da073c2e6858d20ee4e4c49d80a12fba0654894812515de2aa452d83bf22862a0c84f8f1515290bb683b82ec9eef43947bb9882a2875cd43dd42eda522478c0b591e322724164bdd80f305da07ba022c52700892dbe1c78b6f13ad35de3bc8d76a26b0efcc8c51338a962b72561cacf0a9e2b0a846c111226656ea836d06d20e13c9673f908d1e4944cea538484a24745bc0e0911e8f8f04043e3508d8ba23cba27bc4f721e941b683685d1205d40e681c9123037246da273c4e7211944b615783dc89931cec2645129abf20284c9b97d4a24b1c045fc50ff8222567283bd0ff0f753d267a49076a233334cad94ddf9bbe4842176c2ed0ff50e260b68388a22b44542aa854b188d445661c854f18614426c819668a20f1bd4bcf4d6f9ade1fea881d705077e0f0453d50ffa1fe42f2880c02d29d53c561c78f14a1ff13b4273872b21ea0f7287ec6bd2e8e655a87ac3950726023a879d29f253617448f550efae06026cb5f50e9b2da34ec866c54f0a96358a85fc46b0b293c6e3cf846b0b823c6c7f94fd1a516149c89c40499fa2012488e50bda522478c2e8928ca137426c9074a1989ee13c4047425984b2286284dd2b50ba24ae284ac12518d541e63cf93629b6703cc6d9506b869602b46b8906b1985406681881c5223d404e38990e89fe71b649d6499f8d6a1d4c4cf93b49f6f59e406795bb013e131a7d3ce7f034637927d2d0cd034e3eda762cec522393a46748902e9a373e9c85f81a723752fc668d80bb17e1391672290b11f3606948b74f49a12a0efc83c4f439fe63d2416682d11e853d267d28f489fe720fc0d28f859f0a0b3416890129f0b40641679176907f20fc85e82cf1fe53916722909b03463d9a722c1a703423e125d8c34305322ec2251c6d70d760a4472284a309ee4c72876c4a10e261af2835d2ff186940168028437085641aa874c71f0d79439e0e181c522154316228844d0e593b0e8628ec2a1cb43940dd81b920b9439689f81bd2015431686281bb03664672862d10b036e44fa85cd02d2a8242d2842d14f03764a72724ce49210942d637984caa16703fc07c8fb6a157097412d927ca14f429c8e580fb1f31429e07f80f91f693c76009843708563c72850c6b312e64e1a84ec05500b2130a84cc245006d0e8e19d83a3132d0e66c73839904f62c1284acb4d077a2ca24dec9bd06ed42460f085d4a11f52cc5624d8b8dd2362a846c4ed011d422e36b98a6a103107c8164f1385a23c4a534caa314fa50a4534507d805a582283cc3c1184141de67b8ba10776318a83ac6c30e193ebe37286e3173933be67785a2994710b409e4a31884a28c250dc1a71f5d26261f0842b082911c62cb84711311187e30f8a1b194541be9aa859c99df58c42ce436d84b2097c677836d242d1ff63fe93d8905f048c417506991ee4f5c470506785860ee2832c6db2fb1418e4c98376a0a73fec1b95049869602b45b150478e064116bb787baa0875f4c8f2481582c6205230fc17b0c3d26ee37989ba934b02844d2482f82ba20ba820c24d2ad13fee0518ffa894b056c2524f4d821a3d32760cec11c5940f63c2953c9c3f096c70f503582de3a9a6d7c1631b5d27c622389f0a0670934acc502d8de663d219fc5f9067d24ae3a3892aa057170cc15450988d21422811c0f301b1281e1408a068cdb1d7cc1a43878cda0e1a7ffc3bf3249122e3af848a8fd7040c3f54fe98dc65192714ce291fd239fa44bd041112e3ffc0dd9022a05341dc9074d999c8e269c6cc4f9dae8e3e7280dc053009a41a280ac0ff0202497276ac0531da940463b2851aa01f5274bba854681bb0b4407a80dd28120bf2716c6b30d56131a710ce211c594026adc936c9f4b0b3c7d2500799de59ac70f5005a0ce10c48314f9d9f3a4c723a7c74f0ea6067a7fec43b0ce53fee17193449d7b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7dc2d4813b171631c2070c04b01c2331c66a8243036250942d4986d2f6604ec70f40e18096038210cc7750efa335a070c0e126fe07da0aac7650eb63322070c061171616d40fc97990dca1b0c0708155199a335c65f8c6709fe1dd409d949511ea40441f78cd10a9208643c48395137e58e49868b8f08d20fb210cc3ef02762e2c0fc814d0432386416c8e1d214a17cc2d090dd08e61b6c99e810117a209dc1f1869e84332e2c3c483b931b21d0418f8fa329790556b2e8c6919c2250466040e18df21e24bcc846b03aa3e3432a98d7099a1304b36841d171e038487a404b80c216d40fc97990df614ac02581551b12361c4f48d831892279469d875b0dc61974ae293df304e0bd417b85590ab60b34c0e909f2e3905560aa8a4118c636fc51e8d61048609f4303877f181e13bc18f8cad19a60e3c2d48925284a5ecc098813707de1954cbb86630cc20da46dc971d0412088cc118bc9328a300a0aac457046208640aa8779064e15342d49425124a4f7cb1d813b0caa0fbc6db94ed19510c9e3618d5d1a8a609cbe78181059a0e6a0aac2310dce29245228d631b42370446e98172f4260ccc24833d08be117419383290f7a20140aa95c5059a18f222bcc5f18ca60bc61d423184fa115c3bc82310a9a16a4a1293df2c7604ec32a8d2730965372118c7790eb61b9c36189cb1aba273c683865d304e5f3cc0e85231fd21e4411882f702da0c84267971c88af09f43618a49148a358c6e08d2d09fa6124303877f105a457c193832908b6115c65787bd100a0554365994b1b7657bc6024155995e65dc32f8dbb042e57bc03d8c048097018429587ff171201843ff86c30dca4bfc025852b02aa311c4968931188630f432e81812f8e609c9ef95c5049e15642ad995d31ad012e3728061009657f462347ff8ffe012c4fb93648fff14ac3ff48dd995e3684436c321030263420aac9f70ffe0554622839d1ad1055636192ff188e24b44988c430eb61974ae2982727be093c0aa886c8fff289499192ff189914ae2da81f90a551bee0fc85b51716237437d87ff1b0d1bee3c486fb178e3124647832113f663425e3c6f90f125e645e38caf12e232144ba85a92f66509409b825f0caa19bcba4864d2e3a08fc210841d01de26fc0474bc78f121bec19089fb073e634434d8c6518a630ea4fdc17b03a91a663ad877906421a6246ecb8b0f121bec2da81f92f3227ec5c486e525fe30c460588d70642237461e837f08d62f1c2108b8f03ae57ec4c749fb97161e2437d85b503f21df44fd82432f6a30dc5f2c941182127eeb2e877d0f121bec37292ff13f6313c6198941181927ee1f987890df61be4bcc89fb1812304ca1297b30caa0dfc3268f8d171e075a4fdc46b0f121becbcc8321178e10844df8be502f606347c689fb0caa192461c879306fe3fda5f2c6f90f125e64ac581d70eaa143c07380e118e600da5ecc7752f692f1e37c9153098219542668e2a971f03840738789084210744df8ff7047e023a5c5c7890fc92e2697f8c4493f7303c34d839e809716d4b6387550a1e1434025952d13f5282e3dc8060873b09f41de839c93031dd4a9f44ef8642314a10cc981005a2e243a887470e7e16acb33859903f258e497284ef0c023bf410c856e82ab635c0aa981c94130824ca246998a0a1a6247ac7610d8219945c788f4923709ec96d47ff9ac2547c2d482428e6f04ec2a690108af76204a15902c87370e6cc014061ad06018218bc1810af615e434e8737073d0ba6c1382cd2f9d018624880611ae1081e1f7949481cb1b64142931326020c541da91c305890186072806117165364b39817b14163d72072cb8b1b0a01865048b8b178e1b5c0308461062e30fc376917e80c32e2c504919f22e22f1c36b8bd905161ffc37a8d57061e246c174806105ce039401b966b040e0d2ca378d8b2bf92f665c5919f0efa1e9437694991895282e3be8a0b2afa1e925e3cb8b141224545c5919f22e22f1c2cf8bd91aca342c61f92c30da21bb413c98fd316a37825ecd3650dda312ca2e8c2c978f2f945ec945d178d470e2cf96db1e022a0a8cfc5c10d2545feafe834aa2ef5eac1be4d8d8cca547250ac9592719282650495631a6128265c593231412352cc8d8a151b191a4e0c793b10d2545c69c98b8a90a7214c4fd516bb0fa3522273c5c109cd35de36b943331ee40b2220c789048e2cd20abc6ef0f1219ecab8844102ad2e2e6bb8d7089cf0c3c0758b8b047a4c342734d77869635dcab1906b22d24f946a451698f121bee37d8852a2c71974ae2415582da10bc0aa515f8ece632a607c765181d457620e91529f1b5d248a982450842263a766cecd1f193af675e91fca2b7074425881d4a2b3414c0e851558eb61e426bbc7751aed3e2e8cd8f8b23cd453e0b98e549eff48147bf91a69cb7396c73e514badc239ba89ed67903a13e4609d90109ebb4e446b24affa6125b6a523caff148e3e440d08f5ca1471d443a2913c9f1b428c7c681a522bd45267d291cca28f5e3c16051458b3a3f728a1c05b137b5e644de421988921e7c23282193216161ca1b8992a27b1d4c4b98aec87ab0f549414fc5a31a43640d28fc487ab0f548cd50d18d5e16521ead26d24b244f491683d50fd13eee7dd90d1034a461270fc25f19b90db670f836d244609549244f29a2863ca406851438932) (ReplayFast.packedGroup 6 0x116c2e785c10d2643a413e40e785b20394073829f08b60e7431483b932461c0c2a7877d0b9e51bc3ad83e3176a256c4ab85910baa174c23988b48c53116c07380e5053e0b641ce9923122a0f8e3be946f140630321cec77d2932324a16cc0e501ce0b6422d829f100a1bcc1ce84730dae1c0c3b0854f0efa51bc39b85d50ba60c3c0f481e70f221e543d28bc10dda2144499893719d50e7637987030a9e1df4a37839d01d60c3cb3d8736873b1d842ea85d303d2079c3c887950f4a10ec1c086970dda2e9c6158933126e50f4beb42d9853e116c2e7839d07c60ee416c859108c24c8c12198a3061e138436b908b315e2c44324859d2685164638080eb0b3e1eec7798ef1061e4954b3d98af30ae59acc2a43e3a646090c48a8972873b59745f4429f88b6170434983b9053e0f8c2a785c108b6173c1ce43e38b821a4c4b78c6f17724c8ca14824309ce304a14fc5c10d260ee422d85cf0f760a7c2a7839d8ad24a4a14fc5c10772115c7e6877d0b9e0a7cc51899e853f164c0bd829f017652ec65d429f97860c841cf86970f49039e072839d08b6039c657897512e232543ad87790a9e18a4abd93cb0f2a1754218815f04be2812073c45b01ca0e7407386fb125a1954c91908b05e20c3c3e2854f07c61a645e28c250da209e42c8829e8f8b33e419089308df7116c072839d01ce11cc40287030f8a1bec3bc854f0ec21ffc4fe8a01176d1ffe28294e9063e52149de47c5b132195446e86fb8d8a358a073c0e501cd16463ff93bc81cf0e7422d85cf0b3e15a486680e707721eec1e983d1122a482cc5a929f24c21bec7f182d1034641c48d481cf25710e7622d85c10d26433413ec5cf0ad20ee494940e78b9e15a42d190cd2521039613e88050de6116c18a98a501ca4c24845865510c2039c416839d109616443ba99331065164666b8c4706420ef4a7a42d98efa597467097b5189d039e07382d90f8a16443ba8791289e4454bda90e68b23335c4d78c4681cf13842e0890b01ce173c2b4930910da31e4798859120f121b63be886d133f65cc3628c3890c3267c9c540e5b14a0c54379845b0b9e2184072882d109626a43ba88332f6a0604b958c289067280c60c482d8db21df44f08833105a51bc97f8c0c93c31cdc4b9d3650dda597462740e5a6020ed487780e490c3116c2e7846b0b82164c365897310c126a666b92ff188d20b63be8a03180d1cde3b0854f0ba61334c30943a84fb04d4402845b0b9e0c54c5280e504fa422c32a882d0e6e24b64968629195d24b6496832111ba24c66d0955d0a0a06049dc94e8925b33e446ec77910db153c3b08790905b4c2409a85cf0b8241e42b490e9050e164656a85910af60aac949427d88b6173c09a80e5314a20b46478cd918920c8413e839f02f606042c98d6c905b116c18a886d105a3254a2e8c76905b116c3798767105a153ca1d8655316e55c2416c82d1a5921b609a85cf08d6170436588618b463c6a072c6f30f420a149c580e5076a31b49878b9e873b321c633839d1815212e6668c3d17b235aa419cc6f2f6a304a416d45d1b412016c91845a8fff068c2ea47318e621e923e2cc6725fe302a2b6c3210ad90c961928bea8f830b447a5477fad5e459239bccd9191e35b44368c488df73144a2e8c2e8d97015402c90b48b231b7c0c681890b8211ac3cf86f9267a0a0c2c8898f0b0e108464c848909811a7e3a398d88cf7570469f4661a396460c0d18fb48cbf475cbf690d48a5743548eb81a71f8113967d4917b034646fa22ed6af2fa9116eb4180af8096242405744578de659e4a198fb6864b02ec68b41878c0e1bacc7e40af809601840d881870f72081c05789f713a21e92191c4fd2929081e9bc83d125a902be030804b099e115c9c980af182a32bc6548cad040e2eea057c0af1b0e31246c48d8317c6081e36189a8815f1d9c28280af18ca318c4a48c5f129a544c36198272f9e1b8c32e93df0646093c1198e2b0aa61f12057c5050ece081cbf38325064602bc22d951f0b52358222dc6c32f9e1974179942517a902be3758243113e292460286c304f20bccc278327329620b438680af01fa10ec22e8660840f36fc5ff972700f6613cca58db70412349c32a86db0c62081c6ae44579ada367c6d08d9b18a21d6c371865d2b8a0bcc2918beb063e52c20c3c0610096061c3dc82430eb613943bc87751b0d0b663ad87671919061e03085b5009607e4bcc852b27260b6422b875b0a5616d40fc979906661e2427299150eea061c624845b17c5115e6c48c47191a27744f08be10dca0bccae290750caa10ecc27845702b2061a16cc06100964e4c16c875b0ef213962da81f92f320ccc3c49915030e1954a8a879283b7139473241878f124c0c8a997490c7a107411f818703b518f63c491532e92108484c42d98df20b6431e865e8cc31f04af4465facba319231ec3970362597437387890d863014430827905e641d41e395c5106610ecc27994110950b6626785b503f25e6437c8c4f27262fa4c2782d91a29133e2d5869288bf02c43de445b8caa652a22bc2f3064e01ec83a80b5041a084a1f1cd452ac21cda1cdc28b27d90ca68b481f6864f1b1c1798279053d0b66144946909c6088a118c34d0985088e20e90f5171d012eb41804a81c319ec8ae404b9416012c0708cf719b233e4665854d27be)) (q (ReplayFast.packedGroup 6 0x1c4cb588485193d2c46389908c90d74c5ca5392c68f8b44747b681a322151bee7208f2f1e763b6c3c7976683e747548c481a121a5072637d90d6808f200c3dc85a3008e200c5de81f303ea072436b84e130fe3d4c845401f90d631b4adb801e83970b343e241c9808e0f4c1ec81f51006039458881cb039256741b0809b26721b5c98b8bbd00ae2f04133958d12592f0678a9571264247ec3779828977b22040234bb98f1613ca5dac16d02ca437a588c8030f7233bc0724a4581ea040c82b459182ca2c42023c8030f7203940238cee893f10f421a928881d703ac9494189ad4e202a023c0e5176a011caab98c0808f200c3dc85a30b222ed42c4818901ca16f440186d717721c3c392849f1a4a4cb452282832b1e5e64023936e9773422c4014a45976a164407285bd0d260ee42de8a2a8b232ed42c480e510061ee45dc8a450b222ed25dcc80301ca16f4349879f07725e6415590a11fe52ede0268b8e976b200c3dc859c97671744219842d25492e9e3d0988c974b1c0c8f8944d1cd2399c809485b9b5e216a126d1af237209348d84b8f85a250f25c4c3db03a92c460af907e948b0f74b69936e942b43240d38fb2900708ec4014591b182039211dc0e50b2216f40fc823b2c9a13d4b578a152faa0f344b94a1583f203942c885bd2c4e5d740ec423b8b2208ec072497192e23e22505c2ab057a1af24b5d0e124aa49fc82c9291252e465c01e8167009a03d41689709087a534a4a9c03712ce4dea3e0c53f00b225aa2c8c5911005116e7e5845b232d16460fc859122b65abc07296830f82282c2c897d50f7616c42fc979912a5282eb4187bb01ca16441e685f90b6224b2502d19d13f747ac0d18fd293ef46a44dbcfe30346482a4d9c9f702951b2e1a580ad136626dc36549f7824e4db2010c8cd203641b416880210ba243dc0d091a8804342bc9058021007a5f0a4ded0f724ea48bc7c7915092bb10e421692ae8b231644401d6830f75164640180e50b621f04300955700be5f541e68591076a26f22c8c0e50b621804aab85912fa914c629b8530900703942d887c10c02555c401895d07a23f724aec5b10c0215942b395652f322572401c0e51006601a4f4d02f237644748eb81ed2395200e4f480e50b621f0430085670aca555c2e7852103620f746af97fd03b2046cbae8dfd08e609cc94b91e3202a200cc1b928c9007214442787f310065ae40f78163210527a607283cd2011279688e912323ae337485749bd80b625ce3c589bc926f5e643c5893690b7370c89f816120f5205640a885b256610dc95346438c8619d23e0c9730f8127867b881a7210d26a689486490ce9267e4cf8f630346425a4cfc1a703423e024b8c9711eaa068c8444971834e06847b9495b92b6480c21a91f292b710e421991f4902b10e44ad43e5902a2fb44b840479cc61b7c0238ded07ca127a4b7cbed12dd24decb589369097212c8f04975807a00fc85b47ffa3c21ffc8ca47c1ad061eec2f787c101ca14fc02c897532d607543c58936925b1e2c496497581ca1f042fb856d83e607d41ec878b26da24b43aa856c92a71e2c4a949739abe03924b8d1d512df05940b490ac92b710cc21d92aa92af57fc81b49538136357c49b485b886a10f495445638872135c42d8562926f644c4b5446d8c1e11b2499c04f009a400a498d1dd231a068486c492daaa64db248ad1951f92069486f486d90da42940b391e0921710e4219928491bb0144026903a90db05ac0b190de90c33a7c8ef484bb17a4652419d69707b920b683f9105034a3daa402d6f51cdd1ffe0d18fc88b23357c1dc4477a2c217448ca43d59cea3eec8b984770b220f523e6d6911bfe1f16168903a8f8303942d8859c8ec3464c86e81a51f8d11de23b829922e51cde93497ad21c11cc6bea94391d220f443e046fba3b2069c7e146cd80a6013482546cb88721f3234ccff10342405a314c14d0296555cb0245638872158a2c8c3430f02185c86d457bacb2644a2b6c54729a21372243d665207d11fe8cc90e3034a3f32208c10f0822121a22dc1a521c1115e8618fab034a45f201cc6df00710f8e10886cd05410e766e780bb17950b66956852722990a7e87b920b034e3f8a13ed6af0296143c9784223831e2852075d28f0ba24792073c2f320e90396b4180e701ca09f4111880501d6323464387750f4a0c5c3768c67122a302a075c80501ce088c072827d05b20a7c3ba83e301d615b41ce94a3197d0e7607380e504fa088c40282d9053e1dd41f180eb122a1dd4a5187a50dda30c2075c4e1073a1e94075830f1f2e1ba484598af1ace19e49e343e388b609f416c829f0eea173c1f183b90b22212c2b6883287c724541ce86d10f4a4e4434b86ed0dd230a4621847f25b65f5c266821105e26224620439d940630f214fcd6b13c60a7c48a8c4727d21bb49c88d810e6205ec07087891a220ccc966895309c26264c4486552a3a35f216ccbe117ae1dd49c887a503021bb45de891517490a7e6b5831719ad088e07280e704fa116c23585c10d2620143658223053e2ecc633942909ce302a111c5c108ae11ac4dd86cb205a50cc111857a853f0a7c2e086930772173c2c9817b05b202eca5d8cb285b3115c2d18fca853f170423586cb0d262f845de87752f6a139c5d2427d88b6173c647827d21d234ecc798f9084fb) (q (ReplayFast.packedGroup 6 0x1f644278011097603b4987887908721a4426d899f0ba20af47c9401184b6638c5e489711e8608cc1b1801101b63fac7a081a71fd914763dd80210f3e1bcc29d84e109da2e7c3a8851c8a7724e4379802108d616e401c879f008e1b64ab883dd0556282c25a8611069a252cc7143098db21bd4184896b140d1476088884927ce43420c4c70f0311002e182944d103e2024029804d00161b344ab8ff489e72ecc4ad44b9a382430c0d0917c825317448c090c880735abc01c80210296168c09490be893f096c12a921e88d33c5432298e284fb147446d4039ad5e5b2c49c8021029a02240a5803100661eec23484b900721384c4c988131125e4201cc46900425b2c0a5802b029a020c023808912c2626c0768dd3052a056413e95570e0600e43ff82bf0c5a19e4315849f16f638c4020843512663e7ca26449f8ffe374cbdc8933093e3e7ca26896311d512e63dd896131365e2225ac60f0f3e11acaa244698042011c3dd8469096a13cc25c808501125ad2279c9e90556183c83c44b993d21eecbae9317029600c4bc4407d80fa1c4c59244b593d21e7c23280c704fa052c0a68031011212d4bc4860f0dde3ca225ad69d3135121e092893c88d340d41ee4463a08e3c321d8c11308150eb666d8b5a857b069485442bb968e052a062c10d2cf90086023819900420f4c1ec80c5075a17343d782bb10d508b65fa938104590aee0b78f60818b00841ec83db008e0eb443283d30b9a1ec43da8d53018a5a7402394cb2f0200b4112810d2a9640d40cc894b03f65d1c36d97f510010316023802107b64f14a6583d3018a1cf430986a30d6a2fbcb519146818b011c010903503320eb46a9810d12960f641ed886507a617343d887af0b3a0314be2900b05760ec2062d0350332354c4a58461018a202c15e8a3b1812118a1d8ccf110ea26f215ec0c5021a07ec03a90628043011c1d685cd1e1a00841e8804703320af42ce8f56857b00841eb83d1008e0eb42e687b11aa60ae429d969d15fd0ae6023969d01bb0ad40878d532f8a11847554021875a15a402383ad0b9a1ed40cc8487079a00841d882bd008e12ec1dc85cd0f621ebc6a982b901ba3d848a9881d01065fd436e80a485731a8c35a89612dd20b0a06ec0470962383425c84bb07720a542e687b10f5e354c0cc82b91ec203740ac9125142e38dc3308ed51d863dfc4d9895d11ca5134bfa836c8763011c0108199057a011c1d685cd0f5e121c1e6802107720ec4234860f1aa663643a0981488d3011c0cc85cd01ba0af62ce805e81bb20cc7214021808e0eb42e68487079a1ebc6a9802100aa0264afc861120c5008624383cd075a011c2e687af0f620ee41d8846907ca0af415b82ab052a354c0cc84bd09e6183c99e8a0b1c6e12d425397b115d633c406e8021146e4072279c5cd07720ec41e687b10f5e13cc0428c0b181b1d4cc6c4c0b857a354c6068a0a88d30ee415e80471aa61734605860f0dee282cba3846920c5303623097c4981713cc419c0891ec1121e0238199106645121d6c047090e0eb44f2d74f1d7d0eb62e283ac92d71a04b35480186da011c0cc859d201625aa37dc75510010eb624383d907a60eb402381990df621ae2ce845a8df7011c0b781fb029201cc37d43ad8f761bcc24383d907b60f4c086886b0e3e1c94b5884e1075a1d34be2486b821a011c81a86f3299606642ce8ef3129621ac4f2954b173e55c4b53936a93cb28c45dc49b38d062e547c39210890f011c0cc859d090e3d5c02f83cd1365121e243904490073b0c4f289bd0ba2412237dc03300562f42243c59d090e0f441e683b9056e33c4155804703321ed437986fb2f621d6472d8e2915d657e45058eb92a1612d42538b9f20d65d3c836907700411bee37982ab1006052c0a695571d8600ac08d808b0112020c1d690490df6032c5f784611e4a282a243c59d008e06647ee89e9029605340458083090e17143dd44878056032c36f8033062a0fe484584e12d465694bc88623090e0b0435c935295ff011c0cc908d15fd302606395bf09563a92603cbc906e52bfe85e8f088a77167cb4e8410890f1bcc3a187450a7657e47258b9e875b2bfc379908b01a2032c36c9571005a00ac04e96b10956265c3a1854283170eb40c580368397072c2434a1ba18e286c8e249e193c2448250aca1523912fb67dc90cf034e473a5f4d0eb034e47b23e0c78b1abe6304c8987c097af5abc9654bd18f16418a5e5c285294d2f1e86e8fc7034e477a4cfcf7d2126069c8b34879933e21e25c4cbe905e6313a4b9cda91d29200e39f874d0e8e1d44c0a40e5834e3f9202dc55d2899011e5e38047100603941ed83d706320c3c5c4878b1abe25cc27989df00b52e260238bc71711259e21c843b24f121c639d91408a8b16f42ce404781ca011c9758870848b264c122854490e303944018bc710e21ee42b64871978e03946af878b008e2f2cbcc81d503b265ac02d9913126e4cc4438896702f209942a384431bfa2f125e5cbc701ca357c3c5914303a92f2632498b2978f171c07249e9829a052c041979a8e273d9438989e897832f0493f4bc5879a0f64bea4bc1a4d2495482c8fcb04b63c4a3acc75902d23ef23acd1d702ca42ba398c25b072e1cc47628e912d6e003c3ac4bbd9e264142389d55f20da17448a8924303da49d237dc7250df6) (ReplayFast.packedGroup 6 0x64c38183b5072e011c00f80c705960c0c40d87d10785031e07685b9261d007e0f580c703c20a6c0f5843b0a563b1402787eb319e0b3400f40c79d8a013c0dd829b1f321fac1e08bf0813b1c3c38c8ba6804350e429581eb1eee1cc200fcd1b2cd6448a00cc019003e38f48894011805a008c0158287132d002e010800b013a004406380dd008e0ec44f48f570b0604642df87ba8233011c1d889e90f3e0c3c38a8721100a0aec35e40dd80160f5c010831501ba1eec2dd87b1057103760058313060e027400880470762031caab83d70ffe052cbbc8033005603b425e8bd110e9031eb57809c818b41844d391ee813b002c1ed80210f3e002c0238011013a031401c8fdd0b761ec48a580dd08225efa062c0210016004401c809d0f761e7c18a97bf0dae452c884409d8016008400880390f3e011c2c685852aca0abc152831507ae02742dd87b101ba2fdc3078ed10e4e327494b409d862a1eea01cc80f0b0a5f52008c3d10017011c0058011018a5a5c01085bf0f76004404e967900160e541c9803900421c0c1e68fdd0972160c99f893110c232ac0638f8b04ba10ec08c886d02ae1b54b2b8975176e1a6481341579fba4cfc379872c82333954c7140c7acf23f7499f8cab10c2452c49884b90e061e7c023870f0e32615c35e9747092a08b4af3890b217621b442580c7059612f44999049287a174412a91b2818f0a4c835820508ee174412690e5204d02763dd8039001600843cf820b0b060f3404e86f517f25ce204ec00b00421e7c00880390416160c04e80c70de655c2063c0210016004401c820b0f3e160c04e8119079a12e436c829507261c3c0c4936b05825d1c06392010552011cb7b88612b3e0f52063c0210f3e0044023800b0072082c2c181890e1e027408c96f7079a218425c82953112055c3c4865321ea031c184956f096e0f5685d8103126221b448588dd0f9a37fc12a9214861319245174119872a0462154c0c70b45027636c8647013a0f34c949012854f3e1441f82cd05a20684810420b879a3f7201cc0210b7e1eec00583cd008e004449e80250042161401c83612e9e082a01cc011008e24f4012800b079a00842c28039041716e454140398022011c49e802500160e541c98039004204662dc86f31be655c201cca1921fd004600580472d2e004200fc1bb036e441200cd1dd226e06cc8c64011879a0f645e29449101d002e01085bf0f76011c00593c5007200843cf8019002204340fd894b00ea007c08c85830416552ca53879f31c65bcc75c420b8042011c00c8011001604340fd80750232160c01c801f0f3e252c9e286f331c655c4b79973520f20a0c60341198f3e4f9c35785950de62e7c36b985f12aa529a00fc10d03f601d4a65879f07a6007c99f86470db200b4015809d132e0b043068228803f1e7c9f386f309c22e7a00bce9321ca024c7c0401180321c0c023800b278a532c01c802100223eec00b84571eb6096c00f8761020604640838ebf0b22245421c820b059650f4027882c84170a9c02380ed041600b411242a79e1e393a105c04701da028c01786f31f761e7c052932d0e321b547a884070f1e0f54105411988ae1d840818fbb04b63d6c3818119054e01345da891508722e3c7e242a788b6011cb8b41199fe23d1c0d29016803f004400c800b0072011ca308177122a3eec26681dd0e4a3d443c785d70695005e0088019008e002ca6580211c261b6409982bf18da080411480171e2e622400f85a30052255200bc0470016532c00882bf18da0804114861500321c0c01c946102ee1c947dd8457122a3d447cf878f002e10f433b4019808e046449e802500160ffc010858d29961e7c1e996c100320aa47f9401980421e7c005811907fe011c49e8025299600e41e996c12bf23a9c0ac8585054e0a54023810d1d7e1c0c00c893312ea291424f944d251a10e494842a7801604642708f008233011c83e80210b0a5f7400593c5299600e408c801124d208941538305080a48a487092551f964a1c946847917610c1636b986a854f011c0058011278a00842c2803924d23b8cbee871f0e4a0a9c2708404854f18c491490e1250e4a4494b83430fbd0466010858b0b1a011c00594cb0f3e1b644b0973502320f4c78b8935057e31b4482961106e50466005804729961b640088935057e00c401582290e4a13840058047278a5f7420288712ce900461e9800b8f7600e401080110b0a136cbea83b909b6008400885850de600e4235879f023212c42558ebd052a1c0c7a5852b04b6374c182881f10525f543928e07002e10c45f9800b2c4a3892005c295054e39640f5800a82330084008803909b61b64379846b0f3e011cab8830902321ad45704119852a1c0c2c28f4b0a56096c70686f32ae23ec436c98872faa5f7423585b90f3e31ac83c82a7006239640f5851d010e04649878405097641ac2798ed52899147660388fc89b7011c01080110f7624f401285850b72147426d8361261e0ee402244db8a3a1bcc235879f1416136a28ec58500260fbc1fc959d21fe5d7404396f317cd136e49e80250b0a16e415ec569150500463dd80390a3a203c010804707721bcc766805f1936203c23585b90f3e0a9cb9a9079050e0a0c008823389c2168a008ce59052a1bcc381889304b638343cc9571060a207c40d88231026)))) (q (q (ReplayFast.packedGroup 6 0x2c1e8858300061e7c8098e0d11263b3438181eb067a0a1e19583730fca1e2406c836904c20b2cc144205ae0e005a100cd931d71005e094805f039e07cc1e687bb0e0606c429583d1002d07463c4982906d104a6001812903a208143dd41d182524fc43da800300160f341d88195a69e1d240e841298016000c1d983b100be06642c583cd07a204a443987ba8253017c2958a6f0332163449d97dd0006334c19e87b52026383401481290142065419780d503a30da43c5837305721b549a441298e063d2ca1c8e9105a20362005c00307660ec400581292cf20804143829303a10a1e0018201076204a4a5380830d621ae43549857211a59e435d8cd309360a1c1ad4201876204a400582012e0e44f2100c6a90d621ae41d88129211a615c6d697470006525c3dd86a90d76126c78a83cd057608043138d1c85773a2400142938d621ae4354858519d904a61e6800b0762000c1d981292e0e4562094c12903e7000c3d787e4825307cc001812906ae002c1d983b122b107ce001812900160ecc35c86a90d6204942e092fa82d3374c0b4926f19e22ef47e0416982d20362094c00b0362017c0e783d10f761c0c00b83cd0a55005e74894391e960b441e3825b001e3a4a005c6b10d721aa400183b30762334c00b8dad2cf24234a539857010604a41a8835f090e07cc00584950eae18d43d78085010e1aec3dd8f150d12191451741f38d7207cc14987af06b50a4e35d86b10d7253e42e641f38d761ae41d185948253000ca4b82930762005ca5380032e9e1ac435c86a91b5a0ecc1e687bb0e0659e425e885b0d621ae48468cab0d521aec19e832b0fca1e2c1b490fd0596412443a81f30726036409491c885270ec400b86b10d721aa4c2b908d2cf25d1c35d80030766334ca2481950936035435d86b1050f27d426240178006525c00b42338d621ae43549094840b002c43940818486153c5ba401780060ecc1d883d506ae414c0018cd30d7202041ea835130ea002c3ab835f06ae0ecc1d883d10f760dcc3c5800b28921aec354800319a6005c1198f152b2227d431a93c681b3096c18193570709005e10287031ba612f435c8293005e024406c828709ca316c124808d0496109c74980172002001482540d9840a0a4c048802f097a374c0b482050d721aa4669833d18b60924c5993a1011a092c845840704fa109c1c28dd5104a5c743ec80d9200905a60b482ba87ab000c1d9808128920ec419e87bb0e06291c1e683d11d9a224c12d83d51ff625c416684310606207c4148a6f2e4110c62588e0c87ab02042ce808100060ecca2484bd087e15a443a887881031ae40018cd3067a0f5402f835706a25f2421885cd0a4214bc3e2804907a23b0c3308081266510c635d84118d3e16521eac6b10d721aa400183b30762494483e81950526046c09282cb0f761c0c18783cd0a56414c1e3cf4b04b6374c7bb8303103e1fcc2068ec487630edc00143a38e8e0d6a189c43f0571002e2c0859c8007002c18987530d6a0ea418983a300061ad43a9800b276a59e43a286ab0ea6183c309990d26ee08b21d1c3b500150c4e18983a28727480c8d281a121e10c4e1d8831307250ec60058003008e1eec02287a12bf2355c5c683cd271a2f2c042815687270e4c1d1c045259a002a1c9c00b0c42002c1da804500061e8402395f90f762c445c680290f561b5c9ce86f33132240475c846107463e742258959010a173451885390c461a2208cc7490e9d01160058003008a4e4c1ff40458006002c3d080472bf24e4c19980450f761ebcc6c92d72e0e0462184c8bd0e0e391a08cc00b2cb2011c001809b06c2020c3d1933500e65e9cb0583972e9e216c08c959b023649fc7bb83c710621fcc0a79138823306444c184670ee10116001800b27265e9c1b095652c161e8402395f90f6a0e4c36b808527264dcc96b872d008a16142e68a310231011635d8073010a021c19984a32e9e01144c2878b0c461a24184837c87270e9c75c401f8fa227b2001c01f0ea6000c00586b52769029643a85bb0b39007e001800b259a029400f43138b7e1672052c7b50016000c05292cc860b10e4a2642bb82be05b488d42b99fc21732154ce731eea443a00bc017209d0296052800300162e341e693e330ba055a143cd8f230d02961e9800300be1674001800b0de6011c973938d0d520ccc9f183d3079a3b345c687a131b2055cb3183730ee602146e498b3014a21e44b984bd0f1e2cac5018ba2849b5b74737422da2ee0dda105c0a90b1a065a03ecf7700f9000e00580030ea61ad41d4970707a65abc0c4d6931cf9046696a92d70f164dd4acd4003ae0e0464001800b25aa011c00583d9299659640abc3732cc6092208cc45d00070f4c00140dda45e0d0c87b409d84862e4cc3d8b391726547458a40218d1e1c1c7eb40038006007e00586210f75000e00583a70f42011cb579707003e0f441e687b51e96429c29587590b9a096c29080c71f62008425d8ebd1d8a10b4001402180165c1c1e896af1e960f343818020803f5abc005970728721c0c1d383b50f4216341e883cd0f6a404c04e8f4b1c1a14ac1828fb11c0e037400f83e50232011c14f878f0ba242bc7cc973b075a0f0451c411986961e3c14f40dd8e06008400540c7894e404a00fc5851c0e3d2c295825b1f620c14706800b2872) (q (ReplayFast.packedGroup 6 0x31c396415397de171ca654135826a003400e80b70c1a183c3418153014a3aa40868ebf0b3a170c3dd413587a60072052c7530c1a184c163822a803b04a41ee80b7001a04a4052888b1e3a1aac35181791c720dbc862872d003a3a8409a83c91b5609ac10f4135802a1c0c00980410ea60dac0018e6f1d6e058ca1e93dd25c61ed409a436f9d62054e3a9836b00065a6c77d40a5801a11445f782670c1e1834ba58378801b02940a9800d016e1d4c2d183d906ce000c84583b0814b00341ee80b7001a054cb83914b0b461aac35180a50e5a13c427b40a5ae0e16743dd969b0b863ccc7428e611e0e06dc0524153801a02dc1b787530c1a183c1ec836700065a9c2488ed1151e2a740a98a9686df019400680b72e0e452cc34849082a763bc54c400d801a02dcb83815310921d1435a8753079a4ed41ba82ed8d6a1d4c351845882a7000424886ab0d461cb4b4d83d32dae3a12006c0b70b3a16142d183d308e6000424880650726004c1e3836f079a054c17683851ce25bfc2138411001a0d0c28b8ed686df5b5470740b78be617bc05b412f8c1a183c4c3812e858f0f241b340b78bee129c09480b7058e0ddc77f95850d561834351872d2fa25fbc1b743778bba349424f42c786ee0b1a253c5dd016e04a477f9585049a1aac351872d2d363cf21b7cd2500260fbc306860f323e11dc77d8ca11a3d02deac28129016e17741b786b50d460b041bbd6d92d390dbeb3c8e2c8453111426040b78e8a1d4c05b83d706ed02de3a88745025217742a086ab0d661d4c3a5860d0c1e184c39e8eff016e0d9c1b78229011a0fac260436f8ea60d9c35186ab0e5a329a05bc129016e026c1c787450d561d4435a87530e961a8c39e8dab05824c84b3c808506de0df2097c60d0c1e2d2a05bc7510ea604bc05b85dd1c59128e009860d009a38046fb8a211be1127e3a887450ea61cf4c29437588ae09841ba4407880e3ada24cc6b50c1a1a8c161941d0f0111de0098e8f0c2e3bea234c5ef08cf178c79a445d8026010473e8eaf1db1058e0b1815d1c1511661b4906685770aec2ce445780260fbc3a287510e961834309873d2f46080a225c251049e3aca218c1230366053a213c0d32daa5bfc08f81b726b10e163a98369070a5a22208ce990ba23a5a1aac01307de1d143a8874b0c1a1cf413583550405101e009860d1bb23a3c5148efa87ab034c73380fb1b990f2600983ef0d46184c13594ea878f034c73b81031ccd0ec67768efb125e386a176c2ed1ae6095474543a380260fbc35996f11d490c4e18996cf1cf50e4e0098433086a3c821c2c01307de5a921a8d75d1d810d3e00983ef07910cbe35586b309810c4e0b6816b1cd50c0e7408e5f0346379a176cd731d650aee35986130c22064c4bc42b980f201cc27c42a7869602b4ad44293804a01d40a34227a69e275c1b98789313908760cc959b26a1082e31c89d8840300040018201062a0c3c102cb6f071e1b546698b6f13ae1f941b98789043908060008459000507461c789d682d301e403b8bee82531d146064001800201f63a2807c818f04542e384ab1d7e150a054c32b269e07441b9400187a6000204fcc5b0d15005ec718469069a3c52005c785269d000600b800b000101f63f2800280171d0c001835131b10006000800300163ae4024d4970f7500060008003002e0d7c1ab83b107a201243ce879f0f76167c3818e7f1cba3b246788f0521ca068c70295411bc901262d18003292e0f440008003002e0d7c1a8835700160ec4669833d0f7601f46788049134206c4001833d0cc25f2450287c502be1fa48b68f8322ea0a6441340498e06173437985390a5e031c0249679117e615a024c0491daa3b0c33097c9140a429c7bf809f12ba2354a09407d8b8201f204fc7c51efe27dc3f485d122d901f600187bb001601f4353812880fb0004001801706a21042000c003292e01f400b8003076626941ab800b0762027c1e88d932e0e1eec36b812500020bb40ce80a921d900063dd86d70e0606c4001833d0b1a16f40c6932d21da404c030931d0e1e32ac98790f32abe377c12e906d00920b4474980d9000249c44b38bb6813f1eec001955500fa06c400b8125076626941af835700160ec438183d1013e1e7c0ce809119e23c147028e931d91027e0928169033a02a480981b10006637c04f4169836216342de9013013f018438195552c16000c19e97552abe41b487982d102d101f600183b30332162c43980030766066421f87bb07a224ec00183b3002e04940058cd306a206642c5875704165f74a2489a506ae404c96398e3229e569c04584270c9601f200bc0170b96027a00bc09f002e17042ce40178f760f441d8800b002e027c10083cd2cf2000c195836921161bcc1fc8a3b2b490806b3c960b01a2033cadd802d0f7603bc0418085010e000c1e692c70cbe1c0cbd8833d31be0cac030857106d225bc879822701b2622412482a6813f07cc1e8809e832b354c15c409f80060e3c00b800b013e168c24c859d0f76000c094c79f0625027e3dd800b013e04a47148eb88253000c3dd800b076224ec0ca409f8762005cb3c80030f76334cb0580cf2b765ec432f809f119a096c09485cd31c638a42998539069e200a094c0030b2a1d1c3f24017802e04a478887bb079a005c102859f00160802102c205002e) (ReplayFast.packedGroup 6 0x1f60b089e680cb143c4bd401d86fe401a00acfbf1fb9004e2178416801b0034046801d02ee1d1435585732bce15a44f2844d0b92125c3dd400d801a007400983ef0d661a8c00a8f3f299a0194af596cb02865d6c1db8ef080cb003400983ef07f2029200ac00d1e5a023400e80130082019479c807d2d960cf400a8e3f009e0e2405b407d801a3ce40098f2d086a00740208e27014a145c0b380c700fa378c23c8f230e560f6476380bf1b4a03ec4e38acf2ed654cc7548521000235d4b43407d801a3ce479680131c4e145c0638167014a10d400e80411e025d749f38e03009a01f439583d91d8e06146d2825d1a865174a99407d803a552c35586a308110196006808d003a1d140328e270fca5b2a032c00d00fa378c00980d308f2019479140d3801a3cb400985170e8a1d4467e8ab51b9e3bc4000854080fb183c306807d0d0502de1ec8ed8811b0074006801307de3bfc79c8469016e3d142f4808c816f004c00e800d016e378c09480d3001a0074b65801307de183477896bb06be3694bd78d2082530034796801d0026389c28b80c701a711e42ff8f22816f00747a680a500fb0034bae8e03009a3cb400e8f4d1c4e059c009954b052a10d438180411de238bc15b8ec7030a287c74d401d80fa01d403c801d0ae604a203ec00d1cfa034c09a801d00260fbc2b4974f29a2148405b8153011e11347a2801d001a5344c478f391e6a3c8c009812f00fa2ae423c83511bc5054e009800d311e3ce421b804102b205cc0bc8e271db238fc08e825f128504be006812f00fa3cd2097c0130c1a062455f407d803a01f205bc00d026a0074a68988f1e72004c1f7812f07f204d405b801d001a5344c478f3902c601f479a40b7801a04d400e94d1311e3ce4307860d002610dcba783ef0e8a1d443a5873d1ab63554bd7865b04060cf44e3800d1cfa034c5678153016d058e306860f159104d6006816308e60074307860d026a0a9cb558e7d1e5a034c0b58f3509563c640b4854b327601f4b588adc82d30034009812f11961cac12e8ec682c704d40b4816283130fdc57a4169801a0074307860d026a0a9cb558f2d1e6a12ac00987450ea205a42a5993b07ee150c6be41698026003400e860f0c1a04d415396ab1cfa3cb479a84ab1e320f84029816b01a610dc020812f0e563b1c12e8071107620dc1fe81690a4254cc32c841482d304d4006801d0c1e183415396ab1e6a12acb688d3282c7003400e860f0c1a0a9cb558f2d1e6a12ac3a287510a86373a0a9d6d908b904d6c1f8065003a0034b5583930c1e18343088e7d1e5a3c8c069816b026a0d3422293c70a421454ba58ead08961b2a09ac00d002600741a580ad1cfa3cb40b58f19026a157c42b88450c4904d600696d08253376c0b4805900ae00343078f391d5a3c64b68820a803b0034233801c818f18343078cfe803b1ee400e40b7801a396cace8188803b00742f3808d801a3cd200ec0a5001a183c30686831e72004c1f78f45118e180405b85ad001a1d143a9874b0c1e1cf41f5801d010e022c04683d10746115c24c40b7801a183c30686831e721d143a885432da235ea052c60f0c1a1a0c00680131e5a3ce47138517025d0076778800d803a00341ec93f4803b003405b801d02d201643a287510c1a183c6948f7b2d0e278c4e989d90cb23cf200ec0c7001a008c05286470039031e006860d0c1e22ac44e88a3018e1d6c3bb86590a921e4200ec0b7001a01d4039807700f21ad43a98001100a0ea400e40c79bb605a402c860d0c1e2264455889d1146196478140a5801a015402c8be6803b161450e400d803a003405b816307ae180a00ec0a5001a02dc39e801d02de031c0a99460818f031c09a401d803a003477b401d8252031c052800d016e1d14355860d0d46184c0b1872d32fe0f3418981f106be115c314822b011235d499a8f1d060600720f8c0a5016e1a8c3558129001a058c396997f079a0c4c06383d50b3a1c0c35987510b2e4c7c00980411e7a3a7476e8f3109461e3c12c4129818e04a20a9d0a30b39031e05b80a50ea20034b4281fc814b031c1ed80a48253019409a40c78252031c126800d014a054c3a9860d03e256241b38ed108ee2a5a0f8c3d70149054e35586b303e208a428a4129814a18343099537018e65f43a9836b0c1e04a4ab2914b07ae3b4454b8a990f2e2a72094c0b7001a029418a8162818f0f44052c6b50d4604a410f80c7058a029420340c78252003405b87450d561a8c063872d02a5087e09487450ea6087c1aa8374843f1a8c3558129016e00340b1872d018e1ad43a982c3079a0da417682bb20bd058e3a286ab02a71ecc3dd412980ca04a409acd25016e168a094c065001a1834307812904da1a24222832e825304a4acb800d016e1d143a886b50ea61cf4bab8aed0b390036b4e83d70019031e05b8848801b003406383d902de1d147b040c7801a02dc35586a3018e15a4b77859d0b7643143dd40c782520f740638129001a1ad435196d9058239bc09a933f080d04d605b86ab0d461cb477d96e71b45031eb4e8065016e0d3c306860f2e9604a435a80870d460034b6c82c102e25d6a00ec3cd0d461aac3968703002601041f786b30d6a1cf414a83b71c42005471c8ba5289a3aec719804f1bd50036006801d016e1d1435587510d4604d486295c702a6))) (q (ReplayFast.packedGroup 6 0xd0412f80a881a700742d087b70b9e17740108a9f28ae2b4445688b11606050c56f86710ef213f42a688d9068202a678f8dfb1cf100862d0801d0bba3644991945715b9007604f85a10b9e00843db801d0bba00340aa833d102a10fc0a9832b071e02bc1e883b706d20f940548e0d04123314069816b038634ac48d8c0283870efc097416b931605aa069cb59169a246c58a401d8f6e008404f85dd008e090c2d080d3038600740688587145620541e683d10772383414a95a307ca3314121820b025e0f041df898b19aa331c185826d2849082e1218d87195a25046b040d1901e21e44b983cd0f1e3b3200ec5a1008e205412180d3038633149c98a2b079a0f440e48e0d003a07241f280d1043e001c1b9878f2e3a59ac1a1923083871e7cbae82a70c3e161c12c992b3142582a069c04716ce2ce409d85a928ae2dd2010c5a10b9e00844bf9737009503467eb89e10376484a010c0d10b42027c2ee87b728ae0082067cba3304e2e72010c8150b421e7c126802103860cf40a9832b071e0f441f28369041202a466280d30b0e316c06782c71c1a05aa067cd2d19f2246c60240a986560e3c1b480cf0151070e17683b9038608f2010c021076e054a010c295102a16843cf82ed047a161c01082cb2b820c1c181820b1c1a0f3418483e5198a1b0c163830b17da5f3c1368d5c861742acb484309ae763f6a181d75d1ba237d418487072109008612c802105f20c0c1dd8c7119b225046654303982a31244a08c3a85f331941dd8cf884b35f7404d8259127a56744c983cd31b20dcc042895e85db2e8c59e8b7916d62d4409d854d1c4613ba126c8150b420e5c484899927260a9c0c9817b03223314010824d0596570496a83c5079a0f4441883e51c1a0bb2126d39304990bb615a826b058e1f2c8ed82f91f490b1e0289827146909ae1358bd4856b5cec696952b1809093631e824c84db286c50a85170f1e4302135cbe312822eea126c2c1049a19746938bff309e317a126cc651a5a613c6024241a87e2e8a105cbc70416372a11ec2b501a505561d9832d068a0d9c13594b1293e596435494ea81a3168404f85dd0b9e515c40a8241071e0f940a983b70d860cac1c7836907a2242419e87a3015e080c99180d12b82033c66280211c1a0efc0fb815512fa335cbe798cf303903460a983b7071e09b40548020819f5d74067823d2cf64402054c0d1010a02a2120c7a3015e0904372824d1ffe4c8c6c88cd6849b1e8c057820281a7203c3cc897307a2034a120d9190b4226642c38589272626640c9817b0dca080c991824d2b824b5414583d12f4a08bc120897907da103cc4a8bdd19163434a938d34858b11acc1e42a798c22662010d2d11ed20f44010420b8e0e3d7a0e1ca2b32563f62069c7071125027e2d080d30bba070c04f82a68387141c2a0853f0f0e1114345932b2595027e3db80d30bba16843cf82c30386161cad380890116027a0e1c5cf015e19540e187110415070e2e780af0e2219540c481c28587052cb57850f2ed1070e9be81c281a7168406998c10b4225fc2e7804b054f1edc15342bb95620ef454442a78caa050c0b4865526fa0612069c5a101a6169415d85a10a0e14fc222963d054d0aee2d080d30b4a0f3429f89a906e50ad6bae861e854f51fca1883dc81a7195406987b702860614139c6e502d21e920c2c243159a509456d41698eea64c2069c5dd0f6e05a40a981690b420f341e883b301a65f742d085890b0e1e7c62d8675069a08e20b5c1c9319e4522069c00d0f3e034c30f95f91c89034e1f2833d01a6331443c87991d9a224c7068439319e233c477854d119105a60b58169030a28ac12cd75d2085061632a81c30416061417886c30e3508a6b2c92d502ad061632a820b038616842c485870f3e0f7413983950452061412c960b0e0237bc49f84c084b3632414086830cea2fdcace813284534c140c89659066600dc1f689a9088a0df43c4947e82d305ac1e683d102d1087e72490b082d316842c4879f054e096411483b902d2087c7a4812e8453090c2d085890b0e19541da83a72c1608a409782bb0782300ca8f82b51a550aee61b94251889096615385a10b1219543cf82bb077205a410f812f04da09641dd8ccb19f2509466c42bb854e16842c485870caa0ed41d3960b045204bc15d82c184b2652c6028bd5284a2f8a15dc6e504990ad605d8f66849b0f0412642a78b42162432a879f0386082c37281890f4e0a9c1dc816902c60fcc15a8791077a2d042a68b42854f19540e185890b0e0ed41d38229054e0ad4ca58b0b284a2c2215acb1b1642250458f42a796b62cacc278b1684b3096461d426d8dca0efc1e095fd18450966632942518910936afe87a50efa311a118cd912646311a114c1932f4a26a412083ed12f1087e006959d1416190c1b9420b97462de4a128b6a84071b940f8c1890f49070e1218b75284a2d9a0c4c7750efa2dda0b5c5a102d6203c069d75d08d65da426393af0a1a1ac406941859b22058a0b5c5a1079a11ac0b341698e022fe414082e7278e13020b3c6fb0b2d058e5a792ff1655054e1c78f2682872c0c56f942515a104d60068c88825f2fa47ea4129856a5efa069c4b50461031e5168bd0817f05ec0e140b782ba02da032c74700c9007612d801c816f06ec41340a59d0e0c2a046c075137d) (q (ReplayFast.packedGroup 6 0x33a11cc169294508ae0b18a650456357c56f422b801a2c0458187790a9a5094492963b27fa0fbc57b86f90db64e2c144967930fd080e27f8155294652ac3bd8afb25c6062e2be83ae82ab13fc23988ad11622c0c58086c302aa53bc9fe8afd0cda1b8cc1393df2f9e080c384415582aa1534c3693bd036648320b1cad101d32b3c068cd911599033e53294ab14c502763db809c818f1b0c3b286e32f9e609c9ef981d0cba093c028855902c61c22054c1a71e9d027606880c7000e16640678297013a09342d687b901522e0204ec0d10b5a1ee400394f10b32031c0678297013a062c5918b8317022dfc4c086c305d1031e3dc822a815353c405487011b6251a407180e9083e106c87a80c681530b049c1824d0151058e08189cc8153027c0b1878b0eb602a43aa82388457001c06880cf052e166415a409d801a1e84003846101a253c42cc80cf052e11cc2e797c129b20a2c3808db1125257dcbcb946901d21afc36d8493083e02743418b9504fa08ac01b86e5102a571419d82f11bba51dc9da90690e120f34b57885b06da084a15ac5ad29e20b0415a418b808e0eccb3994a92cb227fc0c542c18eea1dec4e8825917350ad6a5193e926fa356214bc0cf01a2001c2cc87b92e7e4fa4a78847526fa365a12cc937300d05664848046819f001c06885990f72033c6a28da102b2367a126d8df008d08e6509982682b31b0c50089fd08e6173ca788d9b0dc619749ef98272f9e1c242ad8202819f001c06881590f7211cc2e794f131be011c47988f717462dac5d08b9d2a623ebc06784ff0d864f7cbe787090cda080e127855932b9062e0c58903080214220acc7b902fe53ec10184730b9e272c4e78d631ac21b0ca788d5d0dc619749ef9827303a5f3c384843902da0944cae40d1800e173c05785990f72034411c824d02b2090a068c0af01a235146b68da11b3e15343bc892512825094b1d83ef192a1954a768d9481a303445d18b7916d62e84a128665172e1b6c4a08f2b19a62cf2126cd91264635aa11cd73f0312528c5af946f16d1080e3ad87651ac503460bf94fb277a34ea003c7b7000e1684bba8239000e03442d082032eea17740b4846b052d080ebba820315be08e62d282c684072b441f78925160506169f183ae82d72b94121946f15b503463db85a10b9e05ac00397750b42177416385dd04b2001cbba85a1049a0fbc16082b5030a130c11c975d0b0e0fa406841858f72080c0c24239aeea11ac11c9768856b0ad40b142c197462dac4928b7884b316844bf85a1000e5dd412c824d07de0b0c0c487b912124df416042c392120b0a12cc00d04b10bb6195977685872de45b5832316790b065b38b3906462dd2153c5cf0b6202ba126c7b9049900d6017803508de251a135c14b029a00cc135424d800e09342ee82a70b420b0c16042c78f1658fa161d7750362162411cd7dd080a021c11c42c18c3e5d7472242a783620a9c38842b588d65fe2153d7dd2b4e09ae0458404849b001c1f785a12eea17744cc8589049a090c13582430eea5dd414bc7a50dc21302135c00d1ac2249412c8d86849b0034bba824d04b205ec4849323272609ac136cd911a2109ae6c88d39191a549c5f0424d801a1624bba824d04b35834644424daeea0fbc484824d18ee34b468989411a0d09360bd9393056a09ac05d89ab052e11f4beb87072ff20b0211ec1bd225d062eb2c818a800f1ee4003423b97462dac2a68b7884170efc1e08c2283872dfc2be8b2282b32e043ba9519189a54a49f483bf1b2e15f466f41559b222b7a0a1c77701a502a63c5853d081e622cb1e809f964e0ef40fb402182fe292a00eca952161001e2d0801d0042001c0068acd048604c42d485a702aa2b6a003c00d000e008400e8131013e16842ee87b716062b0456897ff05862bdc66986330b520d4c56f980929e614fc3b993fd15fa103cc804007801a008400e85a1000e16ac0aa869302625fa43f2838f0f120dcc1178169270602a4c138ad90b522b2a054d81105750086006801d013e16842e780a902860084023897f02b1008612185a10bba1edc0108ba0828700342d085cf0f4617740a1823b087e02ba0a1c243030a00861618711024a569cbe880830042050a0c2c00d048604c45b385a902aa2dd2054c00d0b42173c054897f0476056621f804a81a71b8c9df40a9801a00742ee85a102aa061404f801d0bba04c440a87b703861c4409295a72d5e5f440418159067a567401083311ba23824069825f0f1e292405441c397462de42d48b6a82870cc40a18dd0830b16842e787a3000e05aec6080ae800f003400e85dd0b42001c0aac43f17ad001e04f801d0bba001c10141438f1e034e839920c800f1c4440a81252b4e5abcbe8808302b20cf4ace802106623744704825f000e02a44b1971c81530e3441593db138621dc4ee4021814257ca00ec00d013e20542d0801d01520cf401088a50486229c55e8acd0d9e0554557843f02a60cac1c7818515b60edc1f283692f6629cc104825f2e3a09ec05c82a0804300340548cd3067a00742d087b7013e2054361802116062b0445888ad15a25ffc57b876f0c6629dc1048155156610fc1c7827b02862b7c1f299450ce25c74bd940a9803a16843db85cf01a6090c5808a9b0eea169ca2b8acd0486236445388a5030a2b6c27e854d2f66) (ReplayFast.packedGroup 6 0x28b215ac009144e0ad2251c5b32139061e13c8186893f0ccca01449980b20154725441f80ae0154296426784ce27242a789b084cf64ec2a589e28397072c459826711521b94afe88aa84cf016402b841f04ce228a20fc1cb27d222ca147c05900ae099e377956e8397072c3da88a8839722ac37b88a30dc6015c02a81cb11060b941789162839701dc03c8267112201d4039805700aa525c516888707ae0f340e5909e84cf0ccc3c29402813b4bfc0704037a5ce064c0c8846b0b721e7c37986d5013a0c8c43e828f083e00dc7ac90b483b754849d282670f0e1be43299549313e1164285856703b5125e51f81d4892b0824a6f4485916a4bda23ec05500b242749e682b888ef1954c0c4475b27644ca1b5c76d308d003636c879f001a0daa237c475192611dc6578a9d008e11ba23bc47708ea324cbb78c8d27124ef223bcb3b008e2a7223aca9d08ea32bc23b8a9d008e2cec1a58c8332ce32343c198b888ef2a7423a93ce88df2cec96e846f18dd11d60238b3b08de52cc637446f96764b8c9cc446d892a3d32234c70126ed028e051832c88cf041c205445d8de20ecc0014459a6d211b222bc4392bc5112e21c816d0f910d661ac966a887f35bc6f4442782ba55e220ec04701c10afe091840c82670afc0998e130d01106e22784ea81a35d740689678882f174493b40f181f203c4818440983ee06040c18a5e815b0d2c056806087db1134ad54393885a11e4421892084b3177c1c940a599a62614a4f406180c209645e7406187da353c0308cc3158e10240528d4b00061bc2052c0a5186a0bcc563840918fa0fb46a782792e4e351cbeb807b329633f410486550db618bc39d84118006593a204c0611212330a1f6c3ed16c601842088cc287db02949718c3484b30184b0f40a5881231f4563841b19fa168c20b83ed1a9e0184661828b0e024bac1448d312646352c6ab82590daa55045e78d47014a62aa20dc417081231f40308cc305160d4c6a583330afa52c46a48bcf0c76351c36d8288882f2b1c204804716c60fb46a7973f1a790fb620483ed158d102603094d91985018620b840918fa0cac1c7936d00c1105e20b8d4b16c6106c89a8d4e88371024a4b8c7c882f58043d18397069641ac3ad840918fa0cac1a58775082e2d8cbbb83bf1465102619e841b08122d8a20dc41d084e353c1df841a884f633420ec3211a7a060cc63839f25ba30d413d8d4f179e1ed41a58503319245ac6a5441ba75235244ef952f1a61105e248824d00c110466af80608813011c56344078dc6458a1fcc54b04890fa63db83e884db0fa413687b71a2509b61fc826d1a1d10163728ffe87f31ee41f443f7800e18021f4c3f7156e011c1fc8d8507d232ca1fccab71a120fe418b8cb2880309eccb0839e87f32adc1fb80472ce60ecca6c857b07c10fde6858ab716aa0784688953919f50fb600197e087ab00041ea43e9872e0fa42e7804b156d0fa6b418d130b82266c97f85930b466474614812d09ea214a1f2c27b064254121d7c3bb07822aca122d3bd0baa174c3e393ca81c3038454083a315160914b2e8a7f14f64b7452785c708da5862070c3a3151629ec5448917149e11ac2e083af150e26ec3ba88830f4a4fa434b8a850f1219f4070808f322a58e418f980508e10ebe1d18a8b14f64c8c48b8a7f149e4dbc2078a8907462a2c9918a7f3116277c54243a3ac8a63345408a7b0b8a5a0c53f83a32779091612283af0f6e2a2c88187b932322a1a122c3e914fe0f945408245150a2a24c60854927be596a1f2c3e914fe29ec1f2832131be29e2122c3e914fe16c444181f926de0754cb58423048a263a1f4d6510efa1ee49be8a8687cb07e42d88a7b14fa07540bd98012f410f561ea91070db2011c18a94a507c30e3c11343d587aa0e3c02343d5878e552c0e682a70e0606c41ed85c10b3e2f021e4c9d703fe089a1e3c201054f16dc15343c58fc2244a1d8c16915be1de458143a9aa5a2be21d1c1810306293a1cad7eb1566008467143938bb6001a1c6d66d09861be4679438ba80a0e2ca3443899f9a466489d89f323c90e162f78006806f2544c9c803686f32d846608c33318e31ea073c18306425e8434e9504806b1b9c07340078be6001a008d7dd006900360068010808b00340224195801a06521bbc00d30e108ce006823286eb0034298436f801a282a1b6c00d15510dae0068ad486b700346e34355801a1c5a1a9c00d2ed90d460069108869f0034846434d801a41e21a2c00d22310ace00682b28677003448840cd801a0332198c00d0e150cbe006979c865b003443d4323801a24a2189c00d12550c2e006843e833f00340cf4309801a2672181c00d27150ba6006981485870034c4b42c1801a494215ac00d31250a5e00695f6851300349f0427d801a5cd212cc00d277508fe0068eb88473003442f422b801a5cca06ac00d01a9080e006835a82c70034afc4155801a580a068c00d2a0d033e0068484813b003435e408d801a1d5a003c007013a02343db859915d21ee45738d9115c902363db8163013a001c2cc80d10bba023411c825909fe033cc5694ab156102363dc80d10b9e2c0c0aa8a6504b22b7ca12865527fa1be48a9878909c6193c210841d047e023470840d195a22b3c3dc80d082c71ee42ee809d000e173c0b18203045608e46af816309fe))))) (q (q (q (ReplayFast.packedGroup 6 0xde4229445da5fe32c2229c3f727061dd4682437987820de2212d3e91a010fde1fb8d011a061ed49f48d0687ef340c1fb83790f6a341c2298425184d114e48b857d196110963da92e31a0d0de61bc8b5287ef340cc6f87b51a0e0fdc2128d8519621e2459a824725fe309a212ccfb0f6a341c5a98d050ef2114c4f78cb087ef011467d87b52cba341a1bcc0471569076613d94de808b07646a280452d062d82022c1d91a8a0fdc02281b1084a525c1bc44258f6a350462b842487ef07643db8d4483b301140ec8cc0808b2b1448483f71a8a117496680452f0d0fde0238b6107ee4b8c619445d87660fdc619845d1a8a1bb4562804716c20f04b3f8d4288bb0fdc61987b707660ed45628bcd08ba350437382f31a86000c8b195d31a7d01163db804487ef11c46a2847d32c611c46a28d4329b231ec3b387b707ed11f6a6c8ac508e235143c185af00065392238c57d27d234fa229c38f2cc510962298d4307ef0184697943b0caa197433d4275884a16b406f853e83b3076497f8c3283b307641fb82750ef634fa13ac1d904ea1e921fbc27507ee4d9469742758dd245a469f41d9a11e2d8202cc7b70f7201642a48b0316024f7c06f8afc80b31ee402c85ef25d501660ec805915ca15242d681db27be2b8a0ecc4712a2e016602c8d5f006e016419992e327d20384a968afa80b3016406fc5ad03b501663dc805915f61edc581877b04861b8c55887b716064ea462c82bb01a600da02cc4710ace15942a4875f08fa2be455787770f161edc580849922aa4ea432a9977077a0efc57980e1006e01642d881f931be07643ca993d201e037c1bf8ecb04e912663db8b012c4e528c572447d8a9211f49ef81f688fb11c423e87b715fa1dd424c94a315c512663db8afd0dca1dd497f8c5901c215ac01b447d8a924f7a238c4710f6e2b42238cacf08e25a04ca34471959e15243dc85e30bfa2b34238875b0dca1dd43c58d5f300e1f94551817b151e0ef4a5c80e10d360fdc8af8acb09f631d2238cacf0eea00dc1e083bf01c22a8c2be8acb0cba45520edc42503b5108685991cd01f63e6a176c0bb1a4500de01b8a6505da29846c88a6285db00dc53282ed01c21bb4afe8a6285db11c452f95c108e2297c2108a4d006e299432a867914c629743ad87752a3a0bb45284471806e4fa45324421806e29949f48a5f2726294c97f98c901c1107e95e97770842023a20bc5dd0be617dc2f783ca806f00dc52a44018ad2426a01bc03707f31edc05640378f0a593cbb785bf14ae2964531877907f100260048036801b002400643f7801226e2111c0090445029600480a4879700241fb425980120962008c00900210e160048384800f0024003438b801211c219dc00910d10af600482bc861300244a942d9801226d215cc00909cd0ad6004867e8527002487a426780120cea10ec0090f8507ee00488c283a70024a7341cb80120c2206ac0091331034e0048866811f00244c940798012147a032c00900c901de004897880eb00244bb4073801225b202cc00912c9015e004894e80ab00249a640358012023a014c0d50439009e20b9272804b153c3bc824480471b8c32e80d32c921c22004c05500b2002426181cb0046129c0234023804a008c0fd88d1004e23a403a807300ee01e49919758804b016402a87b1123200a401280090932167a014c02303f60094056802711d2234400480291e1a0a4c3d884d109322312012c00903f601d4039807700f2009401a84a32eb100d62e78023039616dc05740258b9e008c0e587a3015e07ec01188d1004e2252011c0090046171484e402383f601d4039807700f2008c4789759004a074c46040258eea07ec44797b51175008e12681ca8013008c2f3805703f6016402a802511760024962402580ae07ec0128267099a00d445b807500ee01cc03c975925fe4e4c46042678f6e008a02bc02303960a9c0fc9798804b008c0fd8027039623a4153802703f623a401185ff2f31008e0fd802700ea01cc03b8079056a0ae40118a43131a23a40128a1d071500960fd802711d2016448e82d880470ad402b84cd004a008c1c5819d0b825e6425a81dd015a099c2ec438b899a598405681dd0bad015e0398079056a0ae426681fb00ea015c02a80772eb2230437292ff20ea283445d42b983f6009c0e5805900aa5a0c23e89190b8a23044698a2511a10ad601382b9099a07ec1c582b52d061bf447488bb060600d445b438b804e1eea16cd2ff12890a3e0c0840083f701d403981b105b207ec1478055097a50b42c284b685b30a3c2ee84b70bd60a3a149c05905b24ac2147c38b213a06c403a807300aa07ec30f8293051e4ce4262438ba13a01640d8807300460e2c06582930bfe13121e3d10d203e07147e8428f80aa40a2013c7b9004d074e3c5849e804f074c01383cb1459009e03a81cb00e6074c20f81fb008e009c1f041d3851e072c011802503a612e41e38196897312e402c80550de611ac26544c58396015452d801d034e584a25cc7b90402072a25bc0551eed0f1e100979881cb483407290f8851f173c0e987b503960a3c05781cb008e00940118d5f06160672147c1d300aa64d4a1641d38396015414783c703a50a3e147805509790a3e14787b500ea01cc03b80792eb2238cc1288f0896b01d402c80790b7a15cc29f44a7871e) (ReplayFast.packedGroup 6 0x3ad46eb83610f5a0a5410a8e8c822720e40318e6d0186569c72640c38fde38d402e843080c7210440b8041029e030c0318eeb0a2e38640b795a704a63932031c841102e053c41e87d5106e20e40208e35009e0174305860902ea3b9c0d280ef0226041c08680711d6a37e46eb806304b60954b7580931d463b3c74682950f7a0d6408e8e18834b05d477381771082205c0a78839108a01043048607046e066e41b88411c6a013c02e860708861374125807102063ad470b82691d46066c746417582ee11342fd8572829f181c21a8433086e10ac7758ee71df23b940bb81150836367475190411d19030e41c8845008238d4027860b0c12181c0a78e19023a1ef40618dd7012637e42098ee509763bd2061c14f106e1fb471a8e19018618240208839009e182c08e87bd094a0cf402381a51c9a01746e2832f07fe37e41b881751d9e0d0c74682af1d6a096c07a807086e33a9c77a85df1ddd069670c8dc502f6069404b8dd7129637e20a7c8390fde010471a804f00ba371430586092bd6046c09287bd029e3932129c8390fde38d4027805d1b8a182c30481230f7a053e04b80951bf2375c0b181b1029d06860d381a11bae393499c8eee846f104c7724067886a019a0fdc60b0c0a0d0c10b406d8c0e18143c7825f087a19ca033c6090c0a145c1fe4063849e094c75a81fb1df1017602e8e6d02ba38d202ec05d1dd6058471a405d80c601740368dc50c1618243038e3502b6057c70c8ecf00ce0dc475182371022201c1c28e4d02461efc04b80951bf2058c6eb43858c161814c83885507090dc671a815f1d9e056c70c8dc506e1019e71a815f1d9e056c70c8dc500ce0e86751837186e2067a033c06d0c16181c11b881110261f740338df9039a3bd2033c80702be3b3c0ad8e1900da182c3028067012e024c7268dd7320e4c9c1c2c33d042e3a32033c1b100ce5d1476f4349846e3a8a1a3c39102c63f52173d5c11531048657b802115d1047e08f817b15a213f401b875b0a9e1de428d93bd15d2063c55981212a8e4eda090c3410d3652e208fcad109fa173c29085690eb6153c3bc91550a361e5412f82e72bda048408f8e570e710b9e56884fd0a9e1de41a0860715fa153c3bc82e70caa4552173c2e7081e454a173d48915a10ae604e8adf154a0ae41d19683006e4f0cc488ad28573027456f8aa52d0600dc15c83a115a50ae604e98cd15bd0a3637680e0850b245c15c8036813b09cc56d809d15ae1d8c14280e1061e2b740b495fd0dd22b64afa828d083d0a1656e8bd915490276552809d050a57f456e428584e62b6c374986515b109be1df8500827317d400340e78272155c28d40218aea0a1407380470042066413780030b3a46aa137c7b904dd039e142826f08ee12645598a9f16060c840738f95006e1ddc1d88afd0b8e597a142c26f09320d1c14282e6868f1e8411f42e784de1ee413784990c2a15d42ce88fe84df11dc1378b01008e53f45d0426f88ee0e141a482e709fe1264239826f132226546128cf915661b9c332813b07ea5714715901105ee0bd42aa97de84df11dc1a4838504de2c0c02394fd174509be332826f2a3a4e4c5d7426f8dce199427f86c10c2a1da4ca695c52ebe3c2c17b82f511ea1c2433683e50fae20ac399826f0a2e1e341a3426fa02209bc39743e5a726247a1c2c2e708ee0e14559804729fa2d421c2c9a308ed0d2654f804709462cf2173c47705ce0d240238181167a0c8424f434985ce11dc30a876909322a7c4588b0114ca1b041f2834914ee1b7c240861907de07e41c2960e89032c043328b0286931b04190821104f654743b58d8d328a126c1a443e5953e11dc302832109322c0436085751b4e1dcc458859d07ca1b7c53b821104f654743b58d8d328a120424dc6670cd23eb21f2c49908ee118427f83e51e160fbc24d84cd0aee38aa1f2c46115de185432a865715fa548437c864d15be58bcbf892f685cf0b9c2518a9f07ca29da251d4fd08ed0b9e23b82e701ce2a7a173c47705ce039c65642e785ce11da24fd801093d0b9e0c180e72f42524434e8c150e026554140830705ce1ccc117824726e232a223bc4a319964f0c23b44a388ee321424c93930f422b445ea817f25a654741f78655277a34eca908d5d0cae358436b988106a2422a23bc47716d5127e27f984c81bf16b406f963c893312640308ad1008e07a45b54499a82a2b0402394fd16b911f62e396ec88ef011c5684453963e15f45b241e982fe5caa0c9c0e108a63074611875b08ba0cf40c98c190a9e1de449389230baa174c0f381e90f2a50ec12f8cb888bb064c60c8c2308a630742a780e1008e424458e445388a61ee461044538326306499184528327148461181931842117460e8c17091611f4612877508ee513a23ecc230326308460b845d091611d60fb84718b8a116222ecc170326308422986e518461dd43ad94a318361694283878b18ea288a229c7b71849064e0c987b51849064e61187750326306ca518c168327277c9a34077832601da155c2ab019d1096056847515850fde130905c87d362cc1b94027804e47621bcc78b068901861bc8d0700c25dbc1f4406186f2341c1fb8521084a01846828dcf0ef24f7c8aa8d010caa574c2df987932d20112212c3790f6e341a1bcc42506f2309c1fb932326d209b21bcc45d1212)) (q (ReplayFast.packedGroup 6 0xbc02a801a80bb06c4009405582723bba009ce350082386408e802f1dd6004c00d402f803601a4304860b1c6a010470c811d006a013c0178dd701261efc3f896c900363bd42f081b100e23b4c736402f801e3b8400d89f1005e006c00792371dc10106020817307da006a020c01b001e3b8471a8eeb007e3bbc24491272e163b94019842f00c657ac41d8e6d0ff220bc0798e4c807f006c71a852700e900d60078ee1003600f470c803f1d1a00ec6eb80351dd604442468607053a111c71a931b04422174ac18ee500aa333c77c85271d9e1e3c4ee40358222111c0b982210069006e0078ee11b8a181c00d8eeb0892010401e829d1c3205cc0cf87870add010677a801b1dd601042ed8eee8083019c020801b1dd65d5470c856900363bac7738e350a4214cc02e8ee4808338d402080c31cd9019e0208e6d1dce38d472681230366019c6fc80970215019e726806d012202546eb8105001e019c770406d808239b471a81b30246013c30586090f7e1fc42134067ab3e3bba02ec6090c0e328a020c00f1dc2006c775817708923bd42f28572803738d40208e6d0036047409181131c31006e0368e3502360104736806d029e39340d8800f1dc2241c777801b0b9e3bd4a2482670926555200dcee7008239b40368067029e393402e813f1c3237141978dd71dde03f409e8e35009e182c304815102e2006c05885630bee64ea058c0b10bee12420b8c439001e3b8471a884f1076135c03184732eea3b920a8c0fd0872182c304855f2c5a5c0422f8856829f38d40e08ede827f06c471a8eef2cde39340df8ef51bf2041c156413d836238d46e2803d007638646eb81631bf206fc089406780da38d4033811b9bf2071476f406d808239b4773800f1dc238d4027805d0c1618240368e191dde59bc23695eb1c9a375c08d803b012a1efc08587f11bf20544033c0671de9042e07b8e35009e042a089d66f1c9901b671a804f007a047477a806d00ce37e407b810b01ae3bba085c60b0c1233d206bc00f1dc2024404997611bad01b677a8e35023a00f421c800f1dc2013c30586090c0e21bc09e87f11dca1efc0488eef2ec2375c04984bb1bf1019e71a852709763b92020cee701ae152402040638c12181c2938414808307740038eee801f1824302800f00823bac21a806707f638642398eef00c63b9c23c8dd71e9a01b473640d78ba202b2031c00f00823bac0338e191c6a181c031816f1cda01c40858e4d024601bc06b8ee48217003c0208eeb00ce3864031816f0c0a182421a8eef07f611cc079c0070b36161477a40d7ae1a57540ba4063801e010477580671c321824302843507f611cc77780631cda01c471a95a71c9a048c009c607002601d6772806f89563bd2031c5f50b45010600786090c0a01bc77380411cda17ec03183fb08e6168c777406380de3b9c22680411cda05dc08a80350496018c70c84370856053c77c8ee510220cec6ce88071d9e07ec746404180de3b9c03880410bda3bba038c0711c6901060378ee7089a010476781790ae5010677786090c0a003c06b8dd7008211cc1fd842b1dca01bc77380631c3238d408e80f2808303e40378ee71c6a018c70c811d008201d42158ee501e712bc6fc934b0ff9035e0318e1900de3b9c0d0844d0082017499c95cd091e393406b807508563b942578db31bf1035e3798dc501fe03cc75a8df90e4612a41b64075834238d4027805d1dd20cfc75a406f8c121814007843307f63bbc239806f1cda17c42d1406f8c121814007843307f611e46eb80631c323bbc02084731c6a0474027860b0c125d746fc81b900de032c04887bf0fb6408a037c5ef2e9d018e0078dc50c1218140b980631df210dc1fd847307da3b9c23c8dd7028e067c01580cb0f163bf2031c17300c60fb4773406380de3b943028609001e018c1fd847302e638d423c8dd71e9a569c7368e4d2eba06cc6fc87e32f1901be0b98dc52b5e067a031c45102e6182c302806f086610ac7738ee500ea3ad40318e6d029e045440880351b3a201c7468217042a0cf414a82990fce375a031ce3500c601c60dc80699bf212c477a406380e205cc03a8eb508a238d403181d309d63b3c0f68ea280c7182c30381111bae018c75182cf078a08d2031c64909da19d2007ce35108220e440b87d900c639b4007842900de10d4219843708563bac7738ef91dca035c70c8069021604446fc8dd703725d8a06bc7ef1c6a044c0dc8071895e37e2034c60b0c0e05cc2758348801f018c73688390fde21044068e3501ae003c07780690335003e09f8e19008220dc0078eeb1c6a013c02e8dc500e205c475a825b049e0e8476741719c6a013c02e8837008201c4125800f1dd604fc70c8173043a05c4773419b884e39320b8c00f1dd604fc70c817300c639b441e87d51072211402081711dca066c0878dd705465d5472641718c12181c209413f80c639b406b88390fde044eb648e3481af38d4061c1bb1dbd003e0318e6d106e1fb471a8549001e386408e8517027e06847738eef00db174400380ac801f181c71a8839108a05d47728041106e018c73680c31c9a1fbc3ec8841106a2034027805d0226020c0b88ecf00da3be4034807104ae094412d8e8d1d463ad40ff8bc905960b7476f8df90376103400780d682eb149c4c440698c16181403480ff01f2) (q (ReplayFast.packedGroup 6 0x4c81880f5239a03c407780d100d60abc6da406b81a2032c009903101ea473407880cf242603bc8db83631022201c03591f90c2e5684b878295067a0c7463f87e7222d01ae8db8363103220ec4088807002640c407a91cd01e2123409480ef01e2111c24691b7002640c407a91cd019e01ac74180cd095a47fc6de83df08250336066836d052a0f9c30a903281a3004c81880f50e564732065c701002640c407a91cd01e23a0c00d40138026033c2578dbc802703c411780cf1d0612cc06584af0952194400991cd01a20dbc8f240d1895212bcb7b954121725a0c26f857f05f60bdc5d540cb896603c404c80ef1d06032c25980f11d061aec068401381e23a0c00940f188420f448f240cf9d06041c22780cf021e04447cd842101e2493c3948271022e0b8416d84a930a21a32088c0cf1d06041c088924f0e02006a088c0cf239a03d4b3c9030821f043c08340cf819e03c48188f9b020b03d408291cc82170b7c00d40cf820e042c21080990c8e483a065c0cf0195043e02f920e82173a0c08384b309520acc8f24107a40e3fbc07e8f9b020a03dc90380fd2cf23e6a082c2b123c903de7ef920701ee40c207dc19313aa07da07cc5c703f215b2079d4d929520812073c26504c20d9206fc04f007a512a061c047018659745bb827501af4fa45cd40c3808e000cb2e93e916ee11645cd40c1800600da05ec04700dd02ce19a8b868163105c3dd4087a9063d640438aac812f4cc4a3c81270755019eb2c907c800f1ee405683db0f72080418a800707a200543958d792136019cbaa8f56800f02cc00383db012e02c2059c31b062a529cbdf83db012e1ee438a835b0159001e05e83db2aae001c05980ac817b0c3c18a83d1040902ce04b83d10e5603aa058c3d11455025e12c820080e701cc11c4095ac0e011a048c54f048901f69f48ae280eb4b8c07040718f721242037c06f152601c454f846f2bfa51bc548828d00e22a7c9f49369153101be03e849108de01c454f877500ea2a442a793e90f4a4554376865500dd01d60388075153d022e149914080fb01f4547846f0eb601c454f88851112166454687b915364c8c548850701be2a649ef981d1fd251cc2ac84d3139901f603e87b9153501f69758a9100e24c8c54f40778b8200da03ac9df27d22a62038ca8f2ede2a443db87b5153611bc24586fd0d0e2a62037c2e701c101b637d858e80570edc01540698eda039a033c72106a1010639f80408037043c00d405780ae01da031c7550715017e2f68138802f1aec00b402180422e5a02ac055167a243c6384055807628441de8b1a807f63a4581403b877e0f0422e403584160be2017d13b23320704940402d800a39747798e05005a39fc0da879f0d721ab43d083d11e0a0bac76482d1163a0604591402d87a63bca002c02f000a058c01683cd1b2500be0029679005a0edc023402d800a59e401681dd1de6058c0158046805b00140168e5d22da058c0e691aa805b0014b3c802d008e0cf40e8838f055e0f740e6927b254649943f49156805b3bcc0b1402b83a20e3c8964005807e001401581cd00bd00ae01f802d230600d402a802b22f24674166910b049e3e0c07d81070816018c8d395eb221600bc0af83d9231500be019804f0076397401787eb087210b48d691a9234657840cf40638bf612bc03491a8805f03ec2e7804f00765a4405d8213005e469a016c3db00a900ae083816f00c60f3c16e80ed005a00ac1f0814880c7041c2058f83018200ec885810702de102c8c180fb0bfe469c2e7804f02c210e403184eb1ea6111403391a080c7469c8c191ad1f9e0974a094055807e001601a8f5700c60d5c8c5835f22ea0cf47c1916d1cba442c0ae804f000a46a40cf8055234e12c48d5405580da10b421991a3234214dc02a406d84ae03e401d971c800b095c7c1916d01f2442c00291a3097646aa034c0052345018e01a814b007e018c8d0805f096200d40198e5d097e0534135808b2bba23ea031c03f00be12c48d3916d00c646a42e88f8301f2442c25d8067a346149c1c9406380be3d5c2f1800080bf00fc8d5405582e602f201fc05f07a63b0c02a8123007e26dc0b083cd2f92018c2068f990fde1fec02e81ef07a2429a02ec5cf00023f9a01fc03f00be0f4c01a83cd2f92017401f805f07a600d47d3805513f60f4485386610232067c39d831302e6048c76197c9081a1fa43fb833d1042011c0a4806705960b8c17e829520bd019e01599592c21018e02f83d1007e017c1e9803500aa013cbe4815f02463b0c206805d03461fbc22b8f7f0076429c03e84af23f9017612b825b00ba22e4330405f806a3d5cb65833d00c600fc02f82dd0791018e1ec8f56807f220401f405fa4d244e479b927e807f00d402f8f5706ae5f241af805d04ae0cf4761803f00a9017e02f8f57079a0dca02fd6cb006901768da81a31f4101567b681a3223901063a38202807f048c0af993e806b116c1e9805e805f17a48d5401b869e0cc415280ce80275d74b3c86df054a08aa007ceef0036003c770844709125d0400d800f1dc2111c02a801300e239b4244924b0e06045402e802f1dd600fc71a80411c32047401a804f1b8a182c30486072ec2375c0318ee50832211c42687bf1042035c6fc84b101da0d5429f82cb1d6a09b407d80b30601018e037801a80ab) (ReplayFast.packedGroup 6 0x5cfc6709393006a0c2c10c87a8824f631cc8c8cf8823f044c07393930e0604540c9811d080a319208ed4970f0a1edc20841138226525c02341138ac2173c09440e781ce2f4c0738a75175a1c0c0898115023a0d2c3db8c0507824c8c9d480bb04ea2ff208ed2e332ce3014bb780ba8227039c53a8bad008e044c5c48d8517864bfca4b8c0482275a0c602965d049a02ea078c7b70251039e07882950e060474179811f024e173c09481150266039c1e882590bd6044a073c2590bd649545d483d7002a05147b0801906e61e24033933501ce0922099c703052a03c408f8127023a0bcc20b9295082e173c094811507a60f446fa96790cc2496c7a593a7006904a612680ae824f03c42b0411f823a1b9c078811f024e50a45588d5f07621e92093c0f11605047e581870325c6045208ec0e101e204740c98c650dca1c0c08f811504625cfc62793e913be317208fcd5f26ca02ea08ec0f118ca1b94381839704de140408a82bb049a4c8c05d40f18f6e03c4a4b964500060382078c2790dce0bcc3db834b0d8e03c431b95d3292e11bc001807b04220834193994b0e1a638432a8ffd2f9a218c11793fb02820b5a078d4970dce0bcc3db834b0d8e0c9cca5870d31c202ac26687850f6e62e4b2780030f362afc2ce906481772b7405d9683023902ee0938243023e0d2c05d87b71b1102ee05d8c470dce2ddcb9f8fff1ad603c466b4127823e1ee41a5411f823e02ec623411f96ee524466b92e31b121e1408f82391aa201cc2889672823f1e142e784108233105cc0940f181e216fc08c40f18176311c5bb92e32766362205dc11f017603c46c4878529ca048e0009773000503c608f87a3023502ee08f87b71b120a2c3808b7702462f8436880f104da02ec2d381e91ad503c614587a1047e03c205dcb770e02047c14587b71b12048c5f0826d1f6e02ec20b8fe682470c0c13686cf03d235ac1a680f184861b94078411f96ee335ca598d89024616cc08f4123a96636243ce834b03c2048c5f0829704da5f8400085d7220e13441214123a966362414798911ad5047e5bb8cd729665f846c4411b96ee36249f492e30236360208ecd8902b2335c9f492ff1b0245a4623411b8afa311a08ccd8927d236045bb92e3188e15f448b8cd6822f0c5c01b4115817e090a089d1cb225606ec92d40818a9e02fc04041118ad2109493a410f8656636201fcb030f7600fc3bb83b104ea2bf201fcb010c2a00fc58183b70d920cac30d4061821e32f465d877500c22cfc08987a480c30444030826d022a288a030c10f197a32ec3ba806127ca07da030c0610caa043c65e81171975018665d942500c1045eae08193078254a208ac10f27d232f2089c10f197a1bb43748329032504460878cbd196a0444b2e826c822332d40878cbd15425cfc1268b3e821f043c65d976f04da5a0c59f98cd01de32d2087c7b7196d042e574810f31be02bc2e78d6d0216334c6d087bb0eb650ec32a87d31b2a19645c58d9a821f04441e983b3072a06645c28ae9076e042c1c78d930e2212f400085dd02c612c424e810e82232424574811131be338c1c789d70412334c05785cf02262fac13d92db1a2e537c17883dd07ee2dbc3dd840305b1044ec6f80af071e35b47938131065651d46ca87632a9a0112088cce3071e3c9c09889d70412042c195833d13fa28045c28ae902fa06648c79185220a057c0888beb28ea3654baf89db070e524421b882b18a25c7418381df22fa27ac0d4411182fa3944669833d0da209ecca294df04b65c7421a8433085610dc8ca91932322466c2fc817306ea37ca087cbeb0766338c13d8ae90da20e3c19282a1035e08240988e888217368402283ef06560e3c492936d1ad9041e08f8b02820b09d422c40eba17a161407540f7a50246640db91e481eb10245bf402b876e086c1c7822702a6543481a802a81e34c8c97193e9188e0e6c6c0402d927600b203fc00500fd03be28287790a9e51c412240d780065f2a068c6d3030d033ea63873881970c8413d80cb2c29006e00d9111204a07148e8406580ca11ac2c740cdaf2e0fa2061d369165502fe05f8037019a000ca4b80c2819b5914061c561017f033401b87b7082e2e8c47588ef017e03441e683d107a60ecc1da846f01862c5c5c185a7019e03545bb817b03224ba45b4814b09f6549409d94070eb2432c28d80b521aa10d4a2a40d1817e00dc3db84171746242496b80c30d762e0ca21932316ed02fe01b87b7082e2e8c5a792ff165603bc23780c306422e0c06b800f01e202fc0bd962b03120342078c037001e030c5c1879f08de0c841838281319204cc5cd81630ef60bacc7d80d081af0ee4c6480d681df1edc5a78ba325fe2cac22080d681a32ddc6078b68819f00dc3db8ba3067a030c5c1962701aa0eb45b4817b2a4903363b28b68819707041cf408b8b4e4bac973878b291a017cbee82c50142038c04540c9834e06f40dd8f6f2eba403205fc46f29762c5a04cc0bf078d01ae37f9376803738540dc823c802703c400980f701323fbc06491e4802703c4009801b0d423a0c358822b020a40c200dc01301e23a0c00d91cd01ea40c4bae82ab23c9004e0358013237a03c474180cb206203d48e682630216237a065d67901e101ae39591cd01ea40c407884e12eb9004e009903100d60b4c8f6406b8196)))) (q (q (ReplayFast.packedGroup 6 0x2ce4a082428163090c03c8d8719ee2c041c7832b067a13f451e8a410eca15343bc9155027e16a428c8795076e04c409b843704be300c1b4971d0da209ec504407980f202c427f94ab048502c603c83f9003e53f458040798f160fe405680791b3e16b418586292a3e041c0564079b1be1e2c056824300f202c402c8ae50b4a55fa058c775003e54640588c4d0afa4fa46cb40b1815a16b49c9962701aa4fa40bd87a513be2fec65282ed2a4901e612198df0a42007c03c93e904fe03ea03cc2430eea0efcb0e832125be2a6a00fc0ad003e00dc0fc807900a216c402c980732d61f0203cc7b71602133c6af816a803f02b4058801f169a090c3db8ba117b22ca403c8b3901fa11045ba8b990dd24d9203ccb4d04861edc5d08bd91652235c4a088ed17022dd41bf85070b4a1e2c9ad80b3082e01e200fc0b1015a1edc5d083970eca090c3ba8909167204ec46c833327262c5407582cb2eee4f8c5cc817b275254940d583c3016a007a075c27f165102c607880ac80e35a0c1eb8007016201c4028965901460fc403793972bbe1cda051c9ff000e538c0a3977329522ea2038c07102661242038c5cf0f76001e1ed8319061e1ed405187b907a202b400385a3057a1cac2e3909b07ae076c5dc4007814603ac18a847d01d61ee405181b1000e0c3c18c859d19de01c4283818d02cd03ae3dc83d10146001c3da83db00a20af4b10859c81471ee439580ad07a2001c01b83db02e6028c07b909b01d61672051c007006e0c3c18d83db029a394c2ce85a3097a1e7c36b80a301d905360b980ad07a2001c01b830f01c20c641ed90f307ae1ed40a64173800e00dc18783db0ad205cc2dc859d1eee52bc7614173800e0f4401b830f07b603dca57904282e304b46c98373099258420b6cd9b29f635720b3c78b31aa2ee42a384232281055682691310372474a07cc0f900a104361e9929520de167406a805103fa1cfc3a6874702aa059c086847e82cf16742d184652cfa059a084c17102da415408496f7010a4e4c96b93b312122fd49158b05163209fc58b417182e25bdc1c44171adee3244092803114560142018c33700621e2c082822c82db44ec94081bb23c9058638180b082bb2d44a568b1882a34244674414f836212f4a248f76829b08a41d7414b9c1a12c46e9414988d60b0a0a0cb2f16925474583413d8db65f6a071c30d01c611a209cc03703e61a12083c41721f503f607e86e52bfa045207ec1150eea0c2c5c094a316cd03be590857d16e503a62e78047061602ba06fca7514da51bc53540cb9abe02ba038c545006d014600782b8807f003cc6f82b8801f01dc0388b03001e008c01f87b90922041c0d8802b00de014406598c701c1032e36c8281051101460128ae8807f01c403b800f0f7600fc03b8071160201bc0288023318e634c01b817b03f216d40ea405180ee01c40378b030eb6003c14a80e131922bf40288406807f00fc0a040778efa008c03b97b501c100ae015885880ef54bc0078023077e629401b400f80ee003c074800f00ee032c5398d9114e9032e011800f0efa1d9427e942901c24c8c06793e9063e0ea203bc7b900ed003e03b8071329e01c453b8b030eb603f4070852107621c0c45888ad0046003c9fe8afd22aa1e4c3718407304e154c2a882510a460bec190971c801f1d6c03b84412b825ddc1dc8655063e105c00791550e72149489c407780e21eec03b8023019629a4b2e82850089032e24880770a42109403883b1004613f448b876528fa174c080851b087e4eda03bc521084a01c41d88491004629dc581810715a2455427e947d0ba6325c80881e503c610ec57e93b70cc6032c06f407182725a0c2908f0d319a008c0cc80370b9e14842ce8425253e46a40c181b728fa0112011c02309222ac403b8ab30eea01c4274814880e3008c248807103f216d403b8ab301de2a84558820f0796016455182b928de52d4a128aa715561954795846b30221a8436a86dd098203845578a672f6e09e4179849481df01c401184910b6a137c0779683156607e41e5805926460ae2077c02309221ee4557407180e22ac403b8ab30eea03bc15c813d15662abc3ba80230922022c881938281df01c4557807726462aca038c02300e101de09c802380ee2acc16480771566008cc668aa68047052c558807715665a0c01b86c30b9e008c07782b880471bf42e2847103ee1ddc011414b956201dc55985cf08d611845538aa128ba134415c8fe908e901de551814d0572052c985840f276e4bdc2669323155e51f4a518aa70f5206ec2358077329105360a68aa30296528c55385070f3e173c10786f30b724b9c97585a30dae420416081ca829b05240a5c775156105269be8aae828b1e24669879f04050506af78af6827f16a44e297b2827b2a9ca518aa282731edc24841338b62016449640518eee19743718e2b0206609cc059155303a0144127842d02da5a4430e888c824f609cbe7822f05e2010a07ecad115661b1c37382f30e1a0c9c07e95c50ce219bc20381d9116222b413c81330572049cbd9815f06f6578c3fa87cf20820b54b8e83af057e634a099c2f30dce571432a84072a422bf2093d86d0571047e2df93b281cf4e4c0734113823a039c089811f27261c0c08a8127292233e2093c7030226045408f80e7272600d4093846f25fe) (q (ReplayFast.packedGroup 6 0x5ec0608596816b570406a8655023d018699189df168626bc05a8b20801b004404f8061135e003499189df02ed003604f89df013e004403089af001a05dec648b20801b0044030832126ca1a5c1cf817b01820032030c0ad0f3e027c31b808f02ee01840bc846b13be03145a19973032505e6991961716861954c314177811e027cc61814183261bb49b289df1685027e9f4808f03ee11ec04f80c316fe0504589828102ee1dd45cd4177a6fa04520a0c0110ece023c0fb80ad06420a7447080c316fe52b40bd8141019e13ec9738b9b2ed22dcc44d854f2876000c1c183810ba6535c2ea4141864252b40bd877d25ce2dca05ad5c10caa047c05f80b4823f4da4585951d16e103d632a814081870044047965d27d203d45a780bb173626bc06140f5a95613ec04793e9272259742ba803701ea64cc001989f168503bec998036817f364405f408f806e023c0778177023e4fa45bf4177811e2db49f493650dda070a077c0372cba4e449f4817b27c605dc08f80ef0dda07c20bbd3e9164e2744501411f80060412047d393011d046e2d18064811f004401b93e9011e0b2c145811b023e0a2404e81770d2e15f45898b9132de2d5a0bbd3e9072e4d943d2817713be274208dc28b0d861b949be93ed13a1023e047803727d2018c37687a50eea4fa43d18003023604145cd408f802202b401b93e90d8a4d94376845280c72c9c4ef8b20802311bc6c8803702f22cbc5ec8b1b0e02000cc998b3300221dd43ad817f166e5ddc3c48247011e018a0bfc03702f22cbcc998b33000e000c3ad86e926ca2cc428392eb0f16590c32a81110b4505e63ba817914062c6a0bcc7750afa4f9459b417781de2d0a0bacb9d16f20dac5b54173851e00da0a4c0ad09161ddcc778b97013a2702053cb2301aa2df2047c37d011e029c17740258e06009200fc149003d00ae015801e80ef01dc00f40498092007a006c00d003d05ae6bb801e8013002400f4007800e007a00bc017003d059e0ca801e829b081400f41478402007a09dcce5003d04ce15a801e825b638c00f412b9e2a007a08fc353003d0476963801e822b0d3400f4111a116007a083c9f9003d03f6a0b801e81f71c0c33a40f78e064ff2079c7d3003d03c6c58801e81d7622400f40e7a5da007a06ec2c3003d035e480801e81ab619400f40c584fa007a05ec23f003d02d633c801e81671bbc00f40af8dae007a04ec6d5003d01ce3da801e80d71c0c34140438f72007a014c7b5004b01ac3db802501c200a4b3980d6805301ac01280e100861edc3c2964f0f4200040018cd300e600a2035d2d50f0a1bfc02183d1079a4f8c5ed806b272a4502035c5bf2f51010e3db87850f4240ac05786ff2f525364c3b8047017a3c3404e806b0086073c9ea93012a6a0f342ce966b0e820ba421280dd022102761e883d7013902be01289090839009601283d72079028e6cc80c4813b01c402380a307e10096b41802527260f4c3db94cb013a4b341e9965907b21edcb378641000608940378e530e6d027601283d32f0d0096012965906726372012c78510fe0094165809d2ba65eac81e409d8f621edcb418138804b009425e8785013a5e1c1d298d8813b12f47298f76804b007c04e82f30f6e0b2c3c2964f01ce00942df859d1d8500963c285bf0b8a550c095812d296208e4001849114da0094535409d8f6e1e1404e93b30166225c15485bf0b8a550c786812d0472000c05740b38f6e0f4c1ec81b10163532c11440af89221e14c5c859d0962557a04ed6830103047401b40798f72045203bc2a707a901261d980f280831d3402040458782588a00fc077003e358402482430f6e0114bb780810921012604e87b70f0a0124022817f0af213ec11c8078813b007c66380452786012203bc049008a5cfc04e404980ee5a0c0248077003e35840578d5f198d02be00f80d325fe30da024c04900ef007c5b34049ad06012400f8d372cba0112024c01f1ac10116024804500ee007c5b380b10166007c6b08cc7015e2d9a059c01f16ce02c4b208cc68163007c1858c810162245c6b097e1318e30da058c01f0b76245c6b04077803e09345664045803e0112024c01f008a007c024807704861edc0588b671ac2283c66340b181621edc121801f1ac230dc2be98251ab102c63db8243003e2d9c69b8d6107821de4a9f4077803e2d9c03b8d61122e331c057d2e327d230dc2be8d5880ef007c03b8acd00f3000cb224077803e34dc5b38909292e007c6638d61296601da024c0b10092173c3db80af00f102c6023809d803e2b3203cc4cf00a1007e03c9683003d01e603c801fb246007a03cc2432ede01e404e801f0b9e64ec2ea81e100a1027600f85cf2c8a047cbb7890900062b94040c02515b501e63c2807931722e0203cc8e511ce007c3b2976f16ea090c040945d28fa1de4242401f803e02cc03c809d01c224245f28242813b007ca6c83f9016201e42be824327d22be44a08ca480f30fe403c801f016602c462293e90afa35fa00fc01f0166064c1fc80b100f233543be84fd0eca033c9f4831f2a5a07da00fc3f9016201e400f83bf013a01440be8d4d0d2e616204ec3f9016201e404e80790166311400f83f901620efc9778bdf31922c3a059c3f901624b8c00f40b1816224245808cad00f202cc6c340b180f2361c58080b1195a) (ReplayFast.packedGroup 6 0x58c0a7403bacaa444a01ac93b0012410c6488163024a28aa00dc0430005004e026804f00360044097804d009e006c1dc82950022003c0048013006a06f40548ff8806b0f446fa8dd31f3640c401a83cd039100d6168809304b60bf440d87d901b5004e026800f0012006401d80550332004400d804f22ca16241dc97dd1276087c2b095d308c61c74043801319ce0322009c0e50012087c88f815b00260f448e6829b079a01640e4921321561e3c21e803480b31584ae9871d010e01ac37f8bf8809b013402ac04f0036004402a85e700be459202ac00f002200640cc801b009e01542f1841722c901562d383ca809f5abc00c403d814203b40428170807700640218073006f05ec010401d8f6e000200dc00f00320ee415b893b02c6121c055829500120f3400d814f00120d1c00e9039068640640de80b7201900be25e8008803300bc00780090e2200640088001005e0044007800904b201fa00cc02f001e0064004402f806e0f4c007802f001100de2f5804c806b013c9af40318086051a013c7b7000500860138021002202b40078031077200dc02683d1001252cc3cf81e1239a004c9078589079a47648f6825b077615840628035129a30544a48383287a15742ea403787a600c600880030022003c00480ad03c2008401d990729960f6c83e802724ae438c02a803d07b249ac12d81e125020eec2b082ff104200dc4b485d50206112a013c021002202b4007800903c2009c83e803100760f64c8383db2996000c92b926b21c6096c01e816500aa158401b89690baa040c1824055852a0ffc112922a807747942c291e280630f4c008800f001202b40f08021004e0f4401883b9052a1e7c0268013241e0f342c491d923da096c2b080c5006a00ec02a83831322265402d8150809b000c008403187a6472c2c291cc804f009c008800f001202b40f080030061009e0138010806f013c02681c680430044056800f033200240f0802080630f4c8b7402180420f4c013c003233100868b7800122c10046011806f0642014400780090022009c48b8021318e0384018879f25ce0a5c0bd94ad14ed00c6c5f8050804f0044037800f00a2008c00498c701160382010c06f0046003c00498c701c2591c028401180de008c028800f0012004448b98c701c24f0c574878329c900460118051001e1714004891727862ba2007c04700a2171c0238051001e0ee407c878b03aa65ac3e08059208e034c0188309092e0a0c08a400f808e01c40088047001e06c407c925723ca03fc0d6913a8023011c2e38050801b0c2c02840098102002402180bf0022181c5ce8735001a2cf45b5800904ea08ec0104011801a02fc59e8b6b001201e4008827504762de43bc84fd0681004600880090b4e02fc03c8b9d04821ddc0a19155081e1524163823a80433e4401b4011817e2e140048079017e2dac0068b3d0eb6004411d92fd006d00463ad80090f1609d42d68faf0a6a2e72006c00900f200340048d9100850036004807916d60034185804304762de448484fd16a200440a98131202100463bc84fd0d8623cc47b8cd3067a1d6c1db8037163209ec8aa851b124a1e54b1d86550ce219bc09b83ef2e3a2e5c5048632801b2dac479833d001201e40218417018e2e74484844116a22cb400683d1076e0664bf5918305e62c62006c33d11e6031c5ce832b001204fc13a8b78801300440068b6b00220034004890916a2009c0068011001200845ce8cd306162de427e814917450086008800d001224245a88021004f045c0854021801a00440108b970ec600242208b2d071e0cac056830b16f22dacaa681311e4e3a2447c83b704124d2432a8b1900f603f2010c011001a00242208b2d0f120e3c1958cd3015a57bc58c8021170a1e7c185808d16f22dac27d854b0eca404409899271d120fbc104807b020d0086004890900220034af78b1902e62d42004c00d002223cc47b80ad167a00245ce8063170a2dac27f802700421b0c9b49521020a01a49648b2d0caa000c34a87092b8a2e8c26a82f529aa54e2010c011001a2dac0048b9d00c62e140568021000e03aca318ba280c700340088009173a277c013c0ad0022003459e8b79013e00da004c011001a2cf431b800916a20c840ba8011001a2cf40048b510642029c03192e702f605741cf827702290026008800d174602b4008800d167a00dc004809f16f10026008800d014e009c9c98b19167a31540048b96814f181c008800d170a2e8c3bb8b6b0022003459e993b09fe0d0204fc6c516d5018e00680111746009e008800d09162daa008c6fd027100361ae80ad00c64bfc006801106160cf42b48875071e001c2e985d5099a04040ee803703ce051c01380d924c5023e21081c901b24522031c011001a0cf4056806316820c2c3b28b430efa152c27e851b169e4edc3ae8e1f289d018e484800c80c34bac2dc800901ce168a008c00d002224249f481f70882064c37695fd169d0046008803732664bfc5914011a7d2003422080ef16fd0036008808f0186027c0068b45135e2c8cc6495c1161a1954a8e80bf014d003604f8637011e00440068061016602d43c48141064226bc1cc8b2b00c614a448640b58022023c04f800d00c202d4ae080d501e902d60088321011e027c00680610ece11ac05a877d26ca033c34b84fb2972))) (q (ReplayFast.packedGroup 6 0x173c011801f008e525c2b08014804b0b2c0474023806e0f3404a804b0b9e000200fc037079a025402585cf003e011ca4b8560803f00dc1e680950096173c02383d107a6007c01187e50e8e4c1cb724023aeba0cf42cf90a7000a02840ce81250a563d2c3ac8286803f0f4c000930d03ae00641e68095015a007c1e680950ad1007eb0595a70b460a7c1ce805c80371584007830b003611ac056800903c200043cf832b19a6051c9e283db02a600ac098816f08ce0514a30812d081e50ac1f5814d05ca2dbc0d580f30ee608bc0be86550c7e07da00dc56100ed005e001800e802b006401080470fca1e240b540138006003c1ed80210f3e16041a2800102a657ac23381610066005c05e40038026000c004401382b20082001c023000600540099042802b242400a80488027000c00f8023002a00a42b08909003606c408440038046005400f80290f420ecc01b80210012000c1d38001004e5bdca418083266a45942b080bd0b45000e01080150766008c001801280470f4cb2c801f004600841f0804680470f4c1ec80b1002b007c0128035004600ec483800907a60052012c023006a00ec004801f082e009401396f700720f741d98050807300d40048023004e007c1e68108806f0ecc02240358b9e00a40658020804b01540044023804a24242f185e70086105c2f5801f006e008c0108035012e4cd40448228806b0024bea96f71eed008e9c980370042002400f83d1079a598c01196f706c2225c07d80350145008e0108909003e00a4b3196af1c76008c06640378012007c5c6938d259a0a441e6815732b212f2012c043054e009200fd2d507a64e4c9f1828b0042007c014803f01c60d84380804d0bce096496a817b0afa1e8401c8fb107a211a47a584bb065a3af435f8053006e010c38295fd024e05b201fd2d507a6013496a841707a24f8c9c994d9007e01463bf8020809b4b541e994d9040e4e4c9f1801f0042048c2ce804c803f007c00680290ac1007e006802129b2007c0578003023501360108009004e59e43bf404980060082022c047004100feb3c846880735364010804725aa4f8c092819701420f442344037a9b2008402387a102c615f444f814b04b2179c25d8f4b1f623af42168bc503d651542954023801a158200dc01b004300fc022802100a24e4c0128007009200dc3d185cd0b3a499401180392e5e00240268fe705324a5491983b307ee0892026d67901365e048144045806e0124004803f092201142ba802100a200940b48057121201bc1f992e3009a1e9404e80af0d2e1ba456c8afb11422bc414e8abb2876226c1f194410cd60e0c05c8c1e80af009400380490012008402880370a2601d2022c037009200240108051272629ac9f48045031629c2024c02100a2012405d8025000e00dc9bc827f01c101260108051004a001c01b93650dda4de407040238042014401b939301bd008601080231abe00dc004939102f6061497180368047008c6af8020804700940118049013a01360048037004a4b8c070801f0afa01f2024c023006e00240248af525c60384afe857d0dd22bc2024c023272602940248771026901260378333001200dc5738a6d25c6547407086592a5a2b8a011c0370012003c011830b077e54a45734037804a01cc01b805715fa00fc026805900920094078812080930094024405989222c0c5748adf0762024202bcb0300ae2bdc01f849131de2b4202bc0250086015c02c800f004a027401b8ae900b6038406e828b08aa0ccc24193b480b700dc2ce8a7716061ddc5748025000e1bac0688ac10222516406b4059804a02745818777006e2ba4669804309222efc5684057a726003caf79393001e18dc57b955932be216201bc057001a2c0c012800715a2168cc9d80af08ca044432a80590a0e00dcb14832300c1016658183b122a9015e9758025000e22c4456805115be088c0048b0307621d6c01f84910a9e455432a87950baa174c0ee81e303ca133421d8ceb025621442008167013a136457b94b515a100fe0218025804a00fc4848022807f00941cb803e804b003c9c9805901c2009400792e300ae09ca012c05901c201bc007802514ee0c9c055994b2e4e2bdc0b0856101ee003413a8ae915be517409e8ac080b30164361800f004a2c0c38081270afa2bf202cc00f0dca0a2c36193ed1b22300202bcd5f001100363db800d008604642d3816109ea4ba43aa80592cde0f641e9806706ce015c00740598b4e0034021816109ea046402c967100b60f2c1c68efd2905016e0048f59004d016602185a702c24ba403287470fca003a006c1192d0603a40c7800d001d0156a578026809f0664009403b802600e400485fd0076003c1c7892d00a2026420b8004809b00fc007402d8b3e00b201dc7a100124e349f186a90d62004c1bb8098807304343888008806f0c2c0074027804e0e4201ac1130e0e05543c792b080330edc00c4027915e4062010d8df001d00661da800e80271c440ea8008802334647bc803a801f004c00c801102f6003c2f5802700410056940913b038a416a007d645001e004c1ec8019002a105c01b8018802b0664235806c8027004c0078019002200d4008804d001e00640cc858500260f5c0278039002a24f4188830702e10136007801903321614009893b002200241ee9331178a) (q (ReplayFast.packedGroup 3 0xec83e823307b60e3c2b0811d044d001e0028017121200040a9800302de0514185946108ce40d4a4b801b002626b2002c0171212000c2f5803b001a0662001c0030b9e1edc09489090012000420b8153000a04946488010800b01fc00440038002000c007838f07ba001c005856080030f4c00c80310032007400a800307a605840008199000a06640174001801a000200cc01500060f4c027800d003e00643c285608033005400f878900060f4c027800f06160f441e6801902d60024027800d015a078401d960b23b200ec007833d0012009c88f8c91007a057c0928024803f000c087800e802b0f3404a80370096) (ReplayFast.packedGroup 2 0x84000801719a60e3c0a981d1000600140fc81f5292e0dcc1fb856103fe089c00398a516dd001e0b7809d026603cc09d93f32bd5001600b80030002054c0b78909292e001481a9461000e066401d85cd00820de435286b7005a16742504007800a005c001800102a6119ca4b8909000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37576 : (runProg 6 (evenMask 217) (s37576,get4 s37576 0) p37576).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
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
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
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
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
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
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h30 h46 h47 h62 h64 h75 h78 h91 h95 h96 h103 h106 h124 h128 h190
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u190 := posOk (f:=f) (i:=190) ((endpointIff z 61 (by decide)).mpr h190)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u143 := (R Z3460 u205 205)
  have u150 := (R Z3531 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s37576 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3472,(R Z6906 u75 75),(R u1 Z4 1)⟩,⟨(R u65 Z843 65),Z4647,Z7472,(R u65 Z843 65)⟩,⟨Z1744,(R Z5187 u124 124),Z1744,Z1744⟩,⟨Z2502,Z6082,Z2502,Z2502⟩⟩,⟨⟨(R u68 Z167 68),(R Z3982 u78 78),(R Z7048 u75 75),(R u68 Z167 68)⟩,⟨(R u117 Z1053 117),(R Z4776 u78 78),(R (R (R Z7738 u30 30) u47 47) u95 95),(R u117 Z1053 117)⟩,⟨(R (R Z1949 u46 46) u166 166),(R Z5378 u106 106),(R (R Z1949 u46 46) u166 166),(R (R Z1949 u46 46) u166 166)⟩,⟨Z2705,(R Z6338 u47 47),Z2705,Z2705⟩⟩,⟨⟨(R u4 Z352 4),Z4142,(R Z7173 u75 75),(R u4 Z352 4)⟩,⟨(R Z1206 u32 32),(R Z4900 u78 78),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u57 Z2091 57),(R Z5667 u106 106),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z6581 u95 95),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨Z609,Z4394,Z7338,Z609⟩,⟨Z1409,Z5032,Z1409,Z1409⟩,⟨Z2322,(R Z5808 u124 124),Z2322,Z2322⟩,⟨(R u121 Z3036 121),Z6774,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3550,Z6933,(R u65 Z22 65)⟩,⟨Z903,(R Z4683 u124 124),(R Z7518 u46 46),Z903⟩,⟨(R u103 Z1803 103),Z5231,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2599,Z6146,Z2599,Z2599⟩⟩,⟨⟨(R u65 Z212 65),(R Z4031 u78 78),Z7070,(R u65 Z212 65)⟩,⟨(R (R Z1101 u30 30) u150 150),(R Z4814 u78 78),(R Z7789 u95 95),(R (R Z1101 u30 30) u150 150)⟩,⟨Z1974,(R Z5405 u124 124),Z1974,Z1974⟩,⟨(R u117 Z2737 117),Z6402,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z395 1),Z4190,(R Z7200 u75 75),(R u1 Z395 1)⟩,⟨(R u57 Z1242 57),Z4928,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2189,(R Z5695 u124 124),Z2189,Z2189⟩,⟨(R u128 Z2900 128),Z6654,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨Z653,Z4493,(R Z7373 u46 46),Z653⟩,⟨(R (R Z1473 u61 61) u157 157),Z5053,(R (R Z1473 u61 61) u157 157),(R (R Z1473 u61 61) u157 157)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),(R Z5836 u124 124),(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6802 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3639,(R Z6973 u95 95),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u91 Z954 91),Z4719,(R Z7619 u46 46),(R u91 Z954 91)⟩,⟨(R u68 Z1851 68),Z5279,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2639 u179 179),(R (R Z6220 u46 46) u75 75),(R Z2639 u179 179),(R Z2639 u179 179)⟩⟩,⟨⟨Z251,Z4068,Z7107,Z251⟩,⟨Z1124,(R Z4848 u78 78),Z1124,Z1124⟩,⟨(R u103 Z2024 103),(R Z5543 u106 106),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u53 Z2754 53),Z6466,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z464,Z4238,(R (R (R Z7262 u47 47) u75 75) u95 95),Z464⟩,⟨Z1291,(R Z4969 u106 106),Z1291,Z1291⟩,⟨(R Z2238 u75 75),(R Z5764 u106 106),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R u121 Z2934 121),Z6717,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z717,(R Z4574 u106 106),(R Z7424 u30 30),Z717⟩,⟨Z1573,Z5110,Z1573,Z1573⟩,⟨(R u103 Z2442 103),(R Z5867 u124 124),(R u103 Z2442 103),(R u103 Z2442 103)⟩,⟨Z3321,(R Z6835 u46 46),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3756,(R Z7007 u95 95),(R u4 Z147 4)⟩,⟨(R u68 Z999 68),(R Z4747 u78 78),(R Z7678 u46 46),(R u68 Z999 68)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z5307 u124 124),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2674,Z6286,Z2674,Z2674⟩⟩,⟨⟨(R u103 Z316 103),Z4103,(R (R Z7133 u30 30) u46 46),(R u103 Z316 103)⟩,⟨Z1165,(R Z4876 u78 78),Z1165,Z1165⟩,⟨(R u103 Z2059 103),(R Z5563 u124 124),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2806,(R Z6537 u30 30),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z555 4),Z4290,(R Z7297 u30 30),(R u4 Z555 4)⟩,⟨Z1334,(R Z5013 u106 106),Z1334,Z1334⟩,⟨Z2266,(R Z5785 u106 106),Z2266,Z2266⟩,⟨(R u57 Z2950 57),Z6742,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z762,(R Z4611 u124 124),(R Z7448 u30 30),Z762⟩,⟨(R u1 Z1663 1),(R Z5162 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2485,(R Z6013 u46 46),Z2485,Z2485⟩,⟨Z3388,(R Z6871 u47 47),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3491,(R Z6910 u75 75),(R u1 Z9 1)⟩,⟨Z864,Z4660,Z7477,Z864⟩,⟨(R Z1762 u106 106),(R Z5198 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6094,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u68 Z171 68),(R Z3987 u78 78),Z7055,(R u68 Z171 68)⟩,⟨(R u117 Z1062 117),(R (R Z4781 u78 78) u124 124),(R Z7746 u30 30),(R u117 Z1062 117)⟩,⟨Z1961,Z5383,Z1961,Z1961⟩,⟨(R Z2716 u124 124),Z6354,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u68 Z366 68),Z4162,(R Z7180 u75 75),(R u68 Z366 68)⟩,⟨Z1212,(R Z4911 u106 106),Z1212,Z1212⟩,⟨(R u121 Z2123 121),Z5672,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z2880 u64 64) u184 184),Z6602,(R (R Z2880 u64 64) u184 184),(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨Z638,Z4406,Z7348,Z638⟩,⟨(R Z1418 u27 27),Z5037,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2330,(R Z5815 u124 124),Z2330,Z2330⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6780,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3583,(R Z6937 u95 95),(R u65 Z27 65)⟩,⟨Z914,Z4694,(R (R Z7527 u30 30) u46 46),Z914⟩,⟨Z1818,Z5249,Z1818,Z1818⟩,⟨Z2605,(R Z6156 u46 46),Z2605,Z2605⟩⟩,⟨⟨(R u65 Z219 65),(R Z4036 u78 78),Z7075,(R u65 Z219 65)⟩,⟨Z1108,(R Z4819 u78 78),Z7806,Z1108⟩,⟨(R u103 Z2007 103),Z5411,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 Z2741 117),Z6426,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4206,(R (R Z7229 u75 75) u95 95),(R u65 Z422 65)⟩,⟨(R u57 Z1254 57),Z4933,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2210 u47 47) u171 171),(R Z5702 u124 124),(R (R Z2210 u47 47) u171 171),(R (R Z2210 u47 47) u171 171)⟩,⟨Z2904,Z6666,Z2904,Z2904⟩⟩,⟨⟨(R (R Z673 u30 30) u142 142),(R Z4502 u124 124),(R Z7388 u46 46),(R (R Z673 u30 30) u142 142)⟩,⟨(R Z1495 u95 95),Z5067,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2430,Z5842,Z2430,Z2430⟩,⟨(R (R (R (R Z3234 u47 47) u61 61) u64 64) u191 191),Z6818,(R (R (R (R Z3234 u47 47) u61 61) u64 64) u191 191),(R (R (R (R Z3234 u47 47) u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3645,(R Z6983 u95 95),(R u68 (R u65 Z65 65) 68)⟩,⟨Z966,(R Z4727 u124 124),Z7641,Z966⟩,⟨(R u68 Z1859 68),Z5284,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2649,Z6234,Z2649,Z2649⟩⟩,⟨⟨(R Z275 u78 78),(R Z4083 u106 106),Z7113,(R Z275 u78 78)⟩,⟨Z1128,(R (R Z4862 u78 78) u106 106),Z1128,Z1128⟩,⟨(R u103 Z2028 103),(R (R Z5548 u106 106) u124 124),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u62 (R u53 Z2758 53) 62),(R Z6480 u46 46),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R Z490 u106 106),Z4249,(R (R Z7274 u46 46) u75 75),(R Z490 u106 106)⟩,⟨(R (R Z1313 u30 30) u154 154),Z4973,(R (R Z1313 u30 30) u154 154),(R (R Z1313 u30 30) u154 154)⟩,⟨Z2242,(R Z5769 u106 106),Z2242,Z2242⟩,⟨(R u121 Z2938 121),(R Z6722 u95 95),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z733,(R (R Z4580 u106 106) u124 124),Z7429,Z733⟩,⟨(R u96 Z1643 96),Z5134,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2446,Z5958,Z2446,Z2446⟩,⟨Z3352,(R Z6843 u30 30),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3799,(R Z7018 u46 46),(R u4 Z153 4)⟩,⟨(R u68 Z1008 68),(R (R Z4758 u78 78) u106 106),(R (R Z7693 u30 30) u46 46),(R u68 Z1008 68)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5332,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2679,Z6304,Z2679,Z2679⟩⟩,⟨⟨(R u103 Z323 103),Z4108,(R (R Z7141 u46 46) u95 95),(R u103 Z323 103)⟩,⟨Z1178,(R Z4882 u78 78),Z1178,Z1178⟩,⟨(R u103 Z2064 103),Z5571,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u53 Z2817 53),(R Z6546 u30 30),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4301 u124 124),Z7301,(R u4 Z563 4)⟩,⟨Z1338,(R (R Z5018 u106 106) u124 124),Z1338,Z1338⟩,⟨(R (R Z2289 u106 106) u124 124),Z5792,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u57 Z2954 57),Z6746,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z773,Z4619,(R Z7455 u95 95),Z773⟩,⟨(R u65 Z1694 65),(R Z5169 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2489,Z6022,Z2489,Z2489⟩,⟨Z3417,(R Z6879 u46 46),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3500,Z6917,(R u1 Z13 1)⟩,⟨Z882,Z4670,(R Z7484 u46 46),Z882⟩,⟨(R Z1787 u39 39),Z5204,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6114,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z175,(R Z3996 u78 78),(R Z7059 u95 95),Z175⟩,⟨(R u117 Z1069 117),(R Z4790 u78 78),(R (R Z7759 u30 30) u46 46),(R u117 Z1069 117)⟩,⟨Z1966,Z5390,Z1966,Z1966⟩,⟨(R u53 Z2725 53),(R Z6366 u95 95),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4169,(R Z7191 u75 75),(R u68 Z373 68)⟩,⟨(R u96 Z1219 96),Z4915,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R Z2131 u106 106),(R Z5677 u124 124),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2891,(R Z6618 u47 47),Z2891,Z2891⟩⟩,⟨⟨Z644,Z4417,(R Z7355 u30 30),Z644⟩,⟨(R u91 Z1423 91),Z5042,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2344,Z5822,Z2344,Z2344⟩,⟨(R (R Z3073 u64 64) u188 188),(R Z6784 u95 95),(R (R Z3073 u64 64) u188 188),(R (R Z3073 u64 64) u188 188)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3609,(R Z6943 u47 47),(R u65 Z31 65)⟩,⟨Z924,Z4705,(R Z7558 u47 47),Z924⟩,⟨(R u4 Z1828 4),(R Z5268 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2609,(R Z6182 u75 75),Z2609,Z2609⟩⟩,⟨⟨Z237,(R Z4047 u78 78),(R Z7079 u47 47),Z237⟩,⟨Z1116,(R (R Z4823 u78 78) u124 124),(R Z7833 u46 46),Z1116⟩,⟨(R u103 Z2012 103),(R Z5522 u106 106),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2745 117),Z6442,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z440,Z4219,(R Z7242 u75 75),Z440⟩,⟨(R u121 Z1271 121),Z4943,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2217,(R Z5754 u106 106),Z2217,Z2217⟩,⟨(R u57 Z2921 57),(R Z6678 u47 47),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z705,(R Z4556 u106 106),Z7399,Z705⟩,⟨(R Z1499 u95 95),Z5076,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2434,(R Z5847 u124 124),Z2434,Z2434⟩,⟨(R u128 Z3245 128),Z6823,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3691,(R Z6988 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z978 4),(R Z4735 u78 78),(R Z7646 u30 30),(R u4 Z978 4)⟩,⟨(R u68 Z1864 68),Z5291,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2662,(R Z6256 u30 30),Z2662,Z2662⟩⟩,⟨⟨(R Z280 u78 78),Z4088,(R Z7118 u30 30),(R Z280 u78 78)⟩,⟨Z1137,(R (R Z4867 u78 78) u106 106),Z1137,Z1137⟩,⟨Z2044,Z5553,Z2044,Z2044⟩,⟨(R u62 (R u53 Z2762 53) 62),(R Z6494 u30 30),(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨Z515,Z4266,(R (R Z7283 u46 46) u75 75),Z515⟩,⟨Z1320,Z4978,Z1320,Z1320⟩,⟨Z2250,(R Z5774 u106 106),Z2250,Z2250⟩,⟨(R u121 Z2942 121),Z6733,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z752 u75 75) u95 95),Z4598,(R Z7435 u95 95),(R (R Z752 u75 75) u95 95)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z5151 u106 106),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2472,Z5978,Z2472,Z2472⟩,⟨Z3359,(R Z6850 u95 95),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3868,(R Z7027 u46 46),(R u4 Z158 4)⟩,⟨(R u68 Z1015 68),(R Z4763 u78 78),(R Z7719 u46 46),(R u68 Z1015 68)⟩,⟨(R u117 Z1917 117),Z5339,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2684,(R Z6314 u95 95),Z2684,Z2684⟩⟩,⟨⟨(R u4 Z335 4),(R Z4112 u124 124),Z7158,(R u4 Z335 4)⟩,⟨Z1182,(R Z4889 u78 78),Z1182,Z1182⟩,⟨Z2068,(R Z5578 u124 124),Z2068,Z2068⟩,⟨(R u117 Z2834 117),(R (R Z6554 u30 30) u46 46),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z586 68),Z4309,Z7305,(R u68 Z586 68)⟩,⟨(R u91 Z1376 91),Z5023,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R Z2293 u124 124),Z5797,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z6762 u75 75),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z784 u32 32),Z4624,Z7461,(R Z784 u32 32)⟩,⟨Z1720,Z5177,Z1720,Z1720⟩,⟨Z2493,Z6046,Z2493,Z2493⟩,⟨Z3424,(R Z6891 u30 30),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3506,(R Z6923 u95 95),(R u1 Z17 1)⟩,⟨Z890,Z4674,(R Z7502 u30 30),Z890⟩,⟨(R Z1791 u39 39),Z5226,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2581 u178 178),(R Z6129 u30 30),(R Z2581 u178 178),(R Z2581 u178 178)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4016 u78 78),(R Z7064 u46 46),(R u65 Z202 65)⟩,⟨Z1088,(R Z4794 u78 78),(R (R Z7766 u30 30) u47 47),Z1088⟩,⟨Z1970,(R Z5400 u124 124),Z1970,Z1970⟩,⟨(R u53 Z2731 53),Z6382,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z384,Z4175,(R Z7196 u75 75),Z384⟩,⟨(R u96 Z1226 96),Z4920,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R (R Z2157 u46 46) u170 170),(R Z5690 u124 124),(R (R Z2157 u46 46) u170 170),(R (R Z2157 u46 46) u170 170)⟩,⟨(R u128 Z2896 128),(R Z6638 u46 46),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R Z648 u78 78),Z4478,(R (R Z7359 u30 30) u47 47),(R Z648 u78 78)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5047,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2376,(R Z5829 u124 124),Z2376,Z2376⟩,⟨(R (R Z3077 u64 64) u188 188),(R Z6789 u46 46),(R (R Z3077 u64 64) u188 188),(R (R Z3077 u64 64) u188 188)⟩⟩⟩,⟨⟨⟨Z35,Z3632,(R Z6956 u47 47),Z35⟩,⟨(R Z942 u27 27),(R Z4710 u124 124),(R Z7574 u46 46),(R Z942 u27 27)⟩,⟨(R u4 Z1836 4),(R (R Z5274 u106 106) u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2623,(R Z6206 u75 75),Z2623,Z2623⟩⟩,⟨⟨Z244,Z4054,(R Z7086 u95 95),Z244⟩,⟨Z1120,(R Z4843 u78 78),(R (R Z7843 u46 46) u47 47),Z1120⟩,⟨(R u103 Z2018 103),Z5527,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u117 Z2750 117),(R Z6456 u30 30),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z456,Z4226,(R (R (R Z7253 u30 30) u46 46) u75 75),Z456⟩,⟨(R u121 Z1279 121),Z4948,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2226,(R (R Z5758 u106 106) u124 124),Z2226,Z2226⟩,⟨(R (R (R u57 Z2929 57) u61 61) u185 185),(R Z6694 u46 46),(R (R (R u57 Z2929 57) u61 61) u185 185),(R (R (R u57 Z2929 57) u61 61) u185 185)⟩⟩,⟨⟨Z710,(R Z4564 u106 106),Z7411,Z710⟩,⟨(R (R Z1551 u78 78) u126 126),(R Z5085 u124 124),(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨(R u103 Z2438 103),Z5859,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨(R u128 (R u96 Z3310 96) 128),Z6827,(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3726,(R (R Z6997 u30 30) u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z986 4),(R Z4743 u78 78),(R Z7650 u30 30),(R u4 Z986 4)⟩,⟨(R u53 Z1879 53),Z5297,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2668,Z6274,Z2668,Z2668⟩⟩,⟨⟨(R Z303 u39 39),Z4096,(R (R Z7128 u30 30) u95 95),(R Z303 u39 39)⟩,⟨(R Z1155 u151 151),(R Z4871 u78 78),(R Z1155 u151 151),(R Z1155 u151 151)⟩,⟨(R Z2053 u39 39),Z5558,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u117 Z2783 117),(R Z6518 u46 46),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z546,Z4282,(R (R Z7290 u47 47) u75 75),Z546⟩,⟨Z1328,Z4998,Z1328,Z1328⟩,⟨Z2256,(R Z5779 u106 106),Z2256,Z2256⟩,⟨Z2946,Z6737,Z2946,Z2946⟩⟩,⟨⟨(R (R Z756 u75 75) u95 95),Z4604,(R Z7441 u47 47),(R (R Z756 u75 75) u95 95)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5158,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z5990 u30 30),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,⟨Z3382,Z6858,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3959,(R Z7034 u47 47),(R u68 Z163 68)⟩,⟨(R u53 Z1027 53),(R Z4768 u78 78),Z7725,(R u53 Z1027 53)⟩,⟨Z1937,(R Z5373 u106 106),Z1937,Z1937⟩,⟨Z2693,Z6329,Z2693,Z2693⟩⟩,⟨⟨(R u4 Z345 4),Z4120,(R Z7164 u47 47),(R u4 Z345 4)⟩,⟨Z1195,(R Z4894 u78 78),Z1195,Z1195⟩,⟨Z2082,(R Z5585 u124 124),Z2082,Z2082⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z6561 u30 30),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4382 u106 106),(R Z7328 u46 46),(R u68 Z592 68)⟩,⟨(R u91 (R Z1391 u75 75) 91),Z5028,(R u91 (R Z1391 u75 75) 91),(R u91 (R Z1391 u75 75) 91)⟩,⟨(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173),Z5802,(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173),(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173)⟩,⟨(R u57 Z3002 57),(R Z6769 u30 30),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u96 Z794 96),Z4634,(R Z7465 u47 47),(R u96 Z794 96)⟩,⟨Z1734,Z5182,Z1734,Z1734⟩,⟨(R u128 Z2497 128),(R Z6061 u30 30),(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3430,(R Z6898 u47 47),Z3430,Z3430⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3475,(R (R Z6907 u30 30) u75 75),(R u1 Z5 1)⟩,⟨(R u65 Z845 65),Z4650,Z7474,(R u65 Z845 65)⟩,⟨Z1750,Z5189,Z1750,Z1750⟩,⟨Z2507,(R Z6086 u46 46),Z2507,Z2507⟩⟩,⟨⟨(R u68 Z168 68),(R Z3984 u78 78),(R (R Z7049 u46 46) u75 75),(R u68 Z168 68)⟩,⟨(R u117 Z1056 117),(R Z4777 u78 78),(R (R Z7739 u30 30) u95 95),(R u117 Z1056 117)⟩,⟨(R (R Z1950 u46 46) u166 166),(R (R Z5379 u106 106) u124 124),(R (R Z1950 u46 46) u166 166),(R (R Z1950 u46 46) u166 166)⟩,⟨(R Z2713 u124 124),(R Z6340 u47 47),(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u4 Z353 4),Z4143,(R Z7176 u75 75),(R u4 Z353 4)⟩,⟨(R Z1207 u32 32),(R (R Z4902 u78 78) u124 124),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u57 Z2093 57),(R Z5668 u106 106),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2859,(R Z6582 u95 95),Z2859,Z2859⟩⟩,⟨⟨Z615,Z4398,(R Z7339 u46 46),Z615⟩,⟨Z1410,(R Z5033 u124 124),Z1410,Z1410⟩,⟨Z2323,Z5810,Z2323,Z2323⟩,⟨(R u121 Z3037 121),(R Z6775 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3551,Z6934,(R u65 Z24 65)⟩,⟨Z908,Z4690,Z7520,Z908⟩,⟨Z1805,(R Z5232 u124 124),Z1805,Z1805⟩,⟨Z2600,Z6149,Z2600,Z2600⟩⟩,⟨⟨(R u65 Z213 65),(R Z4032 u78 78),Z7071,(R u65 Z213 65)⟩,⟨Z1104,(R (R Z4816 u78 78) u106 106),(R (R (R Z7791 u46 46) u47 47) u95 95),Z1104⟩,⟨Z1975,Z5407,Z1975,Z1975⟩,⟨(R u117 Z2738 117),(R Z6409 u30 30),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4197,(R (R Z7212 u47 47) u75 75),(R u1 Z398 1)⟩,⟨(R u57 Z1244 57),Z4929,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2191,Z5698,Z2191,Z2191⟩,⟨Z2901,(R Z6658 u46 46),Z2901,Z2901⟩⟩,⟨⟨Z654,Z4494,(R Z7379 u46 46),Z654⟩,⟨Z1478,(R Z5055 u124 124),Z1478,Z1478⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),Z5838,(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,⟨Z3211,(R Z6803 u47 47),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3641,Z6976,(R u68 (R u65 Z62 65) 68)⟩,⟨Z956,Z4720,(R Z7623 u46 46),Z956⟩,⟨(R u68 Z1853 68),Z5280,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2646,(R (R Z6222 u47 47) u75 75),Z2646,Z2646⟩⟩,⟨⟨Z254,Z4074,(R Z7108 u30 30),Z254⟩,⟨Z1125,(R (R Z4859 u78 78) u106 106),Z1125,Z1125⟩,⟨(R u103 Z2025 103),(R Z5544 u106 106),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u62 (R u53 Z2755 53) 62),Z6470,(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨Z469,Z4239,(R (R Z7263 u75 75) u95 95),Z469⟩,⟨Z1302,Z4970,Z1302,Z1302⟩,⟨(R Z2239 u75 75),(R (R Z5765 u106 106) u124 124),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R u121 Z2935 121),Z6718,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z719,(R (R Z4577 u106 106) u124 124),(R Z7425 u95 95),Z719⟩,⟨(R (R Z1574 u27 27) u32 32),(R Z5112 u124 124),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨Z2443,(R Z5870 u124 124),Z2443,Z2443⟩,⟨Z3325,(R Z6836 u47 47),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3794,Z7009,(R u4 Z149 4)⟩,⟨(R u68 Z1002 68),(R (R Z4748 u78 78) u124 124),(R Z7679 u47 47),(R u68 Z1002 68)⟩,⟨(R u117 Z1903 117),Z5309,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2675,Z6294,Z2675,Z2675⟩⟩,⟨⟨(R u103 Z317 103),Z4104,(R (R Z7134 u30 30) u47 47),(R u103 Z317 103)⟩,⟨Z1167,(R Z4878 u78 78),Z1167,Z1167⟩,⟨(R u103 Z2060 103),Z5565,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u53 Z2807 53),(R Z6538 u30 30),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z557 4),Z4293,(R Z7298 u95 95),(R u4 Z557 4)⟩,⟨Z1335,(R Z5014 u106 106),Z1335,Z1335⟩,⟨Z2267,(R (R Z5787 u106 106) u124 124),Z2267,Z2267⟩,⟨(R u62 (R u57 Z2951 57) 62),Z6743,(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨Z765,(R Z4612 u124 124),(R (R Z7449 u30 30) u46 46),Z765⟩,⟨(R u1 Z1666 1),Z5164,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u128 Z2486 128),(R Z6014 u46 46),(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3390,(R Z6874 u46 46),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3493,(R (R Z6913 u46 46) u75 75),(R u1 Z10 1)⟩,⟨Z871,(R Z4662 u124 124),(R Z7479 u46 46),Z871⟩,⟨(R Z1763 u106 106),Z5199,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6102 u75 75),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u68 Z172 68),(R Z3988 u78 78),Z7056,(R u68 Z172 68)⟩,⟨(R u117 Z1064 117),(R Z4783 u78 78),(R (R Z7750 u30 30) u46 46),(R u117 Z1064 117)⟩,⟨Z1962,Z5385,Z1962,Z1962⟩,⟨(R Z2717 u124 124),Z6358,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u68 Z367 68),Z4165,(R (R Z7184 u46 46) u75 75),(R u68 Z367 68)⟩,⟨(R u96 Z1213 96),Z4912,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u121 Z2125 121),Z5673,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z2881 u64 64) u184 184),Z6606,(R (R Z2881 u64 64) u184 184),(R (R Z2881 u64 64) u184 184)⟩⟩,⟨⟨Z639,Z4407,(R Z7349 u46 46),Z639⟩,⟨(R (R Z1419 u27 27) u32 32),Z5038,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2334,Z5818,Z2334,Z2334⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6781,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3585,Z6938,(R u65 Z28 65)⟩,⟨Z915,Z4695,(R (R Z7528 u30 30) u47 47),Z915⟩,⟨(R u4 Z1822 4),Z5250,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2606,Z6162,Z2606,Z2606⟩⟩,⟨⟨Z228,(R (R Z4040 u78 78) u124 124),Z7076,Z228⟩,⟨Z1110,(R Z4820 u78 78),Z7810,Z1110⟩,⟨(R u103 Z2008 103),(R Z5412 u124 124),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2742 117),Z6430,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4214 u106 106),(R (R Z7234 u46 46) u75 75),(R u65 Z430 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z4934 u124 124),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R (R Z2212 u47 47) u171 171),Z5704,(R (R Z2212 u47 47) u171 171),(R (R Z2212 u47 47) u171 171)⟩,⟨(R u128 Z2905 128),(R Z6673 u46 46),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z4510,(R (R Z7392 u46 46) u47 47),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R Z1496 u95 95),Z5068,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2431,Z5843,Z2431,Z2431⟩,⟨(R (R (R (R Z3235 u47 47) u61 61) u64 64) u191 191),(R Z6819 u30 30),(R (R (R (R Z3235 u47 47) u61 61) u64 64) u191 191),(R (R (R (R Z3235 u47 47) u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨Z88,Z3647,Z6985,Z88⟩,⟨Z970,(R Z4728 u124 124),(R (R Z7643 u30 30) u95 95),Z970⟩,⟨(R u68 Z1860 68),Z5285,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2659,Z6238,Z2659,Z2659⟩⟩,⟨⟨(R Z276 u78 78),(R Z4084 u106 106),(R Z7114 u46 46),(R Z276 u78 78)⟩,⟨Z1129,(R (R Z4863 u78 78) u106 106),Z1129,Z1129⟩,⟨(R u103 Z2029 103),(R Z5550 u106 106),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u53 Z2759 53),(R Z6482 u47 47),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4250,(R (R Z7275 u47 47) u75 75),(R (R Z491 u78 78) u106 106)⟩,⟨(R (R Z1314 u30 30) u154 154),Z4974,(R (R Z1314 u30 30) u154 154),(R (R Z1314 u30 30) u154 154)⟩,⟨Z2243,(R Z5770 u106 106),Z2243,Z2243⟩,⟨(R u121 Z2939 121),Z6725,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z735,(R Z4585 u106 106),(R Z7430 u46 46),Z735⟩,⟨(R u96 Z1644 96),(R Z5148 u106 106),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u103 Z2447 103),Z5966,(R u103 Z2447 103),(R u103 Z2447 103)⟩,⟨Z3353,(R (R Z6844 u30 30) u46 46),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3823,Z7020,(R u4 Z154 4)⟩,⟨(R u68 Z1010 68),(R Z4759 u78 78),(R (R Z7694 u30 30) u47 47),(R u68 Z1010 68)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5333,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2680,Z6306,Z2680,Z2680⟩⟩,⟨⟨(R u103 Z327 103),(R Z4109 u124 124),(R (R Z7142 u47 47) u95 95),(R u103 Z327 103)⟩,⟨(R Z1179 u95 95),(R Z4884 u78 78),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u103 Z2065 103),Z5572,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u53 Z2819 53),(R Z6549 u30 30),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4302 u124 124),Z7302,(R u4 Z564 4)⟩,⟨Z1339,(R Z5020 u106 106),Z1339,Z1339⟩,⟨(R Z2290 u106 106),(R Z5793 u124 124),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z2955 57),(R (R Z6754 u30 30) u75 75),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z779 u32 32),Z4620,(R (R Z7457 u46 46) u95 95),(R Z779 u32 32)⟩,⟨(R u65 Z1700 65),Z5171,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u128 Z2490 128),Z6030,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3418,Z6886,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3501,Z6919,(R u1 Z14 1)⟩,⟨Z885,Z4671,(R Z7486 u47 47),Z885⟩,⟨(R Z1788 u39 39),(R Z5205 u124 124),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6118,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4002 u78 78),Z7061,(R u1 Z176 1)⟩,⟨Z1070,(R Z4791 u78 78),(R (R Z7760 u30 30) u47 47),Z1070⟩,⟨Z1967,(R Z5394 u124 124),Z1967,Z1967⟩,⟨(R u53 Z2726 53),Z6370,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4170,(R (R Z7192 u30 30) u75 75),(R u68 Z377 68)⟩,⟨(R u96 Z1222 96),Z4916,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2138,Z5679,Z2138,Z2138⟩,⟨(R u128 Z2893 128),Z6622,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z645,Z4418,(R Z7356 u30 30),Z645⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5043,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2345,Z5823,Z2345,Z2345⟩,⟨(R (R Z3074 u64 64) u188 188),Z6786,(R (R Z3074 u64 64) u188 188),(R (R Z3074 u64 64) u188 188)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3610,Z6944,(R u65 Z32 65)⟩,⟨(R Z938 u27 27),Z4706,(R (R Z7561 u46 46) u47 47),(R Z938 u27 27)⟩,⟨(R u4 Z1831 4),(R Z5269 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2610,(R Z6186 u75 75),Z2610,Z2610⟩⟩,⟨⟨Z238,(R Z4048 u78 78),Z7080,Z238⟩,⟨Z1117,(R Z4825 u78 78),Z7835,Z1117⟩,⟨(R u103 Z2013 103),Z5523,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2747 117),Z6450,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z447,Z4221,(R (R Z7244 u46 46) u75 75),Z447⟩,⟨(R u121 (R u91 Z1274 91) 121),Z4944,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2220,(R Z5755 u106 106),Z2220,Z2220⟩,⟨(R u57 Z2922 57),Z6682,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z706,(R Z4561 u106 106),(R Z7401 u30 30),Z706⟩,⟨(R u96 Z1527 96),Z5079,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u103 Z2435 103),Z5849,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨(R Z3263 u95 95),Z6824,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3692,(R Z6989 u47 47),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z980 4),(R Z4737 u78 78),(R Z7647 u30 30),(R u4 Z980 4)⟩,⟨Z1865,Z5293,Z1865,Z1865⟩,⟨Z2665,Z6262,Z2665,Z2665⟩⟩,⟨⟨Z281,Z4092,Z7123,Z281⟩,⟨Z1146,(R Z4868 u78 78),Z1146,Z1146⟩,⟨Z2046,Z5554,Z2046,Z2046⟩,⟨(R u53 Z2763 53),Z6502,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4274 u106 106),(R (R Z7284 u47 47) u75 75),(R Z517 u27 27)⟩,⟨Z1322,(R Z4992 u106 106),Z1322,Z1322⟩,⟨Z2252,(R Z5775 u106 106),Z2252,Z2252⟩,⟨(R u121 Z2943 121),Z6734,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z753 u75 75),Z4600,Z7438,(R Z753 u75 75)⟩,⟨(R u128 (R u96 Z1648 96) 128),(R (R Z5154 u106 106) u124 124),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R (R (R (R Z2475 u46 46) u47 47) u64 64) u176 176),Z5982,(R (R (R (R Z2475 u46 46) u47 47) u64 64) u176 176),(R (R (R (R Z2475 u46 46) u47 47) u64 64) u176 176)⟩,⟨Z3373,(R (R Z6852 u46 46) u95 95),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3907,(R Z7028 u47 47),(R u68 Z160 68)⟩,⟨(R u68 Z1016 68),(R Z4764 u78 78),(R Z7720 u47 47),(R u68 Z1016 68)⟩,⟨Z1924,Z5356,Z1924,Z1924⟩,⟨Z2690,Z6318,Z2690,Z2690⟩⟩,⟨⟨(R u4 Z339 4),Z4117,(R Z7159 u46 46),(R u4 Z339 4)⟩,⟨Z1186,(R Z4890 u78 78),Z1186,Z1186⟩,⟨Z2070,Z5580,Z2070,Z2070⟩,⟨(R u117 (R u103 Z2835 103) 117),(R (R Z6556 u30 30) u46 46),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u68 Z587 68),Z4310,(R Z7310 u30 30),(R u68 Z587 68)⟩,⟨(R (R u91 (R Z1388 u75 75) 91) u95 95),Z5024,(R (R u91 (R Z1388 u75 75) 91) u95 95),(R (R u91 (R Z1388 u75 75) 91) u95 95)⟩,⟨(R (R Z2294 u106 106) u124 124),Z5798,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z2999,Z6766,Z2999,Z2999⟩⟩,⟨⟨(R u96 Z790 96),Z4626,Z7462,(R u96 Z790 96)⟩,⟨Z1723,Z5178,Z1723,Z1723⟩,⟨(R u128 Z2494 128),Z6050,(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3425,(R Z6892 u95 95),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3545,Z6924,(R u1 Z18 1)⟩,⟨Z895,Z4678,(R Z7508 u46 46),Z895⟩,⟨(R u103 Z1796 103),Z5227,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2582 u178 178),(R Z6130 u30 30),(R Z2582 u178 178),(R Z2582 u178 178)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4018 u78 78),(R Z7065 u47 47),(R u65 Z206 65)⟩,⟨(R (R Z1098 u30 30) u150 150),(R Z4795 u78 78),(R (R Z7783 u46 46) u95 95),(R (R Z1098 u30 30) u150 150)⟩,⟨Z1971,Z5402,Z1971,Z1971⟩,⟨(R u53 Z2732 53),(R Z6386 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z387,(R Z4178 u124 124),(R Z7197 u75 75),Z387⟩,⟨(R u96 Z1228 96),Z4921,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R (R Z2159 u46 46) u170 170),Z5692,(R (R Z2159 u46 46) u170 170),(R (R Z2159 u46 46) u170 170)⟩,⟨Z2897,(R Z6642 u47 47),Z2897,Z2897⟩⟩,⟨⟨(R Z649 u78 78),Z4480,(R Z7360 u30 30),(R Z649 u78 78)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5048 u124 124),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2396 u78 78) u106 106),Z5831,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R (R Z3078 u64 64) u188 188),(R Z6790 u47 47),(R (R Z3078 u64 64) u188 188),(R (R Z3078 u64 64) u188 188)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3633,(R Z6961 u30 30),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u91 Z945 91),(R Z4712 u124 124),Z7576,(R u91 Z945 91)⟩,⟨(R u4 Z1837 4),(R Z5276 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2634 u179 179),(R Z6210 u75 75),(R Z2634 u179 179),(R Z2634 u179 179)⟩⟩,⟨⟨Z248,Z4056,Z7087,Z248⟩,⟨Z1121,(R Z4844 u78 78),(R Z7844 u46 46),Z1121⟩,⟨(R u103 Z2021 103),(R Z5529 u124 124),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2751 117),(R Z6458 u95 95),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z459,Z4230,(R (R (R Z7254 u30 30) u47 47) u75 75),Z459⟩,⟨(R u121 Z1280 121),(R Z4949 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2232,(R Z5760 u106 106),Z2232,Z2232⟩,⟨(R u121 Z2930 121),(R Z6696 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z711,(R Z4566 u106 106),(R Z7419 u46 46),Z711⟩,⟨Z1567,Z5087,Z1567,Z1567⟩,⟨Z2439,(R Z5861 u124 124),Z2439,Z2439⟩,⟨(R u128 (R (R Z3311 u124 124) u126 126) 128),(R Z6829 u30 30),(R u128 (R (R Z3311 u124 124) u126 126) 128),(R u128 (R (R Z3311 u124 124) u126 126) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3727,(R (R Z6998 u30 30) u47 47),(R u4 Z144 4)⟩,⟨(R u4 Z987 4),(R Z4744 u78 78),(R (R Z7656 u46 46) u95 95),(R u4 Z987 4)⟩,⟨(R u53 Z1881 53),Z5303,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2670,(R Z6278 u46 46),Z2670,Z2670⟩⟩,⟨⟨(R Z304 u39 39),Z4097,(R Z7129 u30 30),(R Z304 u39 39)⟩,⟨Z1158,(R Z4872 u78 78),Z1158,Z1158⟩,⟨(R Z2055 u39 39),Z5559,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u117 Z2785 117),(R Z6520 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z548 4),Z4283,Z7294,(R u4 Z548 4)⟩,⟨Z1329,(R Z4999 u124 124),Z1329,Z1329⟩,⟨Z2258,(R (R Z5780 u106 106) u124 124),Z2258,Z2258⟩,⟨(R u62 (R u57 Z2947 57) 62),(R Z6738 u30 30),(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨(R (R Z757 u75 75) u95 95),Z4606,Z7442,(R (R Z757 u75 75) u95 95)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5159,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2481,Z5998,Z2481,Z2481⟩,⟨Z3384,Z6861,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3971,(R Z7038 u75 75),(R u68 Z164 68)⟩,⟨(R u53 Z1032 53),(R Z4770 u78 78),(R (R Z7727 u46 46) u47 47),(R u53 Z1032 53)⟩,⟨(R (R Z1945 u46 46) u166 166),(R Z5374 u106 106),(R (R Z1945 u46 46) u166 166),(R (R Z1945 u46 46) u166 166)⟩,⟨Z2698,Z6330,Z2698,Z2698⟩⟩,⟨⟨(R u4 Z346 4),Z4122,(R (R Z7167 u46 46) u47 47),(R u4 Z346 4)⟩,⟨Z1198,(R (R Z4895 u78 78) u124 124),Z1198,Z1198⟩,⟨Z2083,(R Z5663 u106 106),Z2083,Z2083⟩,⟨(R u117 Z2845 117),(R Z6562 u30 30),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z599,Z4386,Z7332,Z599⟩,⟨(R (R u91 (R Z1392 u75 75) 91) u95 95),Z5029,(R (R u91 (R Z1392 u75 75) 91) u95 95),(R (R u91 (R Z1392 u75 75) 91) u95 95)⟩,⟨(R (R (R (R Z2319 u46 46) u47 47) u61 61) u173 173),Z5803,(R (R (R (R Z2319 u46 46) u47 47) u61 61) u173 173),(R (R (R (R Z2319 u46 46) u47 47) u61 61) u173 173)⟩,⟨(R u57 Z3010 57),(R Z6770 u95 95),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z806 u78 78),(R Z4638 u124 124),Z7466,(R Z806 u78 78)⟩,⟨Z1735,Z5183,Z1735,Z1735⟩,⟨Z2498,Z6070,Z2498,Z2498⟩,⟨Z3469,(R Z6901 u75 75),Z3469,Z3469⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3488,(R (R Z6908 u75 75) u95 95),(R u1 Z7 1)⟩,⟨(R u65 Z849 65),Z4653,(R Z7475 u46 46),(R u65 Z849 65)⟩,⟨(R Z1760 u106 106),(R Z5191 u124 124),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6088 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u68 Z169 68),(R Z3985 u78 78),(R (R Z7050 u47 47) u75 75),(R u68 Z169 68)⟩,⟨(R u117 Z1058 117),(R Z4779 u78 78),(R Z7743 u30 30),(R u117 Z1058 117)⟩,⟨Z1954,(R Z5381 u106 106),Z1954,Z1954⟩,⟨(R Z2714 u124 124),Z6342,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4150 u106 106),(R (R Z7178 u30 30) u75 75),(R u68 Z361 68)⟩,⟨(R Z1208 u32 32),Z4904,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u57 Z2095 57),(R (R Z5669 u106 106) u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2869,(R (R Z6588 u46 46) u95 95),Z2869,Z2869⟩⟩,⟨⟨Z619,Z4402,(R Z7343 u30 30),Z619⟩,⟨(R (R Z1415 u27 27) u32 32),Z5035,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2325,(R Z5811 u124 124),Z2325,Z2325⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6776 u47 47),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3581,Z6935,(R u65 Z25 65)⟩,⟨Z911,Z4692,(R (R Z7522 u30 30) u95 95),Z911⟩,⟨(R u103 Z1808 103),Z5234,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2601,Z6150,Z2601,Z2601⟩⟩,⟨⟨(R u65 Z214 65),(R Z4033 u78 78),(R Z7072 u30 30),(R u65 Z214 65)⟩,⟨Z1105,(R Z4817 u78 78),Z7798,Z1105⟩,⟨Z1976,Z5408,Z1976,Z1976⟩,⟨(R u117 Z2739 117),(R Z6414 u95 95),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4198,(R (R Z7224 u47 47) u75 75),(R u65 Z418 65)⟩,⟨(R u57 Z1245 57),Z4930,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2193,(R Z5699 u124 124),Z2193,Z2193⟩,⟨(R u128 Z2902 128),(R Z6660 u46 46),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨Z657,Z4498,Z7383,Z657⟩,⟨Z1479,Z5064,Z1479,Z1479⟩,⟨Z2428,Z5839,Z2428,Z2428⟩,⟨(R (R (R (R Z3232 u47 47) u61 61) u64 64) u191 191),(R Z6809 u95 95),(R (R (R (R Z3232 u47 47) u61 61) u64 64) u191 191),(R (R (R (R Z3232 u47 47) u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3642,(R Z6978 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u91 Z958 91),(R Z4725 u124 124),(R Z7633 u30 30),(R u91 Z958 91)⟩,⟨(R u68 Z1854 68),Z5281,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2647,(R (R Z6224 u47 47) u75 75),Z2647,Z2647⟩⟩,⟨⟨Z264,Z4076,(R Z7109 u95 95),Z264⟩,⟨Z1126,(R (R Z4860 u78 78) u106 106),Z1126,Z1126⟩,⟨(R u103 Z2026 103),(R Z5546 u106 106),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u53 Z2756 53),Z6474,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z487 u78 78),Z4240,(R (R Z7268 u46 46) u75 75),(R Z487 u78 78)⟩,⟨(R (R Z1310 u30 30) u154 154),Z4971,(R (R Z1310 u30 30) u154 154),(R (R Z1310 u30 30) u154 154)⟩,⟨(R Z2240 u75 75),(R Z5767 u106 106),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R u121 Z2936 121),Z6719,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z722,(R (R Z4578 u106 106) u124 124),Z7426,Z722⟩,⟨(R (R Z1575 u27 27) u32 32),Z5114,(R (R Z1575 u27 27) u32 32),(R (R Z1575 u27 27) u32 32)⟩,⟨(R u103 Z2444 103),(R Z5914 u30 30),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3327,(R (R Z6839 u30 30) u95 95),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3795,(R Z7012 u46 46),(R u4 Z150 4)⟩,⟨(R u68 Z1004 68),(R Z4750 u78 78),(R (R Z7682 u46 46) u47 47),(R u68 Z1004 68)⟩,⟨(R u117 Z1905 117),(R Z5311 u124 124),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2677,Z6298,Z2677,Z2677⟩⟩,⟨⟨Z321,Z4105,(R Z7135 u30 30),Z321⟩,⟨(R Z1176 u95 95),(R Z4879 u78 78),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u103 Z2061 103),Z5567,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u53 Z2808 53),(R Z6541 u30 30),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z560 4),Z4294,Z7299,(R u4 Z560 4)⟩,⟨Z1336,(R Z5016 u106 106),Z1336,Z1336⟩,⟨Z2273,Z5789,Z2273,Z2273⟩,⟨(R u62 (R u57 Z2952 57) 62),(R Z6744 u46 46),(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩⟩,⟨⟨Z767,Z4617,(R (R Z7450 u30 30) u47 47),Z767⟩,⟨(R u65 Z1689 65),Z5165,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2487,(R Z6016 u46 46),Z2487,Z2487⟩,⟨Z3412,(R Z6875 u47 47),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3495,(R (R Z6914 u47 47) u75 75),(R u1 Z11 1)⟩,⟨Z875,(R Z4664 u124 124),(R Z7480 u47 47),Z875⟩,⟨(R Z1764 u106 106),Z5200,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6106,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u68 Z173 68),(R Z3993 u78 78),Z7057,(R u68 Z173 68)⟩,⟨(R u117 Z1065 117),(R Z4787 u78 78),(R (R Z7755 u30 30) u46 46),(R u117 Z1065 117)⟩,⟨Z1963,(R Z5387 u124 124),Z1963,Z1963⟩,⟨(R Z2718 u124 124),(R Z6361 u30 30),(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u68 Z371 68),Z4167,(R (R Z7185 u47 47) u75 75),(R u68 Z371 68)⟩,⟨(R u96 Z1216 96),Z4913,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u121 Z2126 121),Z5675,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z2883 u64 64) u184 184),Z6610,(R (R Z2883 u64 64) u184 184),(R (R Z2883 u64 64) u184 184)⟩⟩,⟨⟨Z640,Z4408,(R (R Z7353 u30 30) u95 95),Z640⟩,⟨(R Z1420 u32 32),(R Z5039 u124 124),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2336,Z5819,Z2336,Z2336⟩,⟨Z3062,Z6782,Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3586,Z6940,(R u65 Z29 65)⟩,⟨Z916,Z4696,(R Z7529 u30 30),Z916⟩,⟨(R u4 Z1825 4),Z5251,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2607,(R Z6174 u75 75),Z2607,Z2607⟩⟩,⟨⟨Z230,(R Z4045 u78 78),Z7077,Z230⟩,⟨Z1113,(R Z4821 u78 78),(R Z7819 u46 46),Z1113⟩,⟨(R u103 Z2009 103),Z5414,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 Z2743 117),(R Z6434 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4217,(R (R Z7235 u47 47) u75 75),(R u65 Z431 65)⟩,⟨(R u121 Z1268 121),Z4936,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2213 u171 171),(R Z5706 u124 124),(R Z2213 u171 171),(R Z2213 u171 171)⟩,⟨Z2908,(R Z6674 u46 46),Z2908,Z2908⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z4512,(R Z7393 u46 46),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R Z1497 u95 95),(R Z5070 u124 124),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u103 Z2432 103),(R Z5844 u124 124),(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨(R (R (R Z3237 u47 47) u61 61) u191 191),(R Z6820 u95 95),(R (R (R Z3237 u47 47) u61 61) u191 191),(R (R (R Z3237 u47 47) u61 61) u191 191)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3649,Z6986,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z973 4),(R Z4733 u78 78),(R Z7644 u30 30),(R u4 Z973 4)⟩,⟨(R u68 Z1862 68),Z5288,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2660,(R Z6253 u30 30),Z2660,Z2660⟩⟩,⟨⟨Z277,Z4086,(R Z7115 u47 47),Z277⟩,⟨Z1134,(R (R Z4864 u78 78) u106 106),Z1134,Z1134⟩,⟨Z2030,Z5551,Z2030,Z2030⟩,⟨(R u53 Z2760 53),Z6486,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4251,(R (R Z7279 u46 46) u75 75),(R (R Z492 u78 78) u106 106)⟩,⟨Z1316,Z4975,Z1316,Z1316⟩,⟨Z2245,(R (R Z5771 u106 106) u124 124),Z2245,Z2245⟩,⟨(R u121 Z2940 121),(R Z6727 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z740,(R Z4586 u106 106),(R Z7431 u47 47),Z740⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z5149 u106 106),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2450,Z5970,Z2450,Z2450⟩,⟨Z3355,(R (R Z6845 u30 30) u47 47),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3854,(R Z7023 u46 46),(R u4 Z155 4)⟩,⟨(R u68 Z1012 68),(R Z4760 u78 78),(R Z7695 u30 30),(R u68 Z1012 68)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5335,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2681,(R Z6309 u30 30),Z2681,Z2681⟩⟩,⟨⟨Z328,(R Z4110 u124 124),(R Z7143 u95 95),Z328⟩,⟨(R Z1180 u95 95),(R (R Z4886 u78 78) u124 124),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u103 Z2066 103),Z5576,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u53 Z2821 53),(R Z6550 u30 30),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4303 u124 124),(R Z7303 u46 46),(R u4 Z566 4)⟩,⟨Z1340,Z5021,Z1340,Z1340⟩,⟨(R (R Z2291 u106 106) u124 124),Z5795,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u57 Z2956 57),(R (R Z6760 u46 46) u75 75),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z780,Z4621,(R (R Z7458 u47 47) u95 95),Z780⟩,⟨Z1706,Z5172,Z1706,Z1706⟩,⟨Z2491,(R Z6034 u75 75),Z2491,Z2491⟩,⟨Z3420,Z6887,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3503,Z6920,(R u1 Z15 1)⟩,⟨Z887,Z4672,(R Z7491 u30 30),Z887⟩,⟨Z1789,Z5207,Z1789,Z1789⟩,⟨Z2560,Z6121,Z2560,Z2560⟩⟩,⟨⟨(R u1 Z180 1),(R Z4004 u78 78),Z7062,(R u1 Z180 1)⟩,⟨Z1076,(R Z4792 u78 78),(R (R (R Z7763 u30 30) u46 46) u47 47),Z1076⟩,⟨Z1968,Z5396,Z1968,Z1968⟩,⟨(R u53 Z2728 53),Z6374,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z378 68),Z4171,(R (R Z7193 u75 75) u95 95),(R u68 Z378 68)⟩,⟨(R u96 Z1223 96),Z4917,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2140,(R Z5684 u124 124),Z2140,Z2140⟩,⟨(R u128 Z2894 128),Z6630,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R Z646 u78 78),Z4419,(R Z7357 u30 30),(R Z646 u78 78)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z5044 u124 124),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2346,Z5827,Z2346,Z2346⟩,⟨(R (R Z3075 u64 64) u188 188),Z6787,(R (R Z3075 u64 64) u188 188),(R (R Z3075 u64 64) u188 188)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3611,(R Z6949 u30 30),(R u65 Z33 65)⟩,⟨Z940,Z4707,Z7567,Z940⟩,⟨(R u4 Z1833 4),(R Z5270 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2611,(R (R Z6193 u30 30) u75 75),Z2611,Z2611⟩⟩,⟨⟨Z242,Z4050,Z7083,Z242⟩,⟨Z1118,(R (R Z4839 u78 78) u106 106),(R (R Z7837 u46 46) u47 47),Z1118⟩,⟨(R u103 Z2014 103),Z5524,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 Z2748 117),(R Z6453 u30 30),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z452,Z4222,(R (R Z7245 u47 47) u75 75),Z452⟩,⟨(R u121 (R u91 Z1276 91) 121),Z4945,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2221,(R Z5756 u106 106),Z2221,Z2221⟩,⟨(R u57 Z2926 57),(R (R Z6690 u46 46) u47 47),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z707,(R Z4562 u106 106),(R Z7407 u46 46),Z707⟩,⟨(R u96 Z1528 96),Z5080,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u103 Z2436 103),(R Z5851 u124 124),(R u103 Z2436 103),(R u103 Z2436 103)⟩,⟨(R u128 (R u96 Z3299 96) 128),(R Z6825 u46 46),(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3696,(R (R Z6992 u30 30) u95 95),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z982 4),(R (R Z4741 u78 78) u106 106),(R (R Z7648 u30 30) u46 46),(R u4 Z982 4)⟩,⟨Z1871,Z5294,Z1871,Z1871⟩,⟨Z2666,Z6270,Z2666,Z2666⟩⟩,⟨⟨Z289,Z4093,(R Z7124 u46 46),Z289⟩,⟨(R Z1151 u151 151),(R Z4869 u78 78),(R Z1151 u151 151),(R Z1151 u151 151)⟩,⟨Z2047,Z5555,Z2047,Z2047⟩,⟨(R u117 Z2780 117),Z6510,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z518 u27 27),Z4278,(R Z7285 u75 75),(R Z518 u27 27)⟩,⟨Z1325,Z4993,Z1325,Z1325⟩,⟨Z2254,(R (R Z5776 u106 106) u124 124),Z2254,Z2254⟩,⟨(R u121 Z2944 121),Z6735,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z754 u75 75) u95 95),Z4601,Z7439,(R (R Z754 u75 75) u95 95)⟩,⟨(R u96 Z1649 96),(R Z5156 u106 106),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R (R (R Z2477 u46 46) u47 47) u64 64) u176 176),Z5986,(R (R (R (R Z2477 u46 46) u47 47) u64 64) u176 176),(R (R (R (R Z2477 u46 46) u47 47) u64 64) u176 176)⟩,⟨Z3375,(R (R Z6853 u47 47) u95 95),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3919,Z7029,(R u68 Z161 68)⟩,⟨Z1018,(R (R Z4765 u78 78) u124 124),(R Z7723 u46 46),Z1018⟩,⟨Z1928,(R Z5360 u124 124),Z1928,Z1928⟩,⟨Z2691,Z6322,Z2691,Z2691⟩⟩,⟨⟨(R u4 Z340 4),Z4118,(R Z7160 u47 47),(R u4 Z340 4)⟩,⟨Z1189,(R (R Z4891 u78 78) u124 124),Z1189,Z1189⟩,⟨Z2071,(R Z5581 u124 124),Z2071,Z2071⟩,⟨(R u117 Z2836 117),(R (R Z6557 u30 30) u47 47),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z589 68),Z4311,(R Z7316 u46 46),(R u68 Z589 68)⟩,⟨(R (R u91 Z1389 91) u95 95),Z5025,(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨Z2295,(R Z5799 u124 124),Z2295,Z2295⟩,⟨(R u57 Z3000 57),Z6767,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u96 Z792 96),Z4629,Z7463,(R u96 Z792 96)⟩,⟨Z1726,Z5179,Z1726,Z1726⟩,⟨Z2495,Z6054,Z2495,Z2495⟩,⟨Z3427,Z6894,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3546,(R Z6928 u46 46),(R u65 Z20 65)⟩,⟨Z899,Z4679,Z7510,Z899⟩,⟨(R u103 Z1797 103),Z5228,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R Z2585 u178 178),(R Z6132 u30 30),(R Z2585 u178 178),(R Z2585 u178 178)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4028 u78 78),Z7066,(R u65 Z207 65)⟩,⟨(R Z1099 u150 150),(R (R Z4796 u78 78) u124 124),(R (R Z7784 u47 47) u95 95),(R Z1099 u150 150)⟩,⟨Z1972,Z5403,Z1972,Z1972⟩,⟨(R u53 Z2735 53),(R Z6390 u47 47),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z389 1),Z4186,(R (R Z7198 u46 46) u75 75),(R u1 Z389 1)⟩,⟨Z1231,Z4923,Z1231,Z1231⟩,⟨(R (R Z2161 u46 46) u170 170),Z5693,(R (R Z2161 u46 46) u170 170),(R (R Z2161 u46 46) u170 170)⟩,⟨Z2898,Z6646,Z2898,Z2898⟩⟩,⟨⟨(R Z650 u78 78),Z4488,(R (R Z7366 u46 46) u95 95),(R Z650 u78 78)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5050,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u126 126),(R Z5832 u124 124),(R (R (R Z2397 u78 78) u106 106) u126 126),(R (R (R Z2397 u78 78) u106 106) u126 126)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6791,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3635,(R Z6967 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u91 Z948 91),Z4717,Z7586,(R u91 Z948 91)⟩,⟨(R u4 Z1838 4),Z5277,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2635 u179 179),(R Z6214 u75 75),(R Z2635 u179 179),(R Z2635 u179 179)⟩⟩,⟨⟨Z249,Z4058,(R Z7098 u95 95),Z249⟩,⟨Z1122,(R Z4845 u78 78),Z1122,Z1122⟩,⟨(R u103 Z2022 103),Z5531,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 Z2752 117),Z6461,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z461,Z4233,(R (R Z7255 u30 30) u75 75),Z461⟩,⟨Z1288,Z4951,Z1288,Z1288⟩,⟨Z2236,(R Z5761 u106 106),Z2236,Z2236⟩,⟨(R u121 Z2932 121),(R Z6702 u47 47),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z713,(R Z4569 u106 106),(R Z7420 u47 47),Z713⟩,⟨Z1568,Z5106,Z1568,Z1568⟩,⟨Z2440,(R Z5863 u124 124),Z2440,Z2440⟩,⟨Z3317,(R Z6830 u95 95),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3729,(R (R Z7005 u46 46) u95 95),(R u4 Z145 4)⟩,⟨(R u4 Z989 4),(R Z4745 u78 78),(R Z7674 u46 46),(R u4 Z989 4)⟩,⟨(R u53 Z1888 53),(R Z5304 u124 124),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2671,(R Z6280 u46 46),Z2671,Z2671⟩⟩,⟨⟨(R Z306 u39 39),Z4098,(R Z7131 u30 30),(R Z306 u39 39)⟩,⟨Z1161,(R (R Z4873 u78 78) u124 124),Z1161,Z1161⟩,⟨Z2056,Z5561,Z2056,Z2056⟩,⟨(R u117 Z2786 117),(R Z6522 u47 47),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z551 4),Z4286,Z7295,(R u4 Z551 4)⟩,⟨Z1330,Z5001,Z1330,Z1330⟩,⟨Z2259,(R Z5782 u106 106),Z2259,Z2259⟩,⟨(R u57 Z2948 57),(R Z6739 u95 95),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z758,(R Z4609 u124 124),(R (R Z7444 u30 30) u95 95),Z758⟩,⟨(R u96 (R Z1653 u95 95) 96),Z5160,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R u128 Z2483 128),Z6006,(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3385,(R Z6865 u46 46),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z3974 u78 78),(R Z7042 u75 75),(R u68 Z165 68)⟩,⟨(R u53 Z1038 53),(R (R Z4774 u78 78) u106 106),(R Z7730 u47 47),(R u53 Z1038 53)⟩,⟨(R (R Z1946 u46 46) u166 166),(R Z5375 u106 106),(R (R Z1946 u46 46) u166 166),(R (R Z1946 u46 46) u166 166)⟩,⟨Z2699,(R Z6334 u46 46),Z2699,Z2699⟩⟩,⟨⟨(R u4 Z347 4),Z4126,(R Z7168 u46 46),(R u4 Z347 4)⟩,⟨(R Z1203 u32 32),(R Z4897 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 Z2086 57),(R Z5665 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z6570 u95 95),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨Z602,Z4387,(R Z7333 u30 30),Z602⟩,⟨(R (R u91 (R Z1393 u75 75) 91) u95 95),Z5030,(R (R u91 (R Z1393 u75 75) 91) u95 95),(R (R u91 (R Z1393 u75 75) 91) u95 95)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z5804 u124 124),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨(R u57 Z3011 57),Z6772,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4645,(R Z7470 u46 46),(R u1 Z814 1)⟩,⟨Z1736,(R Z5184 u124 124),Z1736,Z1736⟩,⟨(R u128 Z2499 128),Z6074,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3470,(R Z6902 u75 75),Z3470,Z3470⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3489,(R Z6909 u75 75),(R u1 Z8 1)⟩,⟨Z859,Z4654,(R Z7476 u47 47),Z859⟩,⟨Z1761,Z5194,Z1761,Z1761⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6090 u47 47),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z170 68),(R Z3986 u78 78),(R Z7051 u75 75),(R u68 Z170 68)⟩,⟨(R u117 Z1059 117),(R Z4780 u78 78),(R (R Z7744 u30 30) u46 46),(R u117 Z1059 117)⟩,⟨Z1959,Z5382,Z1959,Z1959⟩,⟨Z2715,Z6350,Z2715,Z2715⟩⟩,⟨⟨(R u68 Z365 68),Z4154,(R (R Z7179 u75 75) u95 95),(R u68 Z365 68)⟩,⟨(R u96 Z1210 96),Z4907,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u121 Z2121 121),(R Z5671 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2878,(R Z6594 u95 95),Z2878,Z2878⟩⟩,⟨⟨Z637,Z4404,(R Z7344 u95 95),Z637⟩,⟨(R (R Z1417 u27 27) u32 32),Z5036,(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨Z2328,Z5813,Z2328,Z2328⟩,⟨(R u121 Z3039 121),Z6777,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3582,(R Z6936 u30 30),(R u65 Z26 65)⟩,⟨Z913,Z4693,(R Z7526 u30 30),Z913⟩,⟨Z1815,(R Z5248 u106 106),Z1815,Z1815⟩,⟨Z2602,(R Z6154 u46 46),Z2602,Z2602⟩⟩,⟨⟨(R u65 Z218 65),(R Z4035 u78 78),(R Z7073 u95 95),(R u65 Z218 65)⟩,⟨Z1107,(R Z4818 u78 78),Z7803,Z1107⟩,⟨(R u103 Z2005 103),(R Z5409 u124 124),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 Z2740 117),Z6418,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4199,(R (R Z7228 u30 30) u75 75),(R u65 Z421 65)⟩,⟨(R u57 Z1253 57),Z4932,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2198,Z5701,Z2198,Z2198⟩,⟨(R u128 Z2903 128),(R Z6662 u47 47),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨Z663,Z4499,(R Z7384 u46 46),Z663⟩,⟨Z1481,Z5065,Z1481,Z1481⟩,⟨(R u103 Z2429 103),(R Z5840 u124 124),(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z6814 u46 46),(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3644,(R Z6979 u47 47),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u91 Z961 91),(R Z4726 u124 124),(R Z7639 u46 46),(R u91 Z961 91)⟩,⟨(R u68 Z1857 68),(R Z5282 u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2648,(R Z6226 u75 75),Z2648,Z2648⟩⟩,⟨⟨Z270,(R Z4082 u106 106),Z7110,Z270⟩,⟨Z1127,(R (R Z4861 u78 78) u106 106),Z1127,Z1127⟩,⟨(R u103 Z2027 103),(R Z5547 u106 106),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u53 Z2757 53),(R Z6478 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4242 u124 124),(R (R Z7269 u47 47) u75 75),(R (R Z488 u78 78) u106 106)⟩,⟨(R (R Z1311 u30 30) u154 154),Z4972,(R (R Z1311 u30 30) u154 154),(R (R Z1311 u30 30) u154 154)⟩,⟨(R Z2241 u75 75),(R Z5768 u106 106),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R u121 Z2937 121),(R Z6721 u30 30),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z727 u47 47) u143 143),(R (R Z4579 u106 106) u124 124),Z7428,(R (R Z727 u47 47) u143 143)⟩,⟨(R (R Z1576 u27 27) u32 32),Z5131,(R (R Z1576 u27 27) u32 32),(R (R Z1576 u27 27) u32 32)⟩,⟨(R u103 Z2445 103),Z5954,(R u103 Z2445 103),(R u103 Z2445 103)⟩,⟨Z3351,(R Z6842 u30 30),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3797,Z7014,(R u4 Z152 4)⟩,⟨(R u68 Z1006 68),(R Z4754 u78 78),(R Z7692 u30 30),(R u68 Z1006 68)⟩,⟨(R u117 Z1907 117),Z5331,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2678,Z6302,Z2678,Z2678⟩⟩,⟨⟨(R u103 Z322 103),Z4107,(R Z7139 u95 95),(R u103 Z322 103)⟩,⟨(R Z1177 u95 95),(R (R Z4880 u78 78) u124 124),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u103 Z2062 103),(R Z5569 u124 124),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u53 Z2810 53),(R Z6545 u30 30),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z561 4),Z4298,Z7300,(R u4 Z561 4)⟩,⟨Z1337,(R Z5017 u106 106),Z1337,Z1337⟩,⟨Z2275,Z5791,Z2275,Z2275⟩,⟨(R u62 (R u57 Z2953 57) 62),(R Z6745 u47 47),(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨Z771,Z4618,(R Z7451 u30 30),Z771⟩,⟨(R u65 Z1692 65),Z5166,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u128 Z2488 128),(R Z6018 u47 47),(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3413,(R (R Z6878 u46 46) u47 47),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3498,(R Z6915 u75 75),(R u1 Z12 1)⟩,⟨Z879,Z4669,(R (R Z7483 u46 46) u47 47),Z879⟩,⟨Z1765,Z5201,Z1765,Z1765⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6110,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u68 Z174 68),(R Z3994 u78 78),(R Z7058 u30 30),(R u68 Z174 68)⟩,⟨(R u117 Z1067 117),(R (R Z4789 u78 78) u106 106),(R (R Z7756 u30 30) u47 47),(R u117 Z1067 117)⟩,⟨Z1965,Z5389,Z1965,Z1965⟩,⟨(R u53 Z2724 53),(R Z6362 u30 30),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4168,(R Z7190 u75 75),(R u68 Z372 68)⟩,⟨(R u96 Z1217 96),Z4914,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u121 Z2128 121),Z5676,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u128 Z2890 128),(R Z6614 u46 46),(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨Z641,(R Z4410 u124 124),(R Z7354 u30 30),Z641⟩,⟨(R u96 (R u91 Z1421 91) 96),Z5041,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2342,(R Z5820 u124 124),Z2342,Z2342⟩,⟨Z3072,(R Z6783 u30 30),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3606,(R Z6942 u46 46),(R u65 Z30 65)⟩,⟨Z917,(R Z4698 u124 124),(R Z7557 u46 46),Z917⟩,⟨(R u4 Z1827 4),Z5257,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2608,(R Z6178 u75 75),Z2608,Z2608⟩⟩,⟨⟨Z236,(R Z4046 u78 78),(R Z7078 u46 46),Z236⟩,⟨Z1114,(R Z4822 u78 78),(R Z7823 u46 46),Z1114⟩,⟨(R u103 Z2010 103),(R Z5416 u124 124),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2744 117),(R Z6438 u47 47),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z436 u75 75),Z4218,(R (R Z7239 u75 75) u95 95),(R Z436 u75 75)⟩,⟨(R u121 Z1270 121),Z4938,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2216,(R Z5753 u106 106),Z2216,Z2216⟩,⟨(R u57 Z2914 57),(R Z6676 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z4554 u106 106),Z7398,(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1498,Z5072,Z1498,Z1498⟩,⟨Z2433,Z5846,Z2433,Z2433⟩,⟨(R u128 Z3243 128),Z6821,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3651,Z6987,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z976 4),(R Z4734 u78 78),(R Z7645 u30 30),(R u4 Z976 4)⟩,⟨(R u68 Z1863 68),(R Z5289 u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2661,(R Z6254 u30 30),Z2661,Z2661⟩⟩,⟨⟨(R Z279 u78 78),Z4087,Z7116,(R Z279 u78 78)⟩,⟨Z1135,(R (R (R Z4865 u78 78) u106 106) u124 124),Z1135,Z1135⟩,⟨Z2042,Z5552,Z2042,Z2042⟩,⟨(R u62 (R u53 Z2761 53) 62),(R Z6493 u30 30),(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R Z514 u27 27),Z4258,(R (R Z7280 u47 47) u75 75),(R Z514 u27 27)⟩,⟨Z1319,(R Z4976 u124 124),Z1319,Z1319⟩,⟨Z2248,(R Z5773 u106 106),Z2248,Z2248⟩,⟨(R u121 Z2941 121),(R Z6728 u47 47),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z746,(R Z4587 u106 106),Z7432,Z746⟩,⟨(R u96 Z1646 96),(R Z5150 u106 106),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2454,Z5974,Z2454,Z2454⟩,⟨Z3357,(R Z6846 u30 30),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3866,(R Z7024 u47 47),(R u4 Z157 4)⟩,⟨(R u68 Z1013 68),(R Z4762 u78 78),(R (R Z7701 u46 46) u95 95),(R u68 Z1013 68)⟩,⟨(R u117 Z1914 117),(R Z5337 u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2683,(R Z6310 u30 30),Z2683,Z2683⟩⟩,⟨⟨Z334,(R Z4111 u124 124),(R Z7154 u46 46),Z334⟩,⟨(R Z1181 u95 95),(R Z4888 u78 78),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2067,Z5577,Z2067,Z2067⟩,⟨(R u117 Z2833 117),(R (R Z6553 u30 30) u46 46),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4304 u124 124),(R Z7304 u47 47),(R u68 Z583 68)⟩,⟨(R u91 Z1369 91),Z5022,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R (R Z2292 u106 106) u124 124),Z5796,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u121 Z2981 121),(R (R Z6761 u47 47) u75 75),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z783 u32 32),Z4623,(R Z7459 u95 95),(R Z783 u32 32)⟩,⟨Z1712,(R Z5175 u124 124),Z1712,Z1712⟩,⟨(R u128 Z2492 128),Z6042,(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3422,Z6888,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3505,(R Z6922 u30 30),(R u1 Z16 1)⟩,⟨Z888,Z4673,Z7501,Z888⟩,⟨(R Z1790 u39 39),(R Z5225 u106 106),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2576,Z6122,Z2576,Z2576⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4010 u78 78) u106 106),Z7063,(R u1 Z186 1)⟩,⟨Z1082,(R Z4793 u78 78),(R (R Z7764 u30 30) u46 46),Z1082⟩,⟨Z1969,Z5398,Z1969,Z1969⟩,⟨(R u53 Z2729 53),Z6378,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z379 68),Z4174,(R Z7194 u75 75),(R u68 Z379 68)⟩,⟨Z1224,(R Z4918 u124 124),Z1224,Z1224⟩,⟨Z2151,Z5686,Z2151,Z2151⟩,⟨Z2895,Z6634,Z2895,Z2895⟩⟩,⟨⟨(R Z647 u78 78),(R Z4474 u106 106),(R (R Z7358 u30 30) u46 46),(R Z647 u78 78)⟩,⟨Z1447,Z5046,Z1447,Z1447⟩,⟨Z2347,Z5828,Z2347,Z2347⟩,⟨(R Z3076 u188 188),Z6788,(R Z3076 u188 188),(R Z3076 u188 188)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,Z6952,(R u65 Z34 65)⟩,⟨(R Z941 u27 27),Z4708,(R Z7568 u30 30),(R Z941 u27 27)⟩,⟨(R u4 Z1834 4),(R Z5273 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2613,(R Z6202 u75 75),Z2613,Z2613⟩⟩,⟨⟨Z243,Z4052,(R Z7085 u30 30),Z243⟩,⟨Z1119,(R Z4840 u78 78),(R Z7838 u46 46),Z1119⟩,⟨(R u103 Z2016 103),Z5525,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u117 Z2749 117),(R Z6454 u30 30),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z453,Z4223,(R (R (R Z7248 u30 30) u75 75) u95 95),Z453⟩,⟨(R u121 (R u91 Z1277 91) 121),Z4947,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2223,(R Z5757 u106 106),Z2223,Z2223⟩,⟨(R u57 Z2928 57),(R (R Z6692 u46 46) u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z708,(R Z4563 u106 106),(R Z7408 u47 47),Z708⟩,⟨(R u96 Z1537 96),Z5082,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2437,Z5856,Z2437,Z2437⟩,⟨(R u128 (R u96 Z3300 96) 128),(R Z6826 u47 47),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3725,(R Z6995 u30 30),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z984 4),(R Z4742 u78 78),(R (R Z7649 u30 30) u47 47),(R u4 Z984 4)⟩,⟨(R u53 Z1877 53),(R Z5295 u124 124),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2667,Z6273,Z2667,Z2667⟩⟩,⟨⟨Z302,Z4094,(R Z7125 u47 47),Z302⟩,⟨(R Z1152 u151 151),(R Z4870 u78 78),(R Z1152 u151 151),(R Z1152 u151 151)⟩,⟨(R Z2052 u39 39),(R Z5556 u124 124),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u117 Z2782 117),Z6514,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z519 u27 27),Z4281,(R (R (R Z7287 u46 46) u47 47) u75 75),(R Z519 u27 27)⟩,⟨Z1326,Z4997,Z1326,Z1326⟩,⟨Z2255,(R Z5778 u106 106),Z2255,Z2255⟩,⟨(R u121 Z2945 121),Z6736,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z755 u95 95),Z4602,(R Z7440 u46 46),(R Z755 u95 95)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5157,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R (R (R (R Z2478 u46 46) u47 47) u64 64) u176 176),(R Z5989 u30 30),(R (R (R (R Z2478 u46 46) u47 47) u64 64) u176 176),(R (R (R (R Z2478 u46 46) u47 47) u64 64) u176 176)⟩,⟨Z3376,(R Z6854 u95 95),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3954,(R (R Z7031 u46 46) u47 47),(R u68 Z162 68)⟩,⟨Z1023,(R Z4767 u78 78),(R Z7724 u47 47),Z1023⟩,⟨Z1931,Z5362,Z1931,Z1931⟩,⟨Z2692,Z6326,Z2692,Z2692⟩⟩,⟨⟨(R u4 Z341 4),Z4119,(R Z7163 u46 46),(R u4 Z341 4)⟩,⟨Z1192,(R Z4893 u78 78),Z1192,Z1192⟩,⟨Z2072,Z5583,Z2072,Z2072⟩,⟨(R u117 Z2843 117),(R (R Z6558 u30 30) u47 47),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z590 68),Z4374,(R Z7323 u95 95),(R u68 Z590 68)⟩,⟨(R (R u91 (R Z1390 u75 75) 91) u95 95),(R Z5026 u124 124),(R (R u91 (R Z1390 u75 75) 91) u95 95),(R (R u91 (R Z1390 u75 75) 91) u95 95)⟩,⟨(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173),Z5801,(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173),(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173)⟩,⟨(R u57 Z3001 57),Z6768,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z793,Z4630,(R Z7464 u46 46),Z793⟩,⟨Z1729,(R Z5180 u124 124),Z1729,Z1729⟩,⟨(R u128 Z2496 128),Z6058,(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3428,(R Z6897 u46 46),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3547,(R Z6929 u47 47),(R u65 Z21 65)⟩,⟨Z901,(R Z4682 u124 124),(R Z7512 u30 30),Z901⟩,⟨(R u103 Z1802 103),Z5230,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2598,Z6138,Z2598,Z2598⟩⟩,⟨⟨(R u65 Z208 65),(R Z4029 u78 78),Z7069,(R u65 Z208 65)⟩,⟨(R (R Z1100 u30 30) u150 150),(R Z4798 u78 78),(R (R Z7787 u46 46) u95 95),(R (R Z1100 u30 30) u150 150)⟩,⟨Z1973,Z5404,Z1973,Z1973⟩,⟨(R (R (R u53 Z2736 53) u61 61) u181 181),Z6394,(R (R (R u53 Z2736 53) u61 61) u181 181),(R (R (R u53 Z2736 53) u61 61) u181 181)⟩⟩,⟨⟨(R u1 Z392 1),Z4187,(R (R Z7199 u47 47) u75 75),(R u1 Z392 1)⟩,⟨Z1235,(R Z4927 u106 106),Z1235,Z1235⟩,⟨(R (R Z2162 u46 46) u170 170),Z5694,(R (R Z2162 u46 46) u170 170),(R (R Z2162 u46 46) u170 170)⟩,⟨(R u128 Z2899 128),Z6653,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨Z651,Z4491,(R (R Z7367 u47 47) u95 95),Z651⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5051 u124 124),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2398 u78 78) u126 126),Z5834,(R (R Z2398 u78 78) u126 126),(R (R Z2398 u78 78) u126 126)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6796 u30 30),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3637,(R Z6972 u30 30),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u91 Z952 91),Z4718,(R (R Z7601 u46 46) u95 95),(R u91 Z952 91)⟩,⟨(R u68 Z1848 68),Z5278,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2637 u179 179),(R (R Z6218 u46 46) u75 75),(R Z2637 u179 179),(R Z2637 u179 179)⟩⟩,⟨⟨Z250,Z4066,(R Z7103 u46 46),Z250⟩,⟨Z1123,(R (R Z4846 u78 78) u124 124),Z1123,Z1123⟩,⟨(R u103 Z2023 103),(R Z5542 u106 106),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2753,Z6462,Z2753,Z2753⟩⟩,⟨⟨Z462,Z4236,(R (R (R Z7261 u46 46) u75 75) u95 95),Z462⟩,⟨Z1290,Z4967,Z1290,Z1290⟩,⟨(R Z2237 u75 75),(R Z5763 u106 106),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R u121 Z2933 121),Z6716,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z716,(R Z4570 u106 106),Z7423,Z716⟩,⟨Z1569,Z5109,Z1569,Z1569⟩,⟨(R u103 Z2441 103),Z5865,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3319,Z6831,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3730,(R (R Z7006 u47 47) u95 95),(R u4 Z146 4)⟩,⟨(R u4 Z990 4),(R Z4746 u78 78),(R Z7675 u47 47),(R u4 Z990 4)⟩,⟨(R u53 Z1891 53),Z5306,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2673,(R Z6282 u47 47),Z2673,Z2673⟩⟩,⟨⟨Z315,Z4101,(R Z7132 u30 30),Z315⟩,⟨Z1162,(R Z4875 u78 78),Z1162,Z1162⟩,⟨(R u103 Z2058 103),Z5562,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u117 Z2789 117),(R (R Z6533 u30 30) u95 95),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z554 4),Z4288,Z7296,(R u4 Z554 4)⟩,⟨Z1331,(R Z5012 u106 106),Z1331,Z1331⟩,⟨Z2264,(R (R Z5783 u106 106) u124 124),Z2264,Z2264⟩,⟨(R u57 Z2949 57),Z6740,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z760,(R Z4610 u124 124),(R Z7447 u30 30),Z760⟩,⟨Z1659,Z5161,Z1659,Z1659⟩,⟨Z2484,Z6010,Z2484,Z2484⟩,⟨Z3386,(R Z6870 u46 46),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z3978 u78 78),(R (R Z7043 u30 30) u75 75),(R u68 Z166 68)⟩,⟨(R u53 Z1043 53),(R Z4775 u78 78),(R (R (R Z7737 u30 30) u46 46) u95 95),(R u53 Z1043 53)⟩,⟨(R (R Z1948 u46 46) u166 166),(R Z5376 u106 106),(R (R Z1948 u46 46) u166 166),(R (R Z1948 u46 46) u166 166)⟩,⟨Z2704,(R Z6336 u46 46),Z2704,Z2704⟩⟩,⟨⟨(R u4 Z351 4),Z4134,(R Z7170 u47 47),(R u4 Z351 4)⟩,⟨(R Z1204 u32 32),(R (R Z4898 u78 78) u124 124),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u57 Z2089 57),(R Z5666 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2847 117),(R Z6578 u95 95),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z603,Z4390,(R Z7334 u95 95),Z603⟩,⟨Z1394,Z5031,Z1394,Z1394⟩,⟨(R (R (R Z2321 u47 47) u61 61) u173 173),Z5807,(R (R (R Z2321 u47 47) u61 61) u173 173),(R (R (R Z2321 u47 47) u61 61) u173 173)⟩,⟨(R u57 Z3013 57),Z6773,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4646,(R Z7471 u47 47),(R u65 Z840 65)⟩,⟨Z1738,Z5186,Z1738,Z1738⟩,⟨(R u128 Z2500 128),Z6078,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3471,(R Z6905 u75 75),Z3471,Z3471⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37576 ok37576)
