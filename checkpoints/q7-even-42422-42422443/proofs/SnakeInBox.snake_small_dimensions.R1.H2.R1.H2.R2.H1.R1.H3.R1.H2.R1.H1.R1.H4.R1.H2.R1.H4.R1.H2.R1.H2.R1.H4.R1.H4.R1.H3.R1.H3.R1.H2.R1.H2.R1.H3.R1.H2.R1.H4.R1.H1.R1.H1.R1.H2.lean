import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s25787 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 9060335670) (lf 90119) (lf 90119)) (node (lf 15369412773) (lf 1144026463994495052) (lf 15369412773) (lf 15369412773)) (node (lf 990906280989769924) (lf 140752253059092) (lf 990906280989769924) (lf 990906280989769924)) (lf 17249001705)) (node (node (lf 2885902347) (lf 1144039658604183652) (lf 2885902347) (lf 2885902347)) (node (lf 103365905514636) (lf 1022425976594284558) (lf 103365905514636) (lf 103365905514636)) (node (lf 1549287205854838808) (lf 122058542678048) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3178765)) (node (node (lf 10182836929063844724740) (lf 9297969756748374245422) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1515577) (lf 1044959919126413348) (lf 1515577) (lf 1515577)) (node (lf 107598678076773038304280612) (lf 122059750834232) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3375437)) (node (node (lf 120958896832666) (lf 9371972909123995729972) (lf 120958896832666) (lf 120958896832666)) (node (lf 13490495683) (lf 17181687907) (lf 13490495683) (lf 13490495683)) (lf 8523735143) (lf 138547525812229))) (node (node (node (lf 1597579) (lf 1026922978548154426) (lf 1597579) (lf 1597579)) (node (lf 1035923583015338118) (lf 1135032458745249870) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5839151123) (lf 1153018271696814102) (lf 5839151123) (lf 5839151123)) (lf 1040507)) (node (node (lf 13758472331) (lf 6862999530218191224862) (lf 13758472331) (lf 13758472331)) (node (lf 131403384938639) (lf 107758783856660) (lf 131403384938639) (lf 131403384938639)) (node (lf 122610245066955) (lf 122058542710820) (lf 122610245066955) (lf 122610245066955)) (lf 3227927)) (node (node (lf 963857191810515078) (lf 7896125293534955274286) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105015911211163) (lf 138001461411888) (lf 105015911211163) (lf 105015911211163)) (node (lf 9076870068535266394278) (lf 1153040264479834172) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3391835)) (node (node (lf 88521357582479) (lf 1135019264605519926) (lf 88521357582479) (lf 88521357582479)) (node (lf 8486466154191170060422) (lf 1153040261258608652) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16040730801) (lf 1144001175226662919))) (node (node (node (lf 581639) (lf 1144026463994478597) (lf 581639) (lf 581639)) (node (lf 11879653541) (lf 9372081016405773746266) (lf 11879653541) (lf 11879653541)) (node (lf 14765719762) (lf 7305631313796454940698) (lf 14765719762) (lf 14765719762)) (lf 139104999932092)) (node (node (lf 783713206178758790) (lf 1144001175226859550) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 3959857203) (lf 124809469149206) (lf 3959857203) (lf 3959857203)) (node (lf 1810651) (lf 140751448358950) (lf 1810651) (lf 1810651)) (lf 3260711)) (node (node (lf 14564139161) (lf 918833285130797108) (lf 14564139161) (lf 14564139161)) (node (lf 16980091061) (lf 1130512370738184252) (lf 16980091061) (lf 16980091061)) (node (lf 15638241449) (lf 990906280519106630) (lf 15638241449) (lf 15638241449)) (lf 3424615)) (node (node (lf 8191075032088930599054) (lf 1144039658134208566) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 15638012101) (lf 1153009475066789902) (lf 15638012101) (lf 15638012101)) (lf 974899) (lf 1026916381612605486))) (node (node (node (lf 1646727) (lf 1144031961552699397) (lf 1646727) (lf 1646727)) (node (lf 11745452171) (lf 1022424876948422668) (lf 11745452171) (lf 11745452171)) (node (lf 122610110881943) (lf 936845490254118944) (lf 122610110881943) (lf 122610110881943)) (lf 3162371)) (node (node (lf 14027071633) (lf 1026907583170592798) (lf 14027071633) (lf 14027071633)) (node (lf 33538661720085) (lf 138001461280800) (lf 33538661720085) (lf 33538661720085)) (node (lf 193520221224992) (lf 1153030368069730352) (lf 193520221224992) (lf 193520221224992)) (lf 3211577)) (node (node (lf 14698111115) (lf 8043699249423435006004) (lf 14698111115) (lf 14698111115)) (node (lf 175925887434800) (lf 1044959921273897028) (lf 175925887434800) (lf 175925887434800)) (lf 614443) (lf 3187075)) (node (node (lf 12013838499) (lf 8412679170193105797178) (lf 12013838499) (lf 12013838499)) (node (lf 14698504331) (lf 140751448162318) (lf 14698504331) (lf 14698504331)) (lf 8389566565) (lf 963869285364187188)))) (node (node (node (node (lf 155659) (lf 125353251864630) (lf 155659) (lf 155659)) (node (lf 56628540153895) (lf 9371909871923351961676) (lf 56628540153895) (lf 56628540153895)) (node (lf 990906280989720716) (lf 999883789738131478) (lf 990906280989720716) (lf 990906280989720716)) (lf 16577667257)) (node (node (lf 10403045515) (lf 1144040758115811430) (lf 10403045515) (lf 10403045515)) (node (lf 25841409253391) (lf 1044959917650018318) (lf 25841409253391) (lf 25841409253391)) (node (lf 1777865) (lf 122059750637600) (lf 1777865) (lf 1777865)) (lf 3293453)) (node (node (lf 30238650343447) (lf 981880382318624814) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416622761) (lf 1022418281623388198) (lf 12416622761) (lf 12416622761)) (node (lf 127558718603460) (lf 972881985733853244) (lf 127558718603460) (lf 127558718603460)) (lf 3440975)) (node (node (lf 1302559) (lf 918836583665713206) (lf 1302559) (lf 1302559)) (node (lf 15369576645) (lf 140754334580840) (lf 15369576645) (lf 15369576645)) (lf 8523735087) (lf 86870478733342))) (node (node (node (lf 7158066364012550996100) (lf 1135009369605242938) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825541159) (lf 8412697199984778100822) (lf 3825541159) (lf 3825541159)) (node (lf 1728707) (lf 990896381693231126) (lf 1728707) (lf 1728707)) (lf 2089211)) (node (node (lf 1171471) (lf 8043591150937750011934) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715651726) (lf 118753900298260) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 9224371956933029675210) (lf 8560118003799113007142) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3162395)) (node (node (lf 3825410071) (lf 9371864819434403758126) (lf 3825410071) (lf 3825410071)) (node (lf 9224218816401005428890) (lf 124809469362224) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1908841) (lf 140752388063292) (lf 1908841) (lf 1908841)) (lf 3539291)) (node (node (lf 122606352326799) (lf 138546787237942) (lf 122606352326799) (lf 122606352326799)) (node (lf 4899528773) (lf 855766402102116366) (lf 4899528773) (lf 4899528773)) (lf 17248690353) (lf 95666571755566))) (node (node (node (lf 1630343) (lf 119855827861582) (lf 1630343) (lf 1630343)) (node (lf 15637815465) (lf 9372081023002843512934) (lf 15637815465) (lf 15637815465)) (node (lf 1761367) (lf 1153018271965249562) (lf 1761367) (lf 1761367)) (lf 210015244730486)) (node (node (lf 3288473615) (lf 8043618172535514284062) (lf 3288473615) (lf 3288473615)) (node (lf 12550840499) (lf 1022424877887946778) (lf 12550840499) (lf 12550840499)) (node (lf 16980353229) (lf 936849889374437424) (lf 16980353229) (lf 16980353229)) (lf 3457327)) (node (node (lf 50031738740763) (lf 1135006070465806388) (lf 50031738740763) (lf 50031738740763)) (node (lf 140200551866527) (lf 1130531062436134972) (lf 140200551866527) (lf 140200551866527)) (node (lf 1908905) (lf 1153040265150922822) (lf 1908905) (lf 1908905)) (lf 3309929)) (node (node (lf 1318945) (lf 7896125300132025040954) (lf 1318945) (lf 1318945)) (node (lf 8560262142083443769540) (lf 999900281875922958) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 111830139851395718072385586) (lf 1135002772669693998))) (node (node (node (lf 1646725) (lf 1026940570868416602) (lf 1646725) (lf 1646725)) (node (lf 12685025451) (lf 124809469067276) (lf 12685025451) (lf 12685025451)) (node (lf 122609976533143) (lf 936849888300695584) (lf 122609976533143) (lf 122609976533143)) (lf 3326211)) (node (node (lf 1543675923) (lf 9371909846634584522782) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740197) (lf 124809469231136) (lf 101716973740197) (lf 101716973740197)) (node (lf 827491) (lf 999920075367219248) (lf 827491) (lf 827491)) (lf 3440955)) (node (node (lf 10805797005) (lf 9371864822732938641460) (lf 10805797005) (lf 10805797005)) (node (lf 4765294659) (lf 124809469542470) (lf 4765294659) (lf 4765294659)) (lf 1958091) (lf 3416479)) (node (node (lf 8338730055520019054755) (lf 8412697184591615311930) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 51132458639373) (lf 140752387686414) (lf 51132458639373) (lf 51132458639373)) (lf 8523800679) (lf 1026919680147488820)))) (node (node (node (node (lf 1204357) (lf 138547525812278) (lf 1204357) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 9371972922318135263308) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1504262753983447054) (lf 855771900197208086) (lf 1504262753983447054) (lf 1504262753983447054)) (lf 15638143161)) (node (node (lf 13624369291) (lf 1144052852273938439) (lf 13624369291) (lf 13624369291)) (node (lf 97318524510351) (lf 140754333843470) (lf 97318524510351) (lf 97318524510351)) (node (lf 12765696388745191374922) (lf 1153042461624074272) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3178773)) (node (node (lf 84023517438318590189256710) (lf 7527109347266800336942) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 32439015923739) (lf 1022425978204897318) (lf 32439015923739) (lf 32439015923739)) (node (lf 57731273252903) (lf 1153029269363392572) (lf 57731273252903) (lf 57731273252903)) (lf 3424599)) (node (node (lf 17044242358287) (lf 1026922976333217846) (lf 17044242358287) (lf 17044242358287)) (node (lf 47834058006599) (lf 855771899526119436) (lf 47834058006599) (lf 47834058006599)) (lf 1958063) (lf 963857190736281630))) (node (node (node (lf 565253) (lf 112159246368844) (lf 565253) (lf 565253)) (node (lf 7046766629) (lf 9371972927815693402198) (lf 7046766629) (lf 7046766629)) (node (lf 14430134419) (lf 990906277297881110) (lf 14430134419) (lf 14430134419)) (lf 68727329366109)) (node (node (lf 81604190059559036492267526) (lf 837756396002263070) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11879702673) (lf 17181925396) (lf 11879702673) (lf 11879702673)) (node (lf 9224371956382669815962) (lf 1153024869840420902) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3522847)) (node (node (lf 5972893717) (lf 9298122879135705120814) (lf 5972893717) (lf 5972893717)) (node (lf 8389107771) (lf 1022420481854636088) (lf 8389107771) (lf 8389107771)) (node (lf 1621353597059530792) (lf 118761216000088) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 3440993)) (node (node (lf 105014032031887) (lf 1035945568885194806) (lf 105014032031887) (lf 105014032031887)) (node (lf 7047028805) (lf 7305604285601620901902) (lf 7047028805) (lf 7047028805)) (lf 140753461969072) (lf 918829990555516974))) (node (node (node (lf 598033) (lf 138547525812302) (lf 598033) (lf 598033)) (node (lf 3959775267) (lf 1022401787203895308) (lf 3959775267) (lf 3959775267)) (node (lf 65426780905495) (lf 122058542628890) (lf 65426780905495) (lf 65426780905495)) (lf 141304358756543)) (node (node (lf 9731956877) (lf 9371783745845017919518) (lf 9731956877) (lf 9731956877)) (node (lf 12550824083) (lf 140752723329050) (lf 12550824083) (lf 12550824083)) (node (lf 140202699579551) (lf 936852088397725744) (lf 140202699579551) (lf 140202699579551)) (lf 3375413)) (node (node (lf 10404368998033136959498) (lf 7896044232040197341236) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 139650796044446) (lf 15235416254) (lf 139650796044446) (lf 139650796044446)) (node (lf 893003) (lf 140751985573976) (lf 893003) (lf 893003)) (lf 3482023)) (node (node (lf 270353) (lf 9298077849736501100602) (lf 270353) (lf 270353)) (node (lf 5167996939) (lf 1153024868229808142) (lf 5167996939) (lf 5167996939)) (lf 2023603) (lf 98965106638900))) (node (node (node (lf 1384601) (lf 1135026961791287386) (lf 1384601) (lf 1384601)) (node (lf 12685025445) (lf 124804099375118) (lf 12685025445) (lf 12685025445)) (node (lf 8191327264458147414166) (lf 936852087323983904) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3547567)) (node (node (lf 10403111059) (lf 9298185920734395400222) (lf 10403111059) (lf 10403111059)) (node (lf 103366442524850) (lf 1022408385884373028) (lf 103366442524850) (lf 103366442524850)) (node (lf 1876195) (lf 936852088934596664) (lf 1876195) (lf 1876195)) (lf 3350935)) (node (node (lf 14832328845) (lf 8043744285419708792884) (lf 14832328845) (lf 14832328845)) (node (lf 13624729795) (lf 15235530960) (lf 13624729795) (lf 13624729795)) (lf 2056395) (lf 3539325)) (node (node (lf 88255274414891845003001860) (lf 8486529196882861523002) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12249124504285601153036) (lf 140748226035732) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 7986798647) (lf 1135006071204577332)))) (node (node (node (node (lf 1335431) (lf 918836587625283642) (lf 1335431) (lf 1335431)) (node (lf 783718705347707014) (lf 1135024762163740750) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 114912656949392) (lf 999887088273063958) (lf 114912656949392) (lf 114912656949392)) (lf 135255501242552)) (node (node (lf 9887797105876965343236) (lf 8412499010814847860766) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 131404458762415) (lf 124805710135316) (lf 131404458762415) (lf 131404458762415)) (node (lf 12765696388194831515674) (lf 7305658340891777351716) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3293461)) (node (node (lf 711652314142883974) (lf 8412553062806469427246) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 94905178115550791936065562) (lf 140752723427366) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 135805324288199) (lf 990906279848017980) (lf 135805324288199) (lf 135805324288199)) (lf 3211609)) (node (node (lf 88521357615255) (lf 112155421147190) (lf 88521357615255) (lf 88521357615255)) (node (lf 98531217821732469624815622) (lf 855787292689137676) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 17248936169) (lf 1134993976442454046))) (node (node (node (lf 1105927) (lf 1035940073541779532) (lf 1105927) (lf 1105927)) (node (lf 11342766245) (lf 8486529214475047567450) (lf 11342766245) (lf 11342766245)) (node (lf 14564352197) (lf 1153042460952985622) (lf 14564352197) (lf 14564352197)) (lf 14020088513050138345532)) (node (node (lf 6420178585566483398790) (lf 981871586225602590) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1450153) (lf 1022413882503069718) (lf 1450153) (lf 1450153)) (node (lf 68725718605901) (lf 7305793449980110340134) (lf 68725718605901) (lf 68725718605901)) (lf 3309861)) (node (node (lf 12416393367) (lf 9371927869829187059758) (lf 12416393367) (lf 12416393367)) (node (lf 12685107381) (lf 140752723574840) (lf 12685107381) (lf 12685107381)) (node (lf 1908967) (lf 122060287754328) (lf 1908967) (lf 1908967)) (lf 3391845)) (node (node (lf 122606218043535) (lf 1035947767908483126) (lf 122606218043535) (lf 122606218043535)) (node (lf 14564270279) (lf 7305631307199385174030) (lf 14564270279) (lf 14564270279)) (lf 958547) (lf 963865986829303854))) (node (node (node (lf 1106053) (lf 1035945570965700694) (lf 1106053) (lf 1106053)) (node (lf 1532075) (lf 1022413881831981068) (lf 1532075) (lf 1532075)) (node (lf 122610110882003) (lf 855774099891585056) (lf 122610110882003) (lf 122610110882003)) (lf 17249067261)) (node (node (lf 10805715085) (lf 9298077834343338311710) (lf 10805715085) (lf 10805715085)) (node (lf 33538930286629) (lf 1022413883174158368) (lf 33538930286629) (lf 33538930286629)) (node (lf 139652943790238) (lf 990896383438061616) (lf 139652943790238) (lf 139652943790238)) (lf 3408183)) (node (node (lf 14698143899) (lf 9297996781644673400884) (lf 14698143899) (lf 14698143899)) (node (lf 4094107697) (lf 17181925566) (lf 4094107697) (lf 4094107697)) (node (lf 909387) (lf 17181688016) (lf 909387) (lf 909387)) (lf 3506547)) (node (node (lf 1335331) (lf 1035930175722340410) (lf 1335331) (lf 1335331)) (node (lf 13758980291) (lf 140750240202766) (lf 13758980291) (lf 13758980291)) (lf 1859795) (lf 918833289090400308))) (node (node (node (lf 1138699) (lf 1035953267547095140) (lf 1138699) (lf 1138699)) (node (lf 103365905563812) (lf 1022408384407977998) (lf 103365905563812) (lf 103365905563812)) (node (lf 9076798001593970114710) (lf 891817190561988640) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3227913)) (node (node (lf 14161240211) (lf 6862999539014284247086) (lf 14161240211) (lf 14161240211)) (node (lf 31339772698647) (lf 124807321780260) (lf 31339772698647) (lf 31339772698647)) (node (lf 1876069) (lf 140750240546872) (lf 1876069) (lf 1876069)) (lf 3547567)) (node (node (lf 14832607393) (lf 8486484157588052852788) (lf 14832607393) (lf 14832607393)) (node (lf 1613893) (lf 17181925584) (lf 1613893) (lf 1613893)) (lf 8389501029) (lf 3441023)) (node (node (lf 15369281699) (lf 9371981919621785370682) (lf 15369281699) (lf 15369281699)) (node (lf 112713566560397) (lf 140750105313300) (lf 112713566560397) (lf 112713566560397)) (lf 2023639) (lf 102263641554998))))) (node (node (node (node (node (lf 155655) (lf 117656804573238) (lf 155655) (lf 155655)) (node (lf 8412526037914533249156) (lf 8043744298613848326220) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 936861435992506508) (lf 17181687828) (lf 936861435992506508) (lf 936861435992506508)) (lf 17249001689)) (node (node (lf 9597722763) (lf 1144039658738401380) (lf 9597722763) (lf 9597722763)) (node (lf 1433647) (lf 124808529559566) (lf 1433647) (lf 1433647)) (node (lf 1777879) (lf 1044939577892864032) (lf 1777879) (lf 1777879)) (lf 3195149)) (node (node (lf 1243022085866012676) (lf 9371756733043346669614) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 3825655861) (lf 140752723410980) (lf 3825655861) (lf 3825655861)) (node (lf 107598382910851810972958756) (lf 999920075904090168) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3391821)) (node (node (lf 990895282853200012) (lf 9298194940028278063156) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 13758931139) (lf 17181728990) (lf 13758931139) (lf 13758931139)) (lf 7449927759) (lf 783713205641134110))) (node (node (node (lf 1335443) (lf 1026922978682372154) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 1144039658134208590) (lf 1384489) (lf 1384489)) (node (lf 6107586627) (lf 1153022669743390742) (lf 6107586627) (lf 6107586627)) (lf 1007707)) (node (node (lf 1187981) (lf 7527082316872943042590) (lf 1187981) (lf 1187981)) (node (lf 7010555477762724118670) (lf 124807723646996) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122610245066907) (lf 855785095410679846) (lf 122610245066907) (lf 122610245066907)) (lf 3277079)) (node (node (lf 1253401) (lf 8043699246124900122670) (lf 1253401) (lf 1253401)) (node (lf 9224227824150620029098) (lf 1022424879364341808) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8781695141208057757862) (lf 999920076172525628) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3440987)) (node (node (lf 105014166282391) (lf 1144026463994478646) (lf 105014166282391) (lf 105014166282391)) (node (lf 1035945575462789254) (lf 1153042460281896972) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 17248886993) (lf 1144001175831429150))) (node (node (node (lf 1171591) (lf 1144026463994478599) (lf 1171591) (lf 1171591)) (node (lf 12416524453) (lf 9298194966416557129828) (lf 12416524453) (lf 12416524453)) (node (lf 14497235140) (lf 999887088541499418) (lf 14497235140) (lf 14497235140)) (lf 2089087)) (node (node (lf 1187857) (lf 7527109338470707314718) (lf 1187857) (lf 1187857)) (node (lf 3959873587) (lf 1044959918186889238) (lf 3959873587) (lf 3959873587)) (node (lf 14832853197) (lf 999920074696130598) (lf 14832853197) (lf 14832853197)) (lf 3309863)) (node (node (lf 972878685320454294) (lf 981883680853508148) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 2072765) (lf 124808529936444) (lf 2072765) (lf 2072765)) (node (lf 15638241481) (lf 122059750948934) (lf 15638241481) (lf 15638241481)) (lf 3457383)) (node (node (lf 8191210140627843104918) (lf 1135033558256894006) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14564335817) (lf 1153011674090078222) (lf 14564335817) (lf 14564335817)) (lf 811091) (lf 1035923580733145134))) (node (node (node (lf 1187973) (lf 1144031961552699399) (lf 1187973) (lf 1187973)) (node (lf 12550758563) (lf 1022425976460066828) (lf 12550758563) (lf 12550758563)) (node (lf 135804250415303) (lf 999895885037305888) (lf 135804250415303) (lf 135804250415303)) (lf 3227907)) (node (node (lf 14027202705) (lf 1134993975838097438) (lf 14027202705) (lf 14027202705)) (node (lf 93091568025198314593337380) (lf 1022424878290599968) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 23623073824) (lf 122059750768688) (lf 23623073824) (lf 23623073824)) (lf 3309881)) (node (node (lf 14698373275) (lf 8412634130898297126964) (lf 14698373275) (lf 14698373275)) (node (lf 175925887434784) (lf 140752723673156) (lf 175925887434784) (lf 175925887434784)) (lf 109412288176133264657432618) (lf 3219847)) (node (node (lf 11476983971) (lf 8486466146488078221370) (lf 11476983971) (lf 11476983971)) (node (lf 981896882577490058) (lf 1153040261392826382) (lf 981896882577490058) (lf 981896882577490058)) (lf 8389566517) (lf 981883683739484212)))) (node (node (node (node (lf 286731) (lf 126452763508790) (lf 286731) (lf 286731)) (node (lf 30239724199971) (lf 8412697194487219961932) (lf 30239724199971) (lf 30239724199971)) (node (lf 43435743043599) (lf 1153006177068728342) (lf 43435743043599) (lf 43435743043599)) (lf 17248887001)) (node (node (lf 11476787339) (lf 1144040758250029158) (lf 11476787339) (lf 11476787339)) (node (lf 11142328842871013457958) (lf 140747018625038) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 1777817) (lf 140751448309792) (lf 1777817) (lf 1777817)) (lf 3162383)) (node (node (lf 30238650327059) (lf 1026916379263418414) (lf 30238650327059) (lf 30238650327059)) (node (lf 12416622745) (lf 1130506871703568422) (lf 12416622745) (lf 12416622745)) (node (lf 127558718603428) (lf 122058542907452) (lf 127558718603428) (lf 127558718603428)) (lf 3457359)) (node (node (lf 18144022454295) (lf 102259816349750) (lf 18144022454295) (lf 18144022454295)) (node (lf 15369609413) (lf 936826797213990924) (lf 15369609413) (lf 15369609413)) (lf 7449731119) (lf 837756401169678366))) (node (node (node (lf 106501) (lf 1135009369739460666) (lf 106501) (lf 106501)) (node (lf 7046766631) (lf 9298140915524447191126) (lf 7046766631) (lf 7046766631)) (node (lf 1728659) (lf 122058542596118) (lf 1728659) (lf 1728659)) (lf 2056411)) (node (node (lf 43432789811215) (lf 8412526032412612132894) (lf 43432789811215) (lf 43432789811215)) (node (lf 8781505959783715618958) (lf 15235530772) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 9224371956933029675162) (lf 855787294433968166) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3244315)) (node (node (lf 5972893719) (lf 1035923578652573742) (lf 5972893719) (lf 5972893719)) (node (lf 9224227823600260169882) (lf 1044959919931719728) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 57731273498697) (lf 1153049060572987452) (lf 57731273498697) (lf 57731273498697)) (lf 3318163)) (node (node (lf 122608365609119) (lf 139646433083446) (lf 122608365609119) (lf 122608365609119)) (node (lf 5973286983) (lf 7305586271203111387150) (lf 5973286983) (lf 5973286983)) (lf 140753462165712) (lf 837765197128482862))) (node (node (node (lf 204807) (lf 125353386082382) (lf 204807) (lf 204807)) (node (lf 15637881001) (lf 1022395190134030348) (lf 15637881001) (lf 15637881001)) (node (lf 48934106587159) (lf 1153022670011826202) (lf 48934106587159) (lf 48934106587159)) (lf 210015244730478)) (node (node (lf 2214731789) (lf 8412553054010376405022) (lf 2214731789) (lf 2214731789)) (node (lf 12148170915) (lf 1022425977399590938) (lf 12148170915) (lf 12148170915)) (node (lf 140202699612375) (lf 999900284157624368) (lf 140202699612375) (lf 140202699612375)) (lf 3522863)) (node (node (lf 50031738707987) (lf 1144013269854765108) (lf 50031738707987) (lf 50031738707987)) (node (lf 140200551768223) (lf 140752723607612) (lf 140200551768223) (lf 140200551768223)) (node (lf 909421) (lf 1153042464174211142) (lf 909421) (lf 909421)) (lf 3359083)) (node (node (lf 2214846489) (lf 8043699252721969889338) (lf 2214846489) (lf 2214846489)) (node (lf 1663051) (lf 1153022669206519822) (lf 1663051) (lf 1663051)) (lf 2056439) (lf 1144009971790233646))) (node (node (node (lf 1253521) (lf 1035947769988956250) (lf 1253521) (lf 1253521)) (node (lf 11879669901) (lf 1044959917515800588) (lf 11879669901) (lf 11879669901)) (node (lf 135804653068439) (lf 999900283083882528) (lf 135804653068439) (lf 135804653068439)) (lf 3416479)) (node (node (lf 1812111379) (lf 8412697169198452523038) (lf 1812111379) (lf 1812111379)) (node (lf 103915996995749) (lf 1044959918857977888) (lf 103915996995749) (lf 103915996995749)) (node (lf 843875) (lf 1153042462697816112) (lf 843875) (lf 843875)) (lf 3473723)) (node (node (lf 12684894363) (lf 981883680853704756) (lf 12684894363) (lf 12684894363)) (node (lf 5570617411) (lf 1044959921408114758) (lf 5570617411) (lf 5570617411)) (lf 1958059) (lf 3441021)) (node (node (lf 1351717) (lf 8486484160886587736122) (lf 1351717) (lf 1351717)) (node (lf 59929625468941) (lf 1153049057485979662) (lf 59929625468941) (lf 59929625468941)) (lf 8523800663) (lf 1035926879268028468)))) (node (node (node (node (lf 1335429) (lf 139646903238710) (lf 1335429) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 9298194953222417596492) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12322920480632667160590) (lf 7231844335302459260950) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 140753999036632)) (node (node (lf 7453250302387237781643) (lf 1144052852877934716) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015240155303) (lf 124804636262420) (lf 105015240155303) (lf 105015240155303)) (node (lf 12765696388745191374874) (lf 140752387833888) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3195157)) (node (node (lf 84023517546404981246148614) (lf 837765193437495342) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11585104750433446281258) (lf 124808529756198) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 108203214782563847118798918) (lf 8117459208518689669180) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3473751)) (node (node (lf 1288047087694594070) (lf 1035930175722176566) (lf 1288047087694594070) (lf 1288047087694594070)) (node (lf 56630151028807) (lf 936836692818788364) (lf 56630151028807) (lf 56630151028807)) (lf 17114718439) (lf 981871589245796382))) (node (node (node (lf 1155205) (lf 963882479503720524) (lf 1155205) (lf 1155205)) (node (lf 3825606697) (lf 9298194958719975735382) (lf 3825606697) (lf 3825606697)) (node (lf 14698569923) (lf 122059750555670) (lf 14698569923) (lf 14698569923)) (lf 14020088513050675347548)) (node (node (lf 81605370651179753903570950) (lf 918821190502891550) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1450159) (lf 1022405086409916438) (lf 1450159) (lf 1450159)) (node (lf 1810525) (lf 882809991709884454) (lf 1810525) (lf 1810525)) (lf 3178789)) (node (node (lf 3825475609) (lf 9371909855430677545006) (lf 3825475609) (lf 3825475609)) (node (lf 68723570860085) (lf 1022424879901212728) (lf 68723570860085) (lf 68723570860085)) (node (lf 1621353596925313064) (lf 120960239255644) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 3473761)) (node (node (lf 122606218076303) (lf 1135024762163740726) (lf 122606218076303) (lf 122606218076303)) (node (lf 7047159881) (lf 1153006176531857422) (lf 7047159881) (lf 7047159881)) (lf 140753059315888) (lf 95666437734446))) (node (node (node (lf 598041) (lf 139647037456462) (lf 598041) (lf 598041)) (node (lf 3959775243) (lf 1022405085738827788) (lf 3959775243) (lf 3959775243)) (node (lf 12618104419557713788998) (lf 140751448260634) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 9445881521099734106334)) (node (node (lf 10805715087) (lf 918821190637289502) (lf 10805715087) (lf 10805715087)) (node (lf 837768498751226002) (lf 140754333941786) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 139652943790294) (lf 999902483180912688) (lf 139652943790294) (lf 139652943790294)) (lf 3391797)) (node (node (lf 10671579283) (lf 8043618184630142189620) (lf 10671579283) (lf 10671579283)) (node (lf 1144019321196232862) (lf 15235530942) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 892971) (lf 122060556337244) (lf 892971) (lf 892971)) (lf 3359091)) (node (node (lf 10805829785) (lf 9371864826031473524794) (lf 10805829785) (lf 10805829785)) (node (lf 6107553867) (lf 114361961136142) (lf 6107553867) (lf 6107553867)) (lf 2056419) (lf 837768495663366196))) (node (node (node (lf 1646745) (lf 1135026961187028999) (lf 1646745) (lf 1646745)) (node (lf 11879620749) (lf 1022399588314824718) (lf 11879620749) (lf 11879620749)) (node (lf 9076798002144061571222) (lf 999902482107170848) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3383707)) (node (node (lf 12013723795) (lf 9371972897029367824414) (lf 12013723795) (lf 12013723795)) (node (lf 101167217918116) (lf 1022413883442593828) (lf 101167217918116) (lf 101167217918116)) (node (lf 1892579) (lf 999902483717783608) (lf 1892579) (lf 1892579)) (lf 3375425)) (node (node (lf 14832607387) (lf 9298122882434240004148) (lf 14832607387) (lf 14832607387)) (node (lf 14161600707) (lf 16846143696) (lf 14161600707) (lf 14161600707)) (lf 2056363) (lf 3359103)) (node (node (lf 10773348927599102173188) (lf 9298185936127558189114) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 12249124504285601103884) (lf 140749299908628) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 7986667575) (lf 1144013270325116980)))) (node (node (node (node (lf 1597575) (lf 102263641718842) (lf 1597575) (lf 1597575)) (node (lf 8486285992611741450374) (lf 1144031961552699470) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1728595) (lf 8560009908611962896406) (lf 1728595) (lf 1728595)) (lf 140753059381432)) (node (node (lf 1207006482650996740) (lf 9297942726354516951070) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 131403519221903) (lf 124806381305876) (lf 131403519221903) (lf 131403519221903)) (node (lf 122610379350227) (lf 1153012775078117412) (lf 122610379350227) (lf 122610379350227)) (lf 3326229)) (node (node (lf 7895918115861830975622) (lf 8486340039101441851438) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11585104749883086422042) (lf 140754334040102) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 128108608413863) (lf 122059750867004) (lf 128108608413863) (lf 128108608413863)) (lf 3277145)) (node (node (lf 88521357615247) (lf 963882476215304246) (lf 88521357615247) (lf 88521357615247)) (node (lf 127008023060679) (lf 1153024868095590412) (lf 127008023060679) (lf 127008023060679)) (lf 16040927409) (lf 1134993976576671774))) (node (node (node (lf 122887) (lf 1135019264605519877) (lf 122887) (lf 122887)) (node (lf 11879653543) (lf 9298185953719744233562) (lf 11879653543) (lf 11879653543)) (node (lf 14832787653) (lf 140752387751958) (lf 14832787653) (lf 14832787653)) (lf 114852565098911132447113276)) (node (node (lf 711647915559436422) (lf 1026907583170396190) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1450129) (lf 1022418280549646358) (lf 1450129) (lf 1450129)) (node (lf 8389369933) (lf 1153029267886997542) (lf 8389369933) (lf 8389369933)) (lf 3162407)) (node (node (lf 14563877015) (lf 9298185929530488422446) (lf 14563877015) (lf 14563877015)) (node (lf 1548475) (lf 140754334187576) (lf 1548475) (lf 1548475)) (node (lf 15638257865) (lf 122060556189788) (lf 15638257865) (lf 15638257865)) (lf 3424613)) (node (node (lf 122608365592727) (lf 1135026961187029046) (lf 122608365592727) (lf 122608365592727)) (node (lf 15638012103) (lf 936836692953006094) (lf 15638012103) (lf 15638012103)) (lf 958515) (lf 981880385204600878))) (node (node (node (lf 1187975) (lf 1035945571099918422) (lf 1187975) (lf 1187975)) (node (lf 1400971) (lf 1022418279878557708) (lf 1400971) (lf 1400971)) (node (lf 119311441748167) (lf 855775199403229216) (lf 119311441748167) (lf 119311441748167)) (lf 17249067261)) (node (node (lf 11879456909) (lf 9371864810638310735902) (lf 11879456909) (lf 11879456909)) (node (lf 33538930286613) (lf 1022418281220735008) (lf 33538930286613) (lf 33538930286613)) (node (lf 139652943757470) (lf 122058542809136) (lf 139652943757470) (lf 139652943757470)) (lf 3424567)) (node (node (lf 12550627475) (lf 9371783757939645825076) (lf 12550627475) (lf 12550627475)) (node (lf 4094107681) (lf 1022425980218163268) (lf 4094107681) (lf 4094107681)) (node (lf 909355) (lf 140752388292696) (lf 909355) (lf 909355)) (lf 3539315)) (node (node (lf 2617548835) (lf 1135009369000886330) (lf 2617548835) (lf 2617548835)) (node (lf 14698520779) (lf 1153029266276384782) (lf 14698520779) (lf 14698520779)) (lf 1859763) (lf 98964972617780))) (node (node (node (lf 1006739467) (lf 1035953267681312868) (lf 1006739467) (lf 1006739467)) (node (lf 96768433094796) (lf 1022413881966198798) (lf 96768433094796) (lf 96768433094796)) (node (lf 1777753) (lf 114361961283616) (lf 1777753) (lf 1777753)) (lf 3260681)) (node (node (lf 945853788618670227) (lf 7527082325669036064814) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 11437512781245968695334) (lf 1022424878559035428) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 59930430971973) (lf 8117459206319666413624) (lf 59930430971973) (lf 59930430971973)) (lf 3260741)) (node (node (lf 14832607373) (lf 9298140896832749518900) (lf 14832607373) (lf 14832607373)) (node (lf 55530505183301) (lf 140754334449752) (lf 55530505183301) (lf 55530505183301)) (lf 7315693645) (lf 3473791)) (node (node (lf 125906229436579) (lf 9372080998813587701818) (lf 125906229436579) (lf 125906229436579)) (node (lf 121510062301381) (lf 120959030493204) (lf 121510062301381) (lf 121510062301381)) (lf 17114783975) (lf 112159112134710))))) (node (node (node (node (node (lf 286727) (lf 119855693643830) (lf 286727) (lf 286727)) (node (lf 1368103) (lf 8412679180088710447180) (lf 1368103) (lf 1368103)) (node (lf 990906280989769868) (lf 855768601662275606) (lf 990906280989769868) (lf 990906280989769868)) (lf 17249001657)) (node (node (lf 10403029131) (lf 1135033558861054054) (lf 10403029131) (lf 10403029131)) (node (lf 26941189349391) (lf 1022438071222370318) (lf 26941189349391) (lf 26941189349391)) (node (lf 14564384969) (lf 140750240350240) (lf 14564384969) (lf 14564384969)) (lf 3244301)) (node (node (lf 1243022086067363844) (lf 918829986595913774) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 3825639449) (lf 140754334023716) (lf 3825639449) (lf 3825639449)) (node (lf 107598678076771388835266596) (lf 1153042463234687032) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3457357)) (node (node (lf 120958896783500) (lf 9371981916323250487348) (lf 120958896783500) (lf 120958896783500)) (node (lf 15369543875) (lf 17181925598) (lf 15369543875) (lf 15369543875)) (lf 7449927727) (lf 810734803271188510))) (node (node (node (lf 1597587) (lf 1035930177802911802) (lf 1597587) (lf 1597587)) (node (lf 2751782949) (lf 1135033558256894030) (lf 2751782949) (lf 2751782949)) (node (lf 1761491) (lf 855787293360226326) (lf 1761491) (lf 1761491)) (lf 1007675)) (node (node (lf 13758505101) (lf 810734799580200990) (lf 13758505101) (lf 13758505101)) (node (lf 8781505959783715651750) (lf 124807857881108) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122610245001371) (lf 7231952430489609371686) (lf 122610245001371) (lf 122610245001371)) (lf 3293463)) (node (node (lf 1677910037) (lf 8412634127599762243630) (lf 1677910037) (lf 1677910037)) (node (lf 9224227824150620029082) (lf 124808529838128) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9076843046387410583718) (lf 8560280145480326545468) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3473755)) (node (node (lf 122606352326807) (lf 119852807864374) (lf 122606352326807) (lf 122606352326807)) (node (lf 1035945575395639430) (lf 140752387670028) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 17248886961) (lf 810743599364210734))) (node (node (node (lf 1237127) (lf 1144026464598868044) (lf 1237127) (lf 1237127)) (node (lf 15637749925) (lf 9371981942711529554020) (lf 15637749925) (lf 15637749925)) (node (lf 14765670596) (lf 8560009910810986151962) (lf 14765670596) (lf 14765670596)) (lf 1720444884832141422)) (node (node (lf 1140973581) (lf 837756397344473118) (lf 1140973581) (lf 1140973581)) (node (lf 3691405347) (lf 140752723296278) (lf 3691405347) (lf 3691405347)) (node (lf 1810637) (lf 1153042462026727462) (lf 1810637) (lf 1810637)) (lf 3408175)) (node (node (lf 1269787) (lf 1026919677798301748) (lf 1269787) (lf 1269787)) (node (lf 105015911243935) (lf 124809469460540) (lf 105015911243935) (lf 105015911243935)) (node (lf 15638241449) (lf 140751448621126) (lf 15638241449) (lf 15638241449)) (lf 3539303)) (node (node (lf 8191210140627843072142) (lf 1144052852273938486) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 15638077641) (lf 1153012773601722382) (lf 15638077641) (lf 15638077641)) (lf 811059) (lf 1035923580867362862))) (node (node (node (lf 1253509) (lf 1144031962157006934) (lf 1253509) (lf 1253509)) (node (lf 12550758539) (lf 124808529543180) (lf 12550758539) (lf 12550758539)) (node (lf 119311441649815) (lf 1153018272367902752) (lf 119311441649815) (lf 119311441649815)) (lf 3260675)) (node (node (lf 7674638256168252850316) (lf 1144001175227056158) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 93091568025198314593337364) (lf 1022425977802244128) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 23623041056) (lf 140751448440880) (lf 23623041056) (lf 23623041056)) (lf 3359035)) (node (node (lf 120409073901723) (lf 8486421107193269551156) (lf 120409073901723) (lf 120409073901723)) (node (lf 175925618933792) (lf 140754334285892) (lf 175925618933792) (lf 175925618933792)) (lf 1958115) (lf 3375485)) (node (node (lf 12013854883) (lf 9298122885732774887482) (lf 12013854883) (lf 12013854883)) (node (lf 1679437) (lf 999920073085517838) (lf 1679437) (lf 1679437)) (lf 7852564533) (lf 981883683873701940)))) (node (node (node (node (lf 286739) (lf 126452897726518) (lf 286739) (lf 286739)) (node (lf 56628540137507) (lf 9298140910026889052236) (lf 56628540137507) (lf 56628540137507)) (node (lf 1504262753983479878) (lf 6051252714582900473878) (lf 1504262753983479878) (lf 1504262753983479878)) (lf 17248886969)) (node (node (lf 13624270987) (lf 1144052852273938437) (lf 13624270987) (lf 13624270987)) (node (lf 97318524510375) (lf 140752723230734) (lf 97318524510375) (lf 97318524510375)) (node (lf 1794139) (lf 1153040262600785952) (lf 1794139) (lf 1794139)) (lf 3211535)) (node (node (lf 47832447049751) (lf 1135002771930923054) (lf 47832447049751) (lf 47832447049751)) (node (lf 101716906541208) (lf 138001461329958) (lf 101716906541208) (lf 101716906541208)) (node (lf 125909249589412) (lf 1044939579771912252) (lf 125909249589412) (lf 125909249589412)) (lf 3490127)) (node (node (lf 18144022454287) (lf 963872580610506806) (lf 18144022454287) (lf 18144022454287)) (node (lf 8412634141899923931268) (lf 1152999579327774732) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1958119) (lf 918821194462494750))) (node (node (node (lf 172037) (lf 1144016568860000314) (lf 172037) (lf 172037)) (node (lf 3288670245) (lf 9371927891819419615318) (lf 3288670245) (lf 3288670245)) (node (lf 14698602707) (lf 140750240268310) (lf 14698602707) (lf 14698602707)) (lf 2056379)) (node (node (lf 43432789794827) (lf 9297969747952281223198) (lf 43432789794827) (lf 43432789794827)) (node (lf 1450033) (lf 127558583386132) (lf 1450033) (lf 1450033)) (node (lf 9224371956933029609626) (lf 8117414160427787976742) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3277083)) (node (node (lf 2214797333) (lf 1135002771931119662) (lf 2214797333) (lf 2214797333)) (node (lf 1548349) (lf 140752723509296) (lf 1548349) (lf 1548349)) (node (lf 57731273498665) (lf 122059079794758) (lf 57731273498665) (lf 57731273498665)) (lf 3375457)) (node (node (lf 105014032031895) (lf 981902372551442486) (lf 105014032031895) (lf 105014032031895)) (node (lf 7047028807) (lf 1153003977508569102) (lf 7047028807) (lf 7047028807)) (lf 140753462165680) (lf 837765197262700590))) (node (node (node (lf 204817) (lf 126452897726542) (lf 204817) (lf 204817)) (node (lf 1400875) (lf 124803965157388) (lf 1400875) (lf 1400875)) (node (lf 48934106488855) (lf 855787293628661786) (lf 48934106488855) (lf 48934106488855)) (lf 1720444884832141422)) (node (node (lf 3288473613) (lf 8486340030305348829214) (lf 3288473613) (lf 3288473613)) (node (lf 12148170899) (lf 124808529657882) (lf 12148170899) (lf 12148170899)) (node (lf 122610245099679) (lf 1153022671488221232) (lf 122610245099679) (lf 122610245099679)) (lf 3244337)) (node (node (lf 50031738707979) (lf 7527109350565335220276) (lf 50031738707979) (lf 50031738707979)) (node (lf 105015844126878) (lf 140754334220348) (lf 105015844126878) (lf 105015844126878)) (node (lf 893027) (lf 140752388145222) (lf 893027) (lf 893027)) (lf 3457387)) (node (node (lf 270367) (lf 8412634134196832010298) (lf 270367) (lf 270367)) (node (lf 5302231115) (lf 855787292823355406) (lf 5302231115) (lf 5302231115)) (lf 2023651) (lf 1144009971924451374))) (node (node (node (lf 1384593) (lf 1035947770123173978) (lf 1384593) (lf 1384593)) (node (lf 11476967565) (lf 140752723214348) (lf 11476967565) (lf 11476967565)) (node (lf 135804116066455) (lf 1153022670414479392) (lf 135804116066455) (lf 135804116066455)) (lf 3449251)) (node (node (lf 1812127763) (lf 9298140884738121613342) (lf 1812127763) (lf 1812127763)) (node (lf 103916265447589) (lf 140752723378208) (lf 103916265447589) (lf 103916265447589)) (node (lf 811075) (lf 140752387964976) (lf 811075) (lf 811075)) (lf 3506491)) (node (node (lf 14832378011) (lf 1135006070466002996) (lf 14832378011) (lf 14832378011)) (node (lf 13356277955) (lf 140754334302278) (lf 13356277955) (lf 13356277955)) (lf 1859787) (lf 3473789)) (node (node (lf 10773132748219717271556) (lf 9298140900131284402234) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 12249124504285601153092) (lf 140747554865172) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 8523800631) (lf 1035926879402246196)))) (node (node (node (node (lf 1597573) (lf 139647037456438) (lf 1597573) (lf 1597573)) (node (lf 127005338443943) (lf 9371981929517390020684) (lf 127005338443943) (lf 127005338443943)) (node (lf 14027432137) (lf 7305631311597431685142) (lf 14027432137) (lf 14027432137)) (lf 140753999036600)) (node (node (lf 1155085) (lf 6641611579735509680158) (lf 1155085) (lf 1155085)) (node (lf 97318524477583) (lf 124805307432980) (lf 97318524477583) (lf 97318524477583)) (node (lf 12765696388745191309338) (lf 6789149506826970382372) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3227925)) (node (node (lf 118207768879251) (lf 7896044228741662457902) (lf 118207768879251) (lf 118207768879251)) (node (lf 11585104750433446281242) (lf 124809469280294) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 108203214782563847118798886) (lf 1153030368875036732) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3490135)) (node (node (lf 1288047087694594062) (lf 1135009369000722486) (lf 1288047087694594062) (lf 1288047087694594062)) (node (lf 56630151012419) (lf 1153009474932572172) (lf 56630151012419) (lf 56630151012419)) (lf 16040911023) (lf 1026907585519583262))) (node (node (node (lf 1351813) (lf 981896878013235276) (lf 1351813) (lf 1351813)) (node (lf 7046832169) (lf 9371981935014948159574) (lf 7046832169) (lf 7046832169)) (node (lf 14698569875) (lf 140751448227862) (lf 14698569875) (lf 14698569875)) (lf 14020088513050675347516)) (node (node (lf 96217938927759) (lf 86866653528094) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879702697) (lf 1022407285433204758) (lf 11879702697) (lf 11879702697)) (node (lf 6241869901) (lf 122058542727206) (lf 6241869901) (lf 6241869901)) (lf 3195173)) (node (node (lf 5972959257) (lf 8486484154289517969454) (lf 5972959257) (lf 5972959257)) (node (lf 8389107765) (lf 124808529903672) (lf 8389107765) (lf 8389107765)) (node (lf 15638257893) (lf 14899871934) (lf 15638257893) (lf 15638257893)) (lf 3490145)) (node (node (lf 122608365592731) (lf 1144031961552699446) (lf 122608365592731) (lf 122608365592731)) (node (lf 13490512069) (lf 6125039686479826386958) (lf 13490512069) (lf 13490512069)) (lf 974965) (lf 95666571952174))) (node (node (node (lf 598057) (lf 981902375571374166) (lf 598057) (lf 598057)) (node (lf 1433771) (lf 1022407284762116108) (lf 1433771) (lf 1433771)) (node (lf 12618104419557713788950) (lf 1153042461221421082) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 9445881521099734106302)) (node (node (lf 11879456911) (lf 7896125284738862252062) (lf 11879456911) (lf 11879456911)) (node (lf 1482805) (lf 1022407286104293408) (lf 1482805) (lf 1482805)) (node (lf 122610177982622) (lf 1153024870511509552) (lf 122610177982622) (lf 122610177982622)) (lf 3424565)) (node (node (lf 10671579275) (lf 8412553066105004310580) (lf 10671579275) (lf 10671579275)) (node (lf 139650795946142) (lf 16846143678) (lf 139650795946142) (lf 139650795946142)) (node (lf 909411) (lf 140752254009436) (lf 909411) (lf 909411)) (lf 3391859)) (node (node (lf 10805829777) (lf 981886979388588090) (lf 10805829777) (lf 10805829777)) (node (lf 6107521091) (lf 990896381156360206) (lf 6107521091) (lf 6107521091)) (lf 2056403) (lf 837768495797583924))) (node (node (node (lf 1646761) (lf 1135026961925505114) (lf 1646761) (lf 1646761)) (node (lf 12685025421) (lf 1022405085873045518) (lf 12685025421) (lf 12685025421)) (node (lf 9076770979996205891734) (lf 1153024869437767712) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3178761)) (node (node (lf 14161207443) (lf 9298194927933650157598) (lf 14161207443) (lf 14161207443)) (node (lf 103366241173668) (lf 1022418281489170468) (lf 103366241173668) (lf 103366241173668)) (node (lf 1859779) (lf 1153024871048380472) (lf 1859779) (lf 1859779)) (lf 3408193)) (node (node (lf 12684894349) (lf 9371909858729212428340) (lf 12684894349) (lf 12684894349)) (node (lf 14161633475) (lf 127558584238184) (lf 14161633475) (lf 14161633475)) (lf 1663147) (lf 3383707)) (node (node (lf 11342749859) (lf 9371972912422530613306) (lf 11342749859) (lf 11342749859)) (node (lf 114912724082885) (lf 140749836845076) (lf 114912724082885) (lf 114912724082885)) (lf 2089207) (lf 1144013270459334708)))) (node (node (node (node (lf 1204363) (lf 963872583899070522) (lf 1204363) (lf 1204363)) (node (lf 1035920284480454790) (lf 1026940568519524430) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 6107619411) (lf 1153009475603660822) (lf 6107619411) (lf 6107619411)) (lf 2056315)) (node (node (lf 1155211) (lf 9371729702649489375262) (lf 1155211) (lf 1155211)) (node (lf 105015105904783) (lf 124806918242324) (lf 105015105904783) (lf 105015105904783)) (node (lf 122610379350219) (lf 8117414159328276348964) (lf 122610379350219) (lf 122610379350219)) (lf 3162391)) (node (node (lf 963853893275631750) (lf 9297996778346138517550) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105016045559987) (lf 1022418282294476848) (lf 105016045559987) (lf 105016045559987)) (node (lf 135805189808295) (lf 140751448539196) (lf 135805189808295) (lf 135805189808295)) (lf 3342681)) (node (node (lf 105014166282395) (lf 981896874993221686) (lf 105014166282395) (lf 105014166282395)) (node (lf 963880284776317062) (lf 122058542514188) (lf 963880284776317062) (lf 963880284776317062)) (lf 17248936145) (lf 1144001175226662917))) (node (node (node (lf 188423) (lf 1135019264605519879) (lf 188423) (lf 188423)) (node (lf 12416524455) (lf 9371972930014716657754) (lf 12416524455) (lf 12416524455)) (node (lf 14832836805) (lf 6125039693076896153626) (lf 14832836805) (lf 14832836805)) (lf 140754468946140)) (node (node (lf 783705509597364358) (lf 1035914782559354910) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1466419) (lf 1022425977131155478) (lf 1466419) (lf 1466419)) (node (lf 14832853197) (lf 1153030367398641702) (lf 14832853197) (lf 14832853197)) (lf 3211559)) (node (node (lf 12416458905) (lf 9298194936729743179822) (lf 12416458905) (lf 12416458905)) (node (lf 1548469) (lf 138001461510204) (lf 1548469) (lf 1548469)) (node (lf 1908965) (lf 140752253861980) (lf 1908965) (lf 1908965)) (lf 3457381)) (node (node (lf 122608365592719) (lf 1144034160575987766) (lf 122608365592719) (lf 122608365592719)) (node (lf 14027399365) (lf 999887087736193038) (lf 14027399365) (lf 14027399365)) (lf 974947) (lf 981880385338818606))) (node (node (node (lf 1253511) (lf 1135024762768031830) (lf 1253511) (lf 1253511)) (node (lf 11745452195) (lf 1022420478901846028) (lf 11745452195) (lf 11745452195)) (node (lf 122610110881991) (lf 1153012774809681952) (lf 122610110881991) (lf 122610110881991)) (lf 2105599)) (node (node (lf 14026940557) (lf 963857187447881758) (lf 14026940557) (lf 14026940557)) (node (lf 31339638464533) (lf 1022420480244023328) (lf 31339638464533) (lf 31339638464533)) (node (lf 6241853473) (lf 140750240481328) (lf 6241853473) (lf 6241853473)) (lf 3473719)) (node (node (lf 14698111123) (lf 918833285265195060) (lf 14698111123) (lf 14698111123)) (node (lf 4094042145) (lf 124808530001988) (lf 4094042145) (lf 4094042145)) (node (lf 811083) (lf 140752388325468) (lf 811083) (lf 811083)) (lf 3252619)) (node (node (lf 11208532131) (lf 1144016568389845050) (lf 11208532131) (lf 11208532131)) (node (lf 13758980235) (lf 1153030365788028942) (lf 13758980235) (lf 13758980235)) (lf 1728691) (lf 98965106835508))) (node (node (node (lf 1812045835) (lf 1135032459349426276) (lf 1812045835) (lf 1812045835)) (node (lf 103365905563788) (lf 1022418280012775438) (lf 103365905563788) (lf 103365905563788)) (node (lf 5973401673) (lf 972881983854805024) (lf 5973401673) (lf 5973401673)) (lf 3293449)) (node (node (lf 10182836929063844724740) (lf 810743595673223214) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11437512781245968695318) (lf 1022425978070679588) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 57731139018789) (lf 999907981276004408) (lf 57731139018789) (lf 57731139018789)) (lf 3342661)) (node (node (lf 103364831690892) (lf 9371927873127721943092) (lf 103364831690892) (lf 103364831690892)) (node (lf 11953832472922519257092) (lf 140754334482524) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 8389501005) (lf 3506559)) (node (node (lf 12148088997) (lf 963882476215320652) (lf 12148088997) (lf 12148088997)) (node (lf 114912724033677) (lf 14899724308) (lf 114912724033677) (lf 114912724033677)) (lf 17114783959) (lf 112159246352438))))) (node (node (node (node (node (lf 548871) (lf 119855827861558) (lf 548871) (lf 548871)) (node (lf 30239724216359) (lf 9298122895628379537484) (lf 30239724216359) (lf 30239724216359)) (node (lf 990904631520952460) (lf 7305604289999667413014) (lf 990904631520952460) (lf 990904631520952460)) (lf 16577798361)) (node (node (lf 13624254603) (lf 1135033558995271782) (lf 13624254603) (lf 13624254603)) (node (lf 26941189316623) (lf 124809469083662) (lf 26941189316623) (lf 26941189316623)) (node (lf 14564384921) (lf 1153030366995988512) (lf 14564384921) (lf 14564384921)) (lf 3260685)) (node (node (lf 1237015) (lf 95662746550318) (lf 1237015) (lf 1237015)) (node (lf 11511025036863824265240) (lf 1022413883576811558) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 128108474179749) (lf 140752388030520) (lf 128108474179749) (lf 128108474179749)) (lf 3408207)) (node (node (lf 120958896832652) (lf 9372080995515052818484) (lf 120958896832652) (lf 120958896832652)) (node (lf 13758963909) (lf 140753059471464) (lf 13758963909) (lf 13758963909)) (lf 8523735119) (lf 810734803405406238))) (node (node (node (lf 1597603) (lf 1035930177937129530) (lf 1597603) (lf 1597603)) (node (lf 3288670247) (lf 1144052852273938510) (lf 3288670247) (lf 3288670247)) (node (lf 1794259) (lf 1153024868766679062) (lf 1794259) (lf 1794259)) (lf 2072827)) (node (node (lf 1679501) (lf 7896017198347805163550) (lf 1679501) (lf 1679501)) (node (lf 8781442908838841073806) (lf 15235416084) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 120410684874907) (lf 999900283486535718) (lf 120410684874907) (lf 120410684874907)) (lf 3326231)) (node (node (lf 2214797335) (lf 9298077843139431333934) (lf 2214797335) (lf 2214797335)) (node (lf 9224227824150619963546) (lf 1022438073504071728) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9076870067985174806694) (lf 1153042463503122492) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3490139)) (node (node (lf 105014166282383) (lf 125351037091894) (lf 105014166282383) (lf 105014166282383)) (node (lf 1646665) (lf 140747017977870) (lf 1646665) (lf 1646665)) (lf 15638077617) (lf 95666437537838))) (node (node (node (lf 1368199) (lf 117656804573262) (lf 1368199) (lf 1368199)) (node (lf 12416589993) (lf 9372081021903331885156) (lf 12416589993) (lf 12416589993)) (node (lf 14765719748) (lf 1153009475872096282) (lf 14765719748) (lf 14765719748)) (lf 1720444884832141422)) (node (node (lf 2214731791) (lf 7896044219945569435678) (lf 2214731791) (lf 2214731791)) (node (lf 3691405331) (lf 140754333909014) (lf 3691405331) (lf 3691405331)) (node (lf 2072797) (lf 855785096081768496) (lf 2072797) (lf 2072797)) (lf 3440943)) (node (node (lf 32437673615379) (lf 1035926877187260468) (lf 32437673615379) (lf 32437673615379)) (node (lf 140200551866543) (lf 1044959920737026108) (lf 140200551866543) (lf 140200551866543)) (node (lf 1908937) (lf 8117540278809540624454) (lf 1908937) (lf 1908937)) (lf 3211625)) (node (node (lf 8191210140077751713934) (lf 918836583800078394) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15638143177) (lf 1153018271159943182) (lf 15638143177) (lf 15638143177)) (lf 679987) (lf 1135002772535476270))) (node (node (node (lf 1384581) (lf 1026940570734198874) (lf 1384581) (lf 1384581)) (node (lf 11879669925) (lf 1022435872064864268) (lf 11879669925) (lf 11879669925)) (node (lf 118211661586583) (lf 855785095008026656) (lf 118211661586583) (lf 118211661586583)) (lf 3293443)) (node (node (lf 1204243) (lf 9298122870339612098590) (lf 1204243) (lf 1204243)) (node (lf 103916265447603) (lf 124808529707040) (lf 103916265447603) (lf 103916265447603)) (node (lf 193520221224992) (lf 1153040263674527792) (lf 193520221224992) (lf 193520221224992)) (lf 3391803)) (node (node (lf 8043618172539877081226) (lf 9298077846437966217268) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1597507) (lf 124808530018374) (lf 1597507) (lf 1597507)) (lf 2056431) (lf 3391869)) (node (node (lf 12013887651) (lf 9371909862027747311674) (lf 12013887651) (lf 12013887651)) (node (lf 51132458688525) (lf 1153042460416114702) (lf 51132458688525) (lf 51132458688525)) (lf 2023543) (lf 1026919680013271092)))) (node (node (node (node (lf 77978150488493595035746308) (lf 138547391594550) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 9371927886321861476428) (lf 56628540203047) (lf 56628540203047)) (node (lf 1504262753983479822) (lf 6125039690877872898070) (lf 1504262753983479822) (lf 1504262753983479822)) (lf 17248755897)) (node (node (lf 11476885643) (lf 1144052852743716988) (lf 11476885643) (lf 11476885643)) (node (lf 105015240155307) (lf 140747018821646) (lf 105015240155307) (lf 105015240155307)) (node (lf 51133398278171) (lf 999920074293477408) (lf 51133398278171) (lf 51133398278171)) (lf 3244303)) (node (node (lf 84022336846697872777953286) (lf 1144009971319881774) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1531963) (lf 1022424878693253158) (lf 1531963) (lf 1531963)) (node (lf 1892455) (lf 140750240579644) (lf 1892455) (lf 1892455)) (lf 3539279)) (node (node (lf 18144022421519) (lf 981886979388424246) (lf 18144022421519) (lf 18144022421519)) (node (lf 1630279) (lf 1153003977374351372) (lf 1630279) (lf 1630279)) (lf 2089199) (lf 86870478929950))) (node (node (node (lf 303109) (lf 1144016568994218042) (lf 303109) (lf 303109)) (node (lf 3825541157) (lf 9298185951520720978006) (lf 3825541157) (lf 3825541157)) (node (lf 14430134467) (lf 1153030366324899862) (lf 14430134467) (lf 14430134467)) (lf 2072701)) (node (node (lf 43433863667727) (lf 9371756724247253647390) (lf 43433863667727) (lf 43433863667727)) (node (lf 1369121227842846736) (lf 17181728788) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 9224362949183415074970) (lf 999902482509824038) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3490079)) (node (node (lf 3825410069) (lf 1144009971320078382) (lf 3825410069) (lf 3825410069)) (node (lf 4094124085) (lf 140754334122032) (lf 4094124085) (lf 4094124085)) (node (lf 13282128667113555558440) (lf 140750777466950) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3408225)) (node (node (lf 122606218076311) (lf 1026938369496236086) (lf 122606218076311) (lf 122606218076311)) (node (lf 5973286981) (lf 855768601125404686) (lf 5973286981) (lf 5973286981)) (lf 130857454665904) (lf 918829990421299246))) (node (node (node (lf 335889) (lf 138547391594574) (lf 335889) (lf 335889)) (node (lf 3959808043) (lf 1022399588180606988) (lf 3959808043) (lf 3959808043)) (node (lf 47834326425623) (lf 1153024869035114522) (lf 47834326425623) (lf 47834326425623)) (lf 141304358887647)) (node (node (lf 3288604689) (lf 9297996769550045495326) (lf 3288604689) (lf 3288604689)) (node (lf 12550824099) (lf 1044959918455324698) (lf 12550824099) (lf 12550824099)) (node (lf 140202699612319) (lf 855787295105056816) (lf 140202699612319) (lf 140202699612319)) (lf 3309873)) (node (node (lf 10404224882845061103626) (lf 837768491972378676) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 139650796044462) (lf 124807724646468) (lf 139650796044462) (lf 139650796044462)) (node (lf 1007725) (lf 122060287901784) (lf 1007725) (lf 1007725)) (lf 3285391)) (node (node (lf 270361) (lf 8486421110491804434490) (lf 270361) (lf 270361)) (node (lf 6107537483) (lf 999902480899211278) (lf 6107537483) (lf 6107537483)) (lf 2023635) (lf 98964972421172))) (node (node (node (lf 1646737) (lf 1135026961187028997) (lf 1646737) (lf 1646737)) (node (lf 12684976269) (lf 140754333827084) (lf 12684976269) (lf 12684976269)) (node (lf 9076798002144061571270) (lf 855787294031314976) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3514795)) (node (node (lf 5570256915) (lf 9371927861033094037534) (lf 5570256915) (lf 5570256915)) (node (lf 846777897163571364) (lf 140754333990944) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 811043) (lf 855787295641927736) (lf 811043) (lf 811043)) (lf 3522875)) (node (node (lf 12684845197) (lf 1144013269854961716) (lf 12684845197) (lf 12684845197)) (node (lf 13624713411) (lf 124809066971224) (lf 13624713411) (lf 13624713411)) (lf 1859755) (lf 3506557)) (node (node (lf 10773348921001831055364) (lf 9371927876426256826426) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12249052438445024641036) (lf 104464342319124) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 7986798679) (lf 1135006071070359604)))) (node (node (node (node (lf 1204359) (lf 918836587491065914) (lf 1204359) (lf 1204359)) (node (lf 127005338427555) (lf 9372081008709192351820) (lf 127005338427555) (lf 127005338427555)) (node (lf 14027432081) (lf 8117288050842128351254) (lf 14027432081) (lf 14027432081)) (lf 140753998905528)) (node (node (lf 1206973497100812292) (lf 6862972508620426952734) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 105015240155279) (lf 124805575901204) (lf 105015240155279) (lf 105015240155279)) (node (lf 104576584816600607743361050) (lf 855775199671664676) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3277077)) (node (node (lf 118208171548823) (lf 8043618181331607306286) (lf 118208171548823) (lf 118208171548823)) (node (lf 11585104750433446215706) (lf 1044959919260631078) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 108203214782563297027211302) (lf 972891881338503228) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3178841)) (node (node (lf 1288047087694561294) (lf 1144016568389681206) (lf 1288047087694561294) (lf 1288047087694561294)) (node (lf 56630687948871) (lf 1153018271025725452) (lf 56630687948871) (lf 56630687948871)) (lf 17114718383) (lf 1035914784774340638))) (node (node (node (lf 1613957) (lf 1026932874152804428) (lf 1613957) (lf 1613957)) (node (lf 7046897705) (lf 9372081014206750490710) (lf 7046897705) (lf 7046897705)) (node (lf 14832836819) (lf 999920073622388758) (lf 14832836819) (lf 14832836819)) (lf 14020088513050675216444)) (node (node (lf 96217938911371) (lf 963857187447685150) (lf 96217938911371) (lf 96217938911371)) (node (lf 11879702673) (lf 1022408384944848918) (lf 11879702673) (lf 11879702673)) (node (lf 8389369947) (lf 140750240399398) (lf 8389369947) (lf 8389369947)) (lf 3260709)) (node (node (lf 10805780631) (lf 9298140893534214635566) (lf 10805780631) (lf 10805780631)) (node (lf 12685107381) (lf 1044959920468590648) (lf 12685107381) (lf 12685107381)) (node (lf 15638257893) (lf 17181573310) (lf 15638257893) (lf 15638257893)) (lf 3514795)) (node (node (lf 105014031999119) (lf 1026940568519524406) (lf 105014031999119) (lf 105014031999119)) (node (lf 14027399367) (lf 855771899660337166) (lf 14027399367) (lf 14027399367)) (lf 958563) (lf 963865986695086126))) (node (node (node (lf 79791760605869320014184452) (lf 1026938371845161046) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1400995) (lf 1022408384273760268) (lf 1400995) (lf 1400995)) (node (lf 12618104419557713690646) (lf 140752387784730) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 9408965512754617893054)) (node (node (lf 14026940559) (lf 8043699237328807100446) (lf 14026940559) (lf 14026940559)) (node (lf 31339638579221) (lf 1022408385615937568) (lf 31339638579221) (lf 31339638579221)) (node (lf 1144036915530088606) (lf 972881984928546864) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3522869)) (node (node (lf 12550660251) (lf 8486340042399976734772) (lf 12550660251) (lf 12550660251)) (node (lf 1144019321196232862) (lf 17181728958) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1007727) (lf 127558248693864) (lf 1007727) (lf 1007727)) (lf 3424627)) (node (node (lf 88521290481808) (lf 1026922976333381690) (lf 88521290481808) (lf 88521290481808)) (node (lf 6107521035) (lf 122058542530574) (lf 6107521035) (lf 6107521035)) (lf 2056371) (lf 918833288956182580))) (node (node (node (lf 7379454317793767374980) (lf 1144034161180262490) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12684927117) (lf 1022407284896333838) (lf 12684927117) (lf 12684927117)) (node (lf 9076798002144061472918) (lf 882809991307231264) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3211529)) (node (node (lf 12013756563) (lf 9372080983420424912926) (lf 12013756563) (lf 12013756563)) (node (lf 103366442524836) (lf 1022420480512458788) (lf 103366442524836) (lf 103366442524836)) (node (lf 1859747) (lf 122058542874680) (lf 1859747) (lf 1859747)) (lf 3522881)) (node (node (lf 14832377997) (lf 8412697181293080428596) (lf 14832377997) (lf 14832377997)) (node (lf 8338874188302428700867) (lf 17181728976) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1126030763894587562) (lf 3408255)) (node (node (lf 12148056227) (lf 9298194943326812946490) (lf 12148056227) (lf 12148056227)) (node (lf 121510062301387) (lf 104466221596692) (lf 121510062301387) (lf 121510062301387)) (lf 2023655) (lf 102263507337270)))) (node (node (node (node (lf 1335435) (lf 981886982408585274) (lf 1335435) (lf 1335435)) (node (lf 1035923583082487942) (lf 1135026961187029070) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5839151171) (lf 1153012774138593302) (lf 5839151171) (lf 5839151171)) (lf 1024123)) (node (node (lf 13758472331) (lf 810734797969588254) (lf 13758472331) (lf 13758472331)) (node (lf 105015105872015) (lf 124807186710548) (lf 105015105872015) (lf 105015105872015)) (node (lf 122610379350171) (lf 1153024869706203172) (lf 122610379350171) (lf 122610379350171)) (lf 3211543)) (node (node (lf 963857191877664902) (lf 9371783754641110941742) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 105015911276699) (lf 1022420481317765168) (lf 105015911276699) (lf 105015911276699)) (node (lf 9076870068535266394310) (lf 999917877149237308) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3359067)) (node (node (lf 122606352326811) (lf 1026932871938015286) (lf 122606352326811) (lf 122606352326811)) (node (lf 1035937878814244998) (lf 1153030365653811212) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 17248936113) (lf 1144001175697211422))) (node (node (node (lf 319495) (lf 1135019265344110668) (lf 319495) (lf 319495)) (node (lf 15637749927) (lf 9298194960918998990938) (lf 15637749927) (lf 15637749927)) (node (lf 120960776290500) (lf 855771900465643546) (lf 120960776290500) (lf 120960776290500)) (lf 140754468946108)) (node (node (lf 783713206245908614) (lf 1134993975837900830) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 3691421747) (lf 124808529625110) (lf 3691421747) (lf 3691421747)) (node (lf 16980353243) (lf 122059750686758) (lf 16980353243) (lf 16980353243)) (lf 3227943)) (node (node (lf 14563942553) (lf 9372080992216517935150) (lf 14563942553) (lf 14563942553)) (node (lf 16980091061) (lf 1022424880169648188) (lf 16980091061) (lf 16980091061)) (node (lf 15638241481) (lf 17181687998) (lf 15638241481) (lf 15638241481)) (lf 3408231)) (node (node (lf 7010483411371519295630) (lf 1135032458745249846) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 14564270277) (lf 8560009904213916385294) (lf 14564270277) (lf 14564270277)) (lf 974931) (lf 1026916381478387758))) (node (node (node (lf 1384583) (lf 1135024762902249558) (lf 1384583) (lf 1384583)) (node (lf 12550791339) (lf 124807321583628) (lf 12550791339) (lf 12550791339)) (node (lf 135804653084887) (lf 855780696961450016) (lf 135804653084887) (lf 135804653084887)) (lf 2105597)) (node (node (lf 11879587985) (lf 981871586225799198) (lf 11879587985) (lf 11879587985)) (node (lf 64325255864341) (lf 124807321747488) (lf 64325255864341) (lf 64325255864341)) (node (lf 23623073880) (lf 1153029268558086192) (lf 23623073880) (lf 23623073880)) (lf 3522871)) (node (node (lf 12550627467) (lf 7896125296833490157620) (lf 12550627467) (lf 12550627467)) (node (lf 3825606689) (lf 124809469526084) (lf 3825606689) (lf 3825606689)) (node (lf 811051) (lf 1153049062720471132) (lf 811051) (lf 811051)) (lf 3449251)) (node (node (lf 11476967587) (lf 8043744288718243676218) (lf 11476967587) (lf 11476967587)) (node (lf 14698504387) (lf 122059750490126) (lf 14698504387) (lf 14698504387)) (lf 1126035161941164210) (lf 963869285229969460))) (node (node (node (lf 1812062219) (lf 1135032459483644004) (lf 1812062219) (lf 1812062219)) (node (lf 103365502861452) (lf 1022424877082640398) (lf 103365502861452) (lf 103365502861452)) (node (lf 5973401625) (lf 990896382364319776) (lf 5973401625) (lf 5973401625)) (lf 3326217)) (node (node (lf 1243006692703223812) (lf 8043591159733843034158) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 11437512780695877238806) (lf 124808529739812) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 107598678076773038304280644) (lf 1153030368606601272) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3342663)) (node (node (lf 120957017735308) (lf 9298185932829023305780) (lf 120957017735308) (lf 120957017735308)) (node (lf 11953940559313576148996) (lf 127558584352872) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1957999) (lf 3539327)) (node (node (lf 15369314469) (lf 1135019264605536332) (lf 15369314469) (lf 15369314469)) (node (lf 121510062301325) (lf 17181573140) (lf 121510062301325) (lf 121510062301325)) (lf 16577781975) (lf 8926117942))))))
set_option maxRecDepth 524288 in
private def p25787 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2cba5bdc62b096e219c20b84bb14152b4e24586169563120c2698b8490cf21a4433807694df370433b41f383e614e46e18a6f15622cbc1598271160a08946dc8b1a9563089c1168b1b160a0bb46f34a6f83e618442a38dc314de2ac457781791d0d2ac659780cf16f604d42b385b11d0e2ac40168b7b0baa110c01b83fb071a0db45b6817300820eac569805701d619ee33d80ff0e9e1a5a743c5d5088129be0f986b58b4e2de2299c2bb00ed07ce2e585670b5a16ac309824701c60f0c0a08b8904ea09c45378b05005608c474385330e8e1d8c35a81f305aa0c32743c3ad07622db45b28049006e01da742c881110601da6e1c5d30ace14f42d682710a15290e5218b590c52370a735c0d700ed290e30e8629148e172c73586170c2a14a429c8a43144217a42c084eb0c9a1dec3a887431ca2120c5174e6b96b20cb42b38e6b0b5a14a429c86111486288474281bb17093a163148a470bd21604275862b147618742ea85cb07a619343bd87510e161d0c2068e51071e11d45174e6b90fe21f42e582ad048e39ac2d380e30c260f0c7404e6b860218a4523862b1476159c2d58539148616047358e839ade0d82740c14100ed39fe1598e7d8b220aa273dc3171cde126273cc42d06e60e7273bce53095e15dc21a843304b6095c0144e7586e60db421f4e7382ae35ae19d8d6a9ce30b4416783d89cdf1bbc37c87289b43138c6d0871e9cdb18ac25f863c9af3189c6bc4e6b8c46192a734c0df03ad1c463af87109ccf1cdc3864e658282091c07180769cc71be43774e618dba397e3a887429cbb1dcc37286210c8e17041894df99b4e1d926d8c6251bf135c631281491ae20c542b08db09cb710742484e598c4a052424a47038e06395e3b4872e8a2f13ac28b4e5581aa02ea729c56d0bb212ba728c3970a25393e39a8e109c2b0e0c0144deb878201da6b4c3db084e12f4257474d8c5a1d341948d69059e0b4470a46a98ec21aa26b3cdeb00ad1d36316857504c609946b346e38e561b8a2b1c74d0ac539362c786529c9716441524e498bfa194a723c61f0bd61922709c62d0bba0b3c1688e13096119ae33587669c0b188c1e7857d1c0939162f086738ce61d9431a4e4384be15da720c5dd088138fe12c833b1c7b029c13e4e3b8eea1c7a708c623092a124c2ac8e109c7318843254e37839a138a71ac5870c9538ce3b387690de938c62f686488e6b187c3b987770ce619ac3b287211c6119be33787349c63125424985510b7218ca717c0f1024138b6214842b005111de31681651c1911c623b85cf08e138ae2c48dae9c5318843198e278d96389631085e90b02191a711c23f0472142a3a5c4f309ee086a2e1c71f0e9612442e185629c4319cc3a585628e4f19bc3934e1f8afa12e470ec6211c3218cc70dc7650ce61c7c3b98d909c330f4c2c386210b6a16e43228d9f0921385e3b487209c2b0f84709c3df00510f661ee83d90051367e6cf872086eb02441ba80f9005137fe6ff87789c2316fc3224e0f89ea13dc0144e0d885a13342584e0b8bd61912704c76d0e0b1d443824e07884a11d2702c7770cd61c843b986730eca12e431985b90921380e2788dd09be3029c13d46cb9be61dca338c6710d9519b6310864d0ef219b436d87770cd61b9c12782c31be20c4c700c35905f537fe3af87409bfb093c1454517872e145a389c7430ea21c4a6f8c64d1be20a2a6fdc0a704fd37e616183128c8b1884322470189220fc4380871e9bef1dcc380c7750e0137d638f8df38eea1d92364c7510d9137c636487510ef537be06080bf003a01ac08d4ded8432165410e4deb8e9e19ea6f4c36d073d379e01a823903ba080a6f2c04704760a4c10c4de3885a12aa6f0c2c90645377e2e885dd08dd116622c845f0bbd37560248dd49bbb13c427a838c9bb731e41d68c829bb337442bb862b02cd375e11d823904f137561b8839c9ba7358c1d183b5076e10026e8c62d04b215da6e3c0471b8d373e023823d00ed373625285769b9709546e4c3db0aed371e10e80270741371602483bb00ed370e31683509b831d8c35a4dbb808e36ea6dec2391b7936fe09e81d69b7b011c0ee821c9b77087400980769b73011c11d821e9b6f19cc3b2863a9b6b187c37286ed0ce619bc3b28727092612542dc85510c7536ce05781949b63171c24b4daf8c4217b43264dad878a01da6d5c54d0c7636a63b286730dca1d4c189855f0b9115362a685530b920c4c3ab875f0dd1369e3ba86e49b4b188416185ed063636043234da39b1a137a6d0c7750e59367e33587769b3b0f341f84d659aca12c26cdc30306c5366616482f49aef189c6bb4d978c4e0d0c6bb4d9589e214226c9c62b07b612ba6c8c6210b0e0f4c32285bf09211bde33886f69b1f0efc3094d8d9ada1cb20c9c10d0325190631386409b1718e42a983129b1308046c3c4f1071614326c2c62d04b20ca26c1c6211b0535f63108d7d0ce61d946ba86e70cd61ddc6c1c6490c9616d42a586349aeb0c542dd8d749b031ddc6bfc7690dcd35f631086e50ee60c542e086489af70b041894d79898e18f26bbc4c70c8135d618b85530c6935ce310871f0e4219cc33587650eee18cc2a586449ae3188c0a483169adf1bcc6b6c7750ee535ae12c83269ad312bc2ee83289acf12bc6b2c433086a00a26b1c371074935861e683970819) (q (ReplayFast.packedGroup 6 0x19c10c8cb90db62cec67c4d6f9ade0d8a67cc64300ca0b54033830d069e178c19a885d060633e259dc06505aa019c1868b3a9af71aa40a74b3b866a178c42e8303067633d242ec809101615e464a46db80b2019c0098219197200dc386806500c607cc36d885d0bea393443881ab03ad217603282d500ce0c3402c80130432204c3e588810dcb222415f830309d216142f8820f10ba0bec29486df0a2a1be43a246db80b2019c00982191972019416a830d0ae607cc53786db10260d3c3e58b3b11111b6e2fa8e4d10e20d343cc81b500b201a400a83a100ca0b54033830d0db61e9c3e187b70f660c0c1cb8cfe8db70cd42f1861f00661b6c31b84b302fd1b6e3b286db0eea202c41286e5163518de30f86368db71dac3b2875f0eea1b6c3728cbb0fee17c41078c0c9977093c6bd4cb98a7217dc427426984d215da654c205055a0a2a652c5390b1a16b2651c6351be63972385c7510e15326e0e683628ce719cc3724c998ee21bdc1b04c958c3e389c31a45738dce15ca609c2d30bbd2cee1078303194529be0198035167521f601a874185920ce417a46e7806600d4363c2b304aa09ea2b9c5730a7222143e385850a5200dc386887d09d2203c2f8820f0a2a1cfc3a087430ed21d7c3a886e70d8e1b7460687ef14de1f1c0198035055a0a2c126824f04fe0cdc4144c0d857e0c0c17d4b878ad616c2581c5dd088529be019803504f60a041268259065a29bc41445738ae600d45818573006e1c3443e8b6309fa2e1a5c4c225162d2b1e02b8ac701352e1619d88289677096459d48718b1e195242ec035006e325465484fd1949213e2c685208f3313447264573806e1c3443e806500c6004402c81f30ae6223c2fa8e4d0b1e184c32a847b109e1e640eb81cd101e0464438810d090621725becda70de521c601a80371836304c27e8c0c909f13a402c8013002a00d401b806700d2133c268834b10e22174427839d0f8e0864407841d0b16147c4428397041e1c4c64c84fd197115ce2b9884e96f313a401a80371936145427e8cba8e3f109c26084448c9b1c7c3ba872d09bd15ce32685910ae616aa326c5870c42203c2f6864d0eee1da437387c7006600d42b985ab0ad609fc5bc832d10522c6e1278db08ae7018c034857308311c362788b1a8c971d043af87088ae7213c2c38573079615d42b4856d0c962214712877b0eee1d443b4870b0dce103c054870c963714f4284470d8e1a1f1c58d882916f300cc01a8b3b867609fa58dc033006a093c13f832d14df36c4407470d80ca018c03380691b760acc15346b5839a324a325c5870c4214e42fb851f071e103438687370efa192a2b9c033006e131420341f396f207cc01980350d6a15cc2d3827a88df120c237473d8ea21cf22e1cdb70b8525fe2c085128cf31d7433c805683e707cc5bc476380ae29bc0f647558e761d7c3b5421b8526086a38bc7170d3b1d8434e461d827a25fa2b3c7690eaa1722299c4b71c3907ce0f985330d6a14a45be85670bc215e4274861d0baa110c2208379096613fc39d875f0ed618ca33dc67b00ad1a4e3b1869295df015c04b8ac78d0619da2b3c5a70c22159c0708b3b158e2cba2b3c6110b4e152459d8b2f0ace01dc09f8ac786be2bba2b3c567008615cc02382a7008a2cec5978ac715222c6c17c82870f512ac607481108a6714cc2e586170c5618a45584b6d827604625acc5e90be227125a4c2c1058625225a0c2fd0ef22c2e3af86da8a671ad43088b0b0a7215245be8b850a6601745a08b4916b20a7c5b64b858ace2c2c2d880d700b61ad430885390a922df45b6cb590c5215cc2b3862d16820d44153821d004e0e7c5c2862b0c5217542e581bb08ea134a299c5730ace01dc6e78043054e14ca5b2c5e50eaf1d7c3ab85c88da71da4369468b8ec21a2a5a4c6290ae6159c31682a7054a0d440de8b84968318a43168b40961718a43168b0a96830d3c5ac45338c5218b41a788870f9214cc4084b0d9cbe1baa389c5ef08a61c4c28946838ec61a0a585cb59160b0acc1a74a43827e25fe06f80768d6b07cc5be85d30b96159c2d685ab0c2a290c12380e312fe2c1403b8dcf0092148435a888692ff25fc582c035006e2e2458284fd16c925fe07185cb0c2a091c1568a4300ee373c2b385d30b96148402485e10af21854180861d0c5a1ad4413833106c238cc31a46b597122c6c2888b6c8a67083c58641f396fa174c2e5856703e625fc299853d0b5a16ac28486150a16091c071803700ee373c35a862d169a0cd419882010fa91ad62b385d30b961484024862d110e20ac35a832f04021fc235acb49161614445a0453396fa159c35a85331b73091c2a485ac96fb172c2b385470b5621fe1e186128a6725fc0f985730ace14cc2d88b7d10fa21fc03b80dd04f92df63168b4d165e0cc41ae882310422bbc07080768a6725fc0f9862d16fa2d341988823104214ca5bec97f10fa21fc29946b583e6172c30a8b4d16760d6435a8b2e93e7028c13e497f83e6172c3168a43169a25fc30b8b3b027e0d6c577497f8a7a0c2c5be89f3065e25fa5bec30b0a7a2dee19a833112a9290e2e58613028218520f9c5cb03e6185c6dc8a43027e2bba521cdb90b9607cc30a85470a92370c5218aef16f22dec0bc8b7c9b73172c0f98615167636e45bc4e89872e212a6dcc5a706be) (ReplayFast.packedGroup 6 0x13ac28a4115822a1faa3aec62b0f851d6e3128cba8eb300f4558475389d625fa3a8c6290f31086e023821a8c3b091c30e474f8c46396a3a4c13906191cee0228dee8e73188471847378786106218bc625062d13fe27484fe8a2713ac28941ef805e07ba0f8c02f03e107b601781ec86fb00c41be437f80620dfa04bc02b012d02660158098813700ac04d4113807a044a088c03d0221043e01e810e820300b408040b1807602c2059c03b0165084e01f8212842300fc1084105805a0412081c02d020503fe01680fe873301041cc46498c42192237dc7690e7119f63ba867c8ccb1d3c33246f98e9e1bea360c74f0d811ade3a786b68d0f1d3c34346638eba198a35fc75d0d7d1a863ae86a08d2b1d7434a46df8df21b7a36bc6f90dad1ac637c86b08e2b1cdc38a46af8e6e1aba2b1c7510ac51b563af86d48dfb1d7c39d46f18de21bf238ec6f10e391bfe37886fe8e571cac3a446cf8e561b3a361c72b0d851ae639586b88cc31d8433046bb8ec21aea2e4c75b0b9119fe3ac85c88cfb1d4c2e440578cfe015a33bc67d00ad19d633b80568cd319d402b400f8cd2003a332c665001d199e333800e8cc7198c00746ef8dde1be43bf86449ca7052418a85c70c420c5c2b085c10ab61914390c7770ed21c8424c4e358c4238d2189c62506250c6e312831a862b189418a43198c4a0c62319c61f0c6518ee30f863a8c73187c31c44958c46125224cc6230931124631184908927188c24944978c46125a280c4e90a01140e27485028a0b13a42824ca38092328a64fc043193d2db60228b6c8b8718a42e148718c5221c2427c0431ca9189e279884e83e7189c0f94e4d809239e26b5c62d1ad539263168e729c8b095473f4e2f8c523932711c6291c9137b60238dec9c1b13c47114de9809237a26f9c0451c5d378e2c38e0a9bc318ac7064ddd8c56378a6e1c62d1bc108660238218843b011c10e4221808e08821d0c04907410e9602483a4873f01241cf439d80920e721d1c0490745358e0248d628cab18a432a46538c52194a32bc6290cad087e023821e895b18ac25644ab8c5612aa195c62d065512c631584b0895318ac25444af8c5612ba0f4c4f703d10dde27a8376817b010c05e40c180860302293c4f30a4d046e022811a823b011408e4121808a048208fc045023d02fe02180be8173010c05c40bb808602ea08cc0450231142e278850a8a4b13cc292452389e6148a290c4f30a41147e279851e840700d4101438d806e0e32191c62d06450c963168324864f18b419343298c5a0ca2286c4f10a1918fe313863e8c7b189c31e4cb7808632da59dc61f167535a63158d688f7700d43dd4dbb8c56394a3a5c0470e9536de01b8ddc8cc319840074dab8172022c6c7c08d0aed03f602b80fd0d2619da683c5df01f6341a689c56f04ca098c2ef8431885e10c40144d078ade15b40498e0e99f331d467a835f19a932e66898511195914562c08514996f035c64f4cb384aa035c06e82a71b7a09ea651c371073d327e04680ba992f010c02382a696f313c4285861504861f3a5abc53d0c252cee3118621148120164028b19809211c2586c4f70ade080c13d4889879a103a43ecd0706be324a435c5e90bd628ca284cd8f0a1121762fc84830c2d202e12c833b02d209f2404c48308e120162fc847108e60dcc1cf47eb88621faa3ffc13b0272185a3f5c48708e91f7e2e887cf8c2618540a0830c8f87109c2ef47bb80be006410147a78912184a339c61f0ce51e1627585850be21e123b9c24f0ee51d9e72b87668f0b083c28a47738b121d0e30f8ca28db717842bc86358c3e18d2323c4f31971170e2fa887080b31b9c02c4573993e2fe416e8cf480b315cc01b870d03e6191c5378b5700b2019c3a585cd09e60d3c1a68e4d0f3206ac0da84cf0b861efc4048879041e2c622e1c80500b2019c3a584f30c3e178458c85c30f4e1eac3e187b710161eea2e1c61f0b86083c412886b0ffe2162323c573006e1c340f986db0f0a1d0c32180590026019c10c834f197232dc32387bf0f561f0c2bc85e106623252323c6470662209410787f68c8f162430f87df0bda083c32388790ee615e472247438f0a00dc38680590026019c10c8cb900b2019c00982190e861efc3e187a50af21784440832d19291d0e3a1887d0fd51d0e2c485e91c4a1dec3a887430f9e2204196885c8f9f1f9c3e7820f16f1220601a8d9890bb38943bd87510e8617a42c487df041e2de465883390fcd1f7e40485e110b91e163c2805900ce004c10c8cb9006e1c3444085f51c9a21c41a68799036a133c0d5861f100a1f7c3df87a70f561f0c3dd87b70bc2202e16185f1083a12dc6d547df900a016403480150742019c00982190c3e170c3ef8879104a21ac42c85e10fff0b0c20e84b70be636aa3efc805041e1ffc3ef480580660cb40be47ff867a32c23efc7df0fb60e5c65e45c38c3e202440588050ffe1fdc2bc85e10b0a0f4c198824f096e170a440c05900ce004c10c8035006e204c3e5888111120d3c41684e90b0a17c41078cb3192e0cc412784fd1b622c3428a478580ca018c3c28b3b0bea21c41a481d68f0b2cec2fa8871006a1e143a087a48f0b01640338013043232e401a8cf90e821fac1078c5d069207343c24cf9806a1d043e74b3b806a1d043f946db8ae600dc38680590026))) (q (q (ReplayFast.packedGroup 6 0x3164175c2eb05d23ec2366c6950d991af60248bef006a3e0c63e805300a22b7c570843906da177c08281e10d2e00a43438079012d07661bd8c59048a3e0c63e8adf15c2076463b84390a0e177c22dc1e1040507661bd8c59048a3e7401a8dc517de31ec06b8bb703b2080c03d8f8318fa014c02883a7012e1a1434a80ff01d2304423285370745076603d837b18b23e0c63e805100aa0e9c56f8ae1004e07640ee81e118b6177c143843708b631fc1d083e90a1e1af27d8cc6f06b2319a35cc48307410dee1bd8bee8d13014c028805503da1ae434c86891f5f0404004809686f73edc7d88f9d1f723ea41bd8c79075231dc6f58045008630445db80e91f5701ec7d54fa980a60144005800d1f510dee7d88fb71f3a01247dc8deb18ee3e0c63e805306f61a5c7d7437b80a2015434386b701360dec0f74fb980a6015411f824b18b6319c0ed82dd020a3e3c0f64fb780a6014402a83a71906376c1d88c7706da2fbc7db8685012e026c004800b07ca03fc1c6869709f21adc0f74fb79f0631f45f78f9d00a61a5407f80e701d23044232811c9f633ec46418ddb076231ec63b80d7176e01ec7c18c7d074e3eac5f780e91822119475e4fb589060e8a7d8cfb100f63ece5db80d718f53ec67c18c7d00a601445f780970d0a1a547d7c10505ba18446334fad8d0a025a7d5c05300a22fbc7d4c0971f4f3d1407f4f9386da3e4c1c64fa583b607ba7d1c0eb01fd3e860288055050e01ec35ec21301321a0c35e4f9f88d20e727cec48b18fa3e0e63d83b31f06320a7cdcbef05ba3e427ccc7591f2f1a7c7cac69301fd3e4e29a839e9f23014c02a81f11f1e0412359c6bb0d653e3e35c86989f1b1a0c3464f8b97de014c02883e507fa2e4403d80ff1e8a02627c4c1011e9a04427c3c06b08313e1616680289f07168c6424f818c1632127bfc0ed02a2044435086aa9efb01f404b81510d521a027bdc08301a202ea2dec5bd0b8a3de63228f779b020c4a7bac2591b0a0cec16482cf1ee709f413f8f718482080a7b7c2bf06060b8a788c4b71e213db606f8dbe9bd700dc6f54f6b9c5a110a7b4c75509fd3d9e2e083129ecb03b40874431886211ca7b1c5e91c4a37fc3a94f618ba217742394f5f81f600a265dc3b519753d760ed81ec9eb7178c4bb4e298bc238a27acc4c508813d5e01b803308053b960e68edb9dca38e2192c3291db60c927aac259064d3d4e09b811e9ea3034c05f4f4f82023d36349869e9e9716243224f4983222eda7a3c6b10e1d115608684549e8b1a1c34b4f4385820cbc18a4f3f9ace3cfa38bc71709013d0608685f31e6d3cfe38d84809e7b15f431c4f3b81e2046a79cc5bf0ab2124279bc303057e0bf279ac25906760c8a799c77d0ede3cc671c86490a9616d43194f2f82923cba0c9c1cd03253cbe19887749e5b1ca43938e630efa38e4324855b0b820c6a795c3330eb53ca62c48e389e4f095413e4f258196026a789c20105e93b7619c82c91dba3c4a791c3391b853c4e19c8f129b370cd46cd441387a6162c2094f218e5a38da78fc6331e3b1b2c3244d139a260ca22aec55d09213c6e04180289e3317dc2934f178402142a3c2cdff0f09398673082fa9e2b13ac2f887569e270b241924f118e6a1922787c5e30c6d3c3633e87649e1702bc2c588889e1315d413e4f0787a602bc2c5840e9e0b0b0c18a4f038276047a780c6d70b913bfe11e821e9dfb058c1a84efb884a110277cc0a7030d3bde212848308813bd616482f09dbf3b7c3b74d8586763612779c1f704ae37ea778c13702313bbe100850c9ddb058c3a64eeb87b63b22774c4b31dcf0d0c3204ee59dbe1df26c6c6491b1a1382771c3db098612ba770c2c90bbd3b7e33784e29dbb0ca476dc25f06a93b66393877d0c913b5e2bc85e10c653b5604580c09da709646e14ed184c63b3e1328e2c9d9b36ac1c5860b088d3b2e0fb82789d7f17dc75f4e8f87b63a3a764c0a7080935ce6b984910aa2156431986cb0c893b1e309851f08f60e3c2294ebf8a6e3afa762c72709253afe28f85250b2a383475f82189d87109c21f4ec18d9618d275fc1dd0a153af61b6839c9d7712ec73d8e579cae1dba70ac2cb1c2a111275cc6351d6f37e418a4eb5884a177a759c23f04313ac63b786329d5f385c2484ead86fa1bc402b4c8d991a321c2268c1c8a13150c2844eab8ace1dda33fc7270cfd02e604480b89d5303c4753c13902313a9624684d49d470ce41944ea1848e0c3274fc2a90556097410e4e9d84be0c8a74dc6ef1ca53a6604480c090fb21f4676484f8112213a74bc08901753a562fa86529d2711ec30d44bd87b612f42544e91896a0f3c3a74e8f897a3a3621384a89ca312d47284e8b89e239fe12a85769cf712ec73cc57d0c6539de6fa86369cab15f425c8e551ce737d43194e5d81ae02fa72dc70b0e49395e33784de8993132431e4e55883a12e4728c3cf092138c60e684e09bdf0f4c2484dd381e204626d5c38b1b29362e2be84bb1c5135d62bc863a9acb093c18d47098e121c442294d6181aa02fa65dc36d074132ce3308668958f00ac5634b0d8c5639da558c6251cf51c06311870092ff187c6c547eb808636aa3e1c2b119651e662788b0c8e2713ac389454f8c5635922a6c54f0a991dd630f8d748a1313c428447698bde39423b0c0491ba51d7e2c18d608a2b) (ReplayFast.packedGroup 6 0x177c1678028a0b70654357877ca0b30284049c25b012536961278da4a0af12bc0cf84a8a0ab1cb46b68de2a0a70544828c6a90d213e5e0748f968dc7049435e4463860e1b8c08740f981f2118a827c07b018a0262826c1db04213e560d281d69ed706e47bd46a7876e0e721ffc3ff1fbd09b606b80ba802f09b42bb4011803a005c00880231ed50e6635383988e3312047ca8718a0973654101504980f6025a823c07d013141161258076a0871304820c427095d40fe09f80d303ad3a967528150a00304fc0eb46e38dc61a927cbc1251f2e400281ec23d061940ee0cf81d6a07304fc070818903ad40de29e85aca06b03d408d50338c12177a818c60301e940be0a08dce8b8719742e1502d87720e72815cf7b068a2caa814c42709551e7e3d1879f00ed039602080e4a04f0ba42ef501b835e406a812c06b00da0b9c18650238786038420c502186de0e3280fc5f90bee0e8280ec2e904053e8e0968fa2a037118480c467b805a19ea05cc1b10171406609d8f3a9d070cbc3ad433f8bda0c0c741864485370cfc320429185220a6c2bb5017835e3cea80ac44d0221404e07582dd020107c611281db03e1404621284830885403e2038418a01b022c14880bc9d7b0ed475e4dad81c636b2598c07f01612c7e8068b1f06be2cc2806c35b06ba2c72805c0891c1d401e2b7900695eb073445042d985b22bd459882e1153940260638a82a00f09fc54f827ca00b0b6c0978100a00303a40874b89a0022e2458050038d2e03fa7b8c035006609fa57bc07d012d2a7e27884f71ee10b6657b8a9f05b22a5a57bc2db05ba2bda800c23104562bc23b1c1db0ec53ffe0658a649f5f19e433a86850d263eba595c08301792c1e5838b2b044e2c5a583c23504562c1a7f6c3b91fd93ff627884f71d253fee6d386d09ff313f45714ff7824e04427fac041007a2af27f9c5cd0bb213cc27a839f08e93fc627884f7048a080a249c41d09253fbe15d85b09b6f13246db4fed89e613d422e83a09fd735fc1894fe987f63f9e1de838c9fcb2c0455682dd166d3f8e57a84fd16653f866f382a49fbf037420c4fdd8a8e16aa749c2430405371e56d8ad505ba2a526e2caed16720d7c5964a91856616b228ec24b0619146e0b0815d005101c601e8bad15222a34020803f17ba2f14038851b0a3a184c30a84651b89119e0f282d280e300fc5e2804117ba2a445468071043a008c0f284671b8e0472038c04117ba01d40388e9317c611941d0802502393a4e01f8bc5047a08fc749446d8df21c6a233c46708da177a7edcbc706be2f2a6e3c07300e2371a7ecc23d0439098e167826306453ace2938eb30a3d1cae30285de8d330364202454f8b4215da298c5310e561a62258c5dd096109962ba826304ca153a7ebc41d09313f562c685390b553f4e0da84d89fa317ac20e8d729d833b043224fcf883a3f3a6b9c4b71ae51da627587689f9f12dc7e6c6331bea37ba7e5c1cd1f93043460c4e138272047a258c4b107c2384a7e3c66b0c693f16251874c9f870f342064f8584ae096c7c2463f8cb618fa7e0c6450ab60c4a780cf6f057e3c027dfc5cf0852184c7dec3c107193eee1cb8de30ef63ee6385840c9f6f12dc6f78fb58e4e1dbc31c4713872e1c4a5becb7d06c13ece1c5870c9f63077410c4ecf8bba316476783289f570f6c1ef838c9f53080413c4fa1827e3e7607081d69f370b341784f91850209f40fb825b00513e2e21384c108813e0e2e786189f03178c19986349dd7058c6b44d5f8a22357a771c42d1dc5376e30385de83db0b740f64dc58272182463cc11d01eb03d407985de98ef03a40804c5b85960c3262cc2cf04c60ca21bdc3a906d203fc1bd837c842714441094adf819600ac01e80e90cf51bfe2ba84048d4f1bfc35346778cee1b3c157400d821e0034108487f84921852346c68d0d06025a35dc42709820564255459589863baa295c3bb074514662e7844087d315a4202437b8de21a6a175c6f306c508561e2887e81cb0eb433c40558aea09e2029c0e518be014c0718c7a80a7039462f805318ee0ec464185a718f5014e63d80e518be169c6ed82eb07ca039462f83a7006e3e7402480770482316411d8c5b03b6091c63382151722320c029805100aa2fbc16e8f91020a14ac34886970d761a1c1098099050601e403d80bd176d0bae0728c5f074e00dc7ce804900ee090462c823b18b6076c1238c6706da0e3427c8f9a81cb03945c882151f063e0463e4215874e320c1d88c7b18ee03740ecc3fd083103961bd8c59006a0ab47ce83a703b2005c10a824500ee3ecc00b83a7006a3e74122807701ce009404a80a901ca0bac63c83a918ee141c7c5838c85d710ac1d38adf15c20bac1f4446381ee177a1f4c245004600941d085190a6e177c1668202842b0764073837b18b200d47c18c7d1f3a0e9c6418ddb076231ec63b82151f562eda10ac01d002e035c05e80771d7a37a42ca821508c614820ecc1d907d11af607480fe87d3376c64183b118ee0e9c75e82eb9f0631f422e8c8083b30dec62c82451f0631f456f8ae103b231e41d48c770872141c30385df03c20bac10141d99f0631f4303837b18b2076416a86bd18ee0dec62c82451f3a00d46e28c7b01ae2edc5f78f8318fa0e9c56f8ae11f6a143c28d8c5b1f62177c21b8c7f07d23ea47d04fb186f6)) (q (ReplayFast.packedGroup 6 0xb0c8888b1a930b291478b89848e07137c3819066a2931cbc26f4df99bf22c6a8a3c4e909d628ec6d48a3e9f1303a47c451459dde28f28a1c24f06253ade1988eb70c6d450658585bca27f1d54319513d856616ba89dc36d07192a462c88a90a1d3163487450938716424a89cc4c1205144de25b8f1ea26b13a42bd9130a2670e3422251318c4a16241278562a25f0efc2225087a10e44a2896cde908e9394e26090f09563394c6c08ab0944b1914712858714490a9612a859105660a92895c591054d44a62c38644a247162489150ed858643b2893c255054d44962b485aca247161c49645238b1a148a28fcebd0a450e6e29d85ff0b1a0e6c28f4da58b12369233ec38f081913be27782c50cf90f7604f83dd0809448612c827ca23f02bc5eb511da0fe3b0288dc37920cd44662c685ff0a6a147a079c0f3024144162c69104a22f15a41534f0d89d23c3476b5115808a010c0df5113812a0fc26dcc24320f236e2888c20f0dd22c2c17d4e9f80da02d474f455d8ed61d943ab8e3b0ab9443e07a8120a21b0f1420c421f847e087a885c4b321e13de62c4824f1ef144263ab87230921441e2ba82a8a20b14d42d650c587a64312881c56b04f944066b68da71f8143fe26190928eb70ccc3ad50fd85823c347c050fb8302061c0428166a1f3438c03b50f781a602ea87ac1631b0943ce12a8591056616c42d6827d0a7e3f7a878c1591bb9196e32d863c9bbb13346ee50ef806a0bd22e4c6210b9143b683f905a8b8b18946bf85c484bb36ec12e84ae9b9718ac2c88dcaa10f367c6f745bd8dd216f22e4c55f0b921d5c73185bd8ef23f022afc55f0b791d6e843875a9c8716447214e7f8b2239fa1ddc3bb08e1388627583d31c4143ae31485971b95388e2658e228b8b17142b350e98a6a16ba873c33d21c93d5e267843582b2420212ec433086a09742bb4c7f80d200dc0198063201e3d5a1a3c2c906720d1a5eacbd51852063c63f44038b52100a872c2b304aa38f2835c33d059209648358dfb03ee39c274ec1c902fd0d1e1a38e9ca1c700dc01a850ca1c30d2472446578b2e0d2c32b50df83ba09ea86ec3db0809436e0b1825f1d45436604a8182a1af1b5c3b850d58b220d526d4c5351e2d32ce0ab8354872b0e54659454d8662187c16185f30a9a36a431a50d39b4e1712868d0750bbd17162af85c5062519863308680a19f3dbc1b081eb055a09ea751c2c91d4543361a28326a1970b2485050c983d63dba863c5d10c3143162c58562a1870c0c17246c1808e0124293421184221b0435150c182c6423285bc0eb020139be4f88f1712ad1b0e27590b68ccf1b0c3334c139cde3d0a012c025004e304a12ec26104ba00a285fc3e107be41d401490bd83ee0bba85dc33d014e1bfc71e4e218b06388285cc4970ac20c5a85bc5ef0ead42d62948f1683d30b2c12b81e8a16715d413f50b1806a00cc14050af81f2059a856c35d18fd085e10b86278bfe189a855c1f704fd42a61b783e29da70cdc76950a787a61262132c26509620ca2663c8f5117e083c44d4c6799de331c1ae8c66a14b3a9c17846d39ede1b4c1b050a3868a426a369c6d30de9377e6ef8b6d08f1428612f834506553abe705841d1d5e1dda84fc24f0586083c84ec2fb05161b2436e4ca98b1a16bc65486269d97095c765509b84be370a84cc5ed1ada369c322855b1b6139367268dd5095d170636d87651b4e35b42f085791d720c5c2e0855b0c89425e2bc85e10a014256254851b095612b421a83e1005112a621983df0951424e1ed80a7080d07a60fb81e8a1230d541a7908f82ae42361648d84a117096413c50838662093c36d8df91b61416e19886350eca369c2f68db10ab63b0282cc7650ab6420a6ebc2591bad2ac60a48e390c92156c2ac85bf15613f161dd839c9a271624057905b0c891c667c08df91e5515c63168d12812315c4048413182621c62231c12908c53efe21c8fbe8e030f3c380466d8b1219b2377c5ed0ddd2df61978b7c88db0eac2364adf824e2b7a7ddc5871f75126e24d8fc48b7b15542de401b877a006a809c12f202540560959014845f04b407f42138456084a0f6c22f03d9141e1228506a0570f7482c40d181a240aa80ec24320393d761128f5c8ed3160c3b44f9f876e3e7a28ac5e90a2904562fc81148eb304943ac47538bd21d4a3a8c5fd0ea1086e11d821a9f6308e47d84071807601c2595c0d1165537a61da8de88ddf1bbc6d8409181f202440b35075859a41d2738c3d91ce2056c1944b7d96fa3a0a844c2b31e4d421e73187710c6d38be2fa8e2ea10b07540e98076a107369c189508187b6130c256507f8a96154c7bc4e81848e3a02236c12b06d211341bf846d090139761db83a2837306e472e4fa5845613f47d2500d81aa02f48068d8ea0fb17dc28f42a184c20a846c7507b81ae06cc74b45078a0e080a598c18d166141e62b58278803700dc06e83fd00ee006c1c6507781ae02f26d6c2491b59023e048808f0aed41d61658028a0e703740c3507181c61062837c0d708313fee7fd82e487db15f41e784b907d938be32e8e2e9dc318b4770506d8b2e0d2c32a506b9b0a3744834c15f02b6383a3f5c29101aa1faa833c3cd07d941962e7861685570edc1cf42a3855615ac15150638efe38e2830c4ad095e10b426d505f83f207a282ece0f06da) (ReplayFast.packedGroup 6 0x114c6f183970bf51bee25d86fa8cb312fc024804708f6120c40e8eaf096618f430586030cb236ac292882f1032048487fc3cd1f753abe26f872f0e5a385c6b690971bc6207c41786591cd91c4e25f847b1d761bee7d988188bf720bc2c98120897f17ec415865f0bf620ac030805b097e132420c45fb8df6208c02386470bf6048237dc8230af2178402d805d0092010c022859302421974241881d072e2f746178fcf103e133c3c5818f03ae321a25fc823097e20ac0238647024217ec32e85e108f63aec40c8eaf0a521bec39f87690906207237dc5790bc21bec33584ff1dae0de425984b708020f6c40f45fb8bc211ec4178e251d761ddc40c866b1dae12cc25b8483103e45dc26d44bf8bf620bc32c85930242196c2c785ab0a52160c23d8483097e207440f841d0e2517ee32f8643090639b426945938b2617ec36050d38a7241f2868c5ed1819377e2e88dde87d705646f043e787d60f9c2b1474586ba343a338c58b058617cc10785170e7e1d146bf86710dbe2c6c700ce011bf942be0b18d6aa0e307346cd505b898a061a3a1c5890e8512e625c8e78a0b338946ff8514a08b0edc1d045178bde145a710c62b0ada0f8486844a38b9e128c32946c38be24442339c09f080d0c4620e86250d860c4471043f38c4a18d43b6876521a6300218cc67306310fbe1f9855107dd38c671887649eef178482d47438e8641142dd8f76a08b19142da8742a06f1df43768fc1858617b47e04f678e4e1df43948e631a793d4e293852106e23f127a7cc27031e2f42797ce3b1ada384228bc5830a2d3c4604280289db33b6424a4e298af238a2779c5c70b72156c2a5867306253b362e385bf0b720cc4759d07f223a416431a466382ae3a8a025c6950cc6012c0804c239796308c0c78c6c8d4300fc3504eaf8b1e16aa48dc5790976246a739c58d1d65399633781cd09c9391e2d590710b591d9e27187671dad38c66b68e2a9b1b051476e4195829206526c4c3310db535ee2c486cb8d9638e269ece390c92156c7b34657899e195a600c24f218927e63bd8f2893ef03a40928f4e93e319bc71b49eb8bda43b24f1c3310ee527663b78f2e939f35ec3484957a2961cca284c58f0bea1422466c1cd1b19209e1dc83a0904b17e430c4121904a209c0908d9713ee178c8b74121919a273c6cb89f7097639ec09089eb09822762466cc0122c634f41c589f1104e04844f58d69104a0e0c28d815d02c2383c74784c1084e18ac46689571f16385422c85df13c61b6c1968ef293c7278c3b28d6d1c8e17d44fc48cd871627c46c488cd039a0cd436d876f0cde139269ec12113d631562608c29884e11ec2204c01824243fc4f54be7870643fa4ecc76f0cde109c220847b09bd264e2be84b50b7e16d47398e508243264c4fc8121139e12d46c488cd039a27642714ba3896a381479986490e4e16fc72849d98e5e1cb470b8d6d1ca216fc32449938cba04844e78827104a17d42c7850913e2264c6bc89f68a1314f481b8b570a1216ac7328614932715f46c488cd039a12d448dc5e11dbe18ca14fc08f215d048609084b722c5048648d829f1b12233426289930cb227dc766876f0cde38c423d8441084a10ac4f18121021a30dc3288c28923727e46c488cd13b238d41e985870efa3abc33789e31c62109423d8f58853f13146c48d5d053e0d4469e429f9b1223340e684c519220f9478884250bfa246c2cb89930caa0a7c61c846108810a7e14f8be7032231540b48ba31802413c682cf450dc50a7e069829f1b7e331417c8d04923727646c488cd123602bc7a88be69e23362446689e31e2230e408689929e23362446681cd1ea63242758c7351c9e3c4471c87270b6a152c75840898112059a766c4c51dae3b344f843c5878a41128bacbe9031e30ea8b8c4cf1c5d39be32f8e6c9b3f19646bc4d899b2e27dc8ba8d89139e15f46cf87651dae18cc4f885e30a7a39ba6cfd17113f2367c4f18d6d1bc627626c4c9f722e227e46cf89e322e627ac7e885e30bc2255c6c489f0a2ef109c0ac8d92a2eb12ec25b89cf13d645ce0ac8d68a2e327dc2fa865d1c5e45c42bc89f10a7a3c5c5bc51719b3e278c4128827099e27644f584b7083a3edc7e6833522df17844ab8f8513e1367e6cf91639b2e27da6cfc9d922de273c8b089f91b3e45c43b28e3b1ada36444f5842d099a12f26cfd163096e367a8b8ced71f6627c28b7d16f22c227e28b7c9d91c3e394c4f5516d896e3b5a8b5c1e705a545a63358638a2cf10942418472a2cb16e43195163896612dc6ee89eaa2c313447174d9f82b227aa3b1c4b5092a367c39c428d8476078c14682188d4308943b1400d8d421afc006515f80f602c28aec11f023217e407a515b877e00dc02180d51d01433619d8f3486570b44195467f8c463a4420e867e8d5b1994356814e9e6b097c0ab90cc9ce3096419d8dfb014e0e2c0fc8e71080d32ce79a8cb31b09454619c8ef4a12f10746f74755a12e1d5476b4f85867a3bbc8a88f13070a3e128acc0e90cf5454e19891529f530954159833d1f51455e1e78562a2ab10742a651539afe19ac6d885530c6936e615c8db89c43188c7104e438c5a390a6e4c62b1b9140760f0901ca0bb012482e5151867a3bbc100827f1e260e1404e9074a29f0f3c25a83f0a29b24c449e83971259452e3858f0aa223)))) (q (q (ReplayFast.packedGroup 6 0x2a3403980d30a37075c0d48b70833304bc04d819901ca146c7f48a828a37298428d8b5f0d3129862ec8b328d331a646cb8a608d331a640eb80370b9a17642ed85d314fe2bac0ba8d07034a2a1a575c18507fa2a0a28dc699006e15b42ec84f709ea36ec82b851b15d301740eb469989e213d40378698825f03943cc860b15d1026e3cc819901ca176453a812f15ce3fa404d8440825f2b9c2d483fd025e2b962b7827a825f2bac5738043006e17641de8fe901ae04bc121807702821102097cadb046e13cc6f48ae5075a010427884f5077a0e341f283fd14a62a548d5812f231a2b623ccc1990f322bb238dc6870e35026e1fe83bd0b4e294c56c80cd09e213d41c683e50c222a5456d812f01361a1434a810505aa3fc46e34699871a15b40708698833713dc27a80430106066a3ccc79901c9066e01485d90bb606840cd80fa95d30f04546c5d909e213d47ac838c8f331e6454685d91fd21102546c79901c204fc0eb8799006e13cc6f483bd1fd236dc0708a8d0c2204fc0c484bf008a010c0238a7314e229f47888a78951b04fc07085cd0aca15b42ec85ad03ae415c5308a859d021852530c4f30086011c5408a89150a29e42888a608f3300dc2b685d90bb613dc27a8799087a2b242028a8d00863dec04181a103363d7a3ccc4f109ea1e641c685d91eb11e660378073151a075c0d48b828333039457480e503322dc405485d909e213d43cc8441098a05dc1c6911d00de01cc7ca479989e213d41df843d16460e320ccc0e50ada17647f480e1088204fc0cc905703ad06662ec8fe908820664070813f07fa13cc6f4803716c2075c3cc8185033a067c5a9479980be13c427b8799067a080a3ccc5d90882038409f81d7008e1e643088b891e3606ac24185c309a53c6e01d8ac114d22da45558b7f018a0eb45a74f1185f23e5a3ccc5db05e6173402f87991d5f169c2d48614992b04947c44b618bb2110409f80a9006e17342ed85d31a0e29fe5b081d68333038409f83fd1fd229fc0cc81d694ff00dc2b685d9095e29fc0548045027e075c82a8b5294ff069453f4b638356170a574cae715d213c427a83bd071a0f941fe8a53209e1a1434a8fe90bb22a54220817f0dc6406c5594b6182a646925afc4f31bd12d7634b8687209d2d6e2e68618969f04948ac4b3f81c2064452f9111149d2cce09f844095a736fc56981d6964715b47644b0f81c236fa57dc4f109ea0f04571c4c507192b262ec84f109ea3abc1c64aa39b2e287a53fc46109a91a262bc85e119290ff627884f5077a0ff227fc5e10af213fa078c04501e21a22072c0e51545298643684b7110d1d2e0218f1a8d4313cc27a904481cb03945ae468989ee13d40198f10843708ec14a874a81cb2d8c2ed80e5067a0bc2072cb6316661a8457191a70d122b240758b63166604bc07281010d2e1adc8d58afb09e613dc5a7821b1eba2c3a350d1ad0d122b240758b63166604bc07281010d2e1a1c59186a1073e2982350cb2316c62ccc0ba8359167d0e7e03e80cd012d03963448ac916c62ccc8c4812f005a13c427984f709ea0b7416d8afb167e46ac1018ff104ee2c8c03a8b6114c2033457b868501ca0e7c5ad46898d1246bc57146898d12031c53f907b16bd1a265b18b33025e00b427984f706b60d7c59f8b4f164609c40b7821b15f6298458782dd03b61a243505189846e08cc5b085a716452d8e8c48b62a35f17648d740b9852e02e28dac13d1d4146ce3498fa2a36305dc22251a981d646a28d7c16d088946b65b185a916b9444609b911081fb03a407e51ab8bb609c41788a9ea35304b408051a786be2c8a8d2c1551c1d29ee06380cf14f5468e2418618a343365c4e2519f89e613dc11d821ca33b131420c46b987721ae28cdc23f04392ade55b8ac30a222af28cccd971491465e2f88585213d465603980750619464e5748aab14d22b7c56051918bb211028c7cb7507662dba8c6c0cd158d3fa627884f51fd1462e27984f71fb12bf65ad84fd15f94626307917aa30f2054445820f0f9946162f08e549ff33fe457550698ade176c8345183836a0ca28c0c1a71b7d45fe19789faa2fb0cd4198895aa2f71764221517981c216c28bbc2ed04f90ff61fe838c88cb176422243a189e613d423283a095e32bc427e8b0ea2df15f425d8638a2c7016430784429933326436d5069a0d20ca27fccff915a9452e25a8a40a27f12dc25d8a0e89ff44fc27f514985820ccc171511d80d201842e685d90bb6174c0b68d06a223068c0eb50558b9a17642ed85d303460674683500b963e2b7456d835915b12ce65a58b3906b62bb2757c3bf088139b6004822e9cd703c480548098ad616b23b4c3c31cd51c4e24186128df70cc431c44c98ebe192c3b444bf8a8e152403b447988f220ac25f847b0df6207426488190cbe01240228c3b1a9a39b4227881f1ca212d432644c988f220ac32f84c88df712fc0248045101111e625f8049008a1bec40f8713085a17e423c47138df6207c389882f097e11ec40e8e8f103212ec40d905509bd1c4e25f8e2e8df7206c25b84bf08f6137c1e98049008a1cbc3968e171ada37bc3a78d910836207441785fd08f1196625b84b9229112fe25f881a8bf7389409044b99c2e19ac72885b9097112fe25f847b0cb220ac38985b90b6a120c40e86fb09be1cc439687111ada) (q (ReplayFast.packedGroup 6 0x176409f844281ab004452980c303ad020e02b8a4f06f2176404184450022294c53280c914b22934026816d02f2294452e8b3f1f120b541708a9f14a9020e53280c914b2169c535801114a62934074805706d2013402883790bb2113c22284b302da294459f807f0dc60dec34886970d521be40a8837f09f61c02008c0830196035452780511ffe031c52580110436295c2d38a6b01ca298c288812f14a2062c073805706d2010c06185db09e62934078844d14ce0f0c74091ab14b60bcc52a82dd05f2251a097d07b14d103c61cc875881cf015c27884f3006a21e427e8a5481ab020c0658011018e292c7ff8a5f052e06e45344083810600448048b51052e2caa041c011233e031c04180e51502015c00885a7151209cc53b84fd00a2013c53c85110a5e1d1c6e08fa48107020c0b88098817b015c1bc8afd0a222bc2041c0430066020c707801104e6030c05e829701ce035457c40e78bb2176c07d40e589e613d415540d581aa00447b58aab0106015c27e80430066383c073821b01ca0b8413a8b4481cb013408086970d6e07c458a40d58022020c02180331c1e039c10d85a704e6013458b8b01155a035408086970d6e3d7206acaad04e62c041708275168d026e108810e8023033c2ec85db14f6066c5928043010600cc7078011020e026c593817101f5026e259809980ae0de4232401180ae0de42ec8ab9088a010c01980831c1e015c1bc856f02f62c7c13c813904861da4008405781ca026c06a805703360ff410940578136039402b843d01e22b240e5812d01aa0f9427884f701320684111812f14e6066433c86850d2a041437182d50cf6080c3058b8923163f920ccc235046e08c434c8b1c825f015c06a8a59046a04ba04cc0f10396039402b843d15920f9404d809914e629a47f68a628133026c0728057087a03c404c869f159215b420281cb07ca13cc0cc83a101d21b8c0c786971fee1a1c224904f1976298a1d0c0e500ae0efc3408b6907422b02340cfed157a406c56541a18136039402b843d01e2026456481cb025a00b41f28041071e19d41d6812f14e619e434286950dc619ec3058acf16fe406c0d0467b97062b1480d8ad08cf3026c0728057087a2b241f28f25025f29b43058a6a81e3026c0e580d501ca015c1df83fd0cf20e840788b67159a01047d18697164a04bc5bb467981ca0ff433d86970136035402b8b25157e2dc45bb803d1fda2d9c097c12f0136072c096802d0c1a2dd433c8ac28cf7072c3718abe8133039402b81cb01361a4c7d1843d15920f9404c86e30cf60ff456680f1157d19ee02b8a51149e406c53440998d061a4c04c467981aa13cc27b8223043a2c1a109c0d50136033c59241cb80ae072c7f68aaa83972a94553809b01aa015c54d81cb155a18441af8a9c8397039402b83fd149a00ac04d843d0082035454d80cf15920f9411a83ad0cf62a748c582131532035c538904f050e1a1434086790d16072c8af467b81aa2a6c1af809a84270eb406a80e500ae2a6c11a83fd149a026c21e8041019e2b241f281c9006e084c5388043158e05fc0938e6b1525084e0728057077e050401b8dcf15321444526843d01aa2a6c56483e50aca15bc27980a9209e0a1c15386850f8a1afc03b82130486076c54b419980ae0394279867b1bd20664565467b95023fb4543419989e637a483d8b6881ab039402b843d159215b406a84050b4e026c0e4803709e606640218de90436456c8d58b8914c241ec7358b7f16d20eb48c941998cf606645304a7381963e8c7a2904694c3039402b843d01aa3a7404d467b81ca015c21e8ac90ada035420285a9170506660cc80e500ae0efc21e8ac90ada035420285a701c6026c01b8fed203619ec5258a89150229cc1d68adf046e08ac53e902f14f119ee0cc80e500ae10f4564856d01aa10142d383e50136031c33d904f0d0a1a5437185a9158919ee7fa8a6b14c6293c1d68b4f0456467c52b419981ca015c21e8ac90ada035420285a9155d035607283fd154e026c07283fd0332402409680d502de09cc02b8aff15062b3401d8b7116ee3fb42d28b6716ea08c41d687988333026c09680d502de036c07283fd00ae0efc01b85d90bb6010c041821b1c1e039c07d813b074201dc0cc8b6704460924546867b075a2dd206ac0db04e603941fe8057077e00dc06a8a6122b63a040248045013604b42ed82f509e62d9c57f8b4315062afc170818f1f121fb41cb87dc94c3026c07283fd14c12b0e1d68d66951b074404d4a61966a0d6c5a140d581ca0ff45534057a322039457d805701aa08ac07291911fd22c4c8c58b5a8d3315bc57991771ff9035607291911fd22dd205cc0d50171015e07291911fd22dbc04d81d101362d6c07291911fd2463c34c8a7f026a2a3401680570e3a29842404a8d81ca46447f48aa6813339b404c4a7fa3160662530c449013604d40728fe916ce01042268b71157e04e480b8acd0f322a9a34cc0e50d3246423ccc0eb0cf51a6627884f5076a2b8a125c24b1bd5066e06780cb14b10666020803f162104be1af8b34813703943cc809b025e066434c919101a604fc0cd81d683432b0c1d68abc833704fc021803701a60efc03b8223159215b427981a10352066c2028de91fea16a45b48ac116fe2aac5348b29075a03345a74699813603947f4843d0332) (ReplayFast.packedGroup 6 0x160c1e9841d0e121032009c0130ed112fe00984be90ff004c71048798026421242cc0131dd914260098508906f004c738482d80263e12132c01304c90976009825c9053004c8354821802642fa40bc0132129204e0099074901f004c74047fb802641723fbc0131da11fce0098ece8963004c258449b8026126a2b8c0130ae110c600984308fdf004c70a437580260dd23f3c01314851876009861c8fc7004c586474d80261d321ecc01307b11f6e0098e2c8053004c0144077802601da3ebc0131f211f4e0b587d301b206743eb908906a91f5e0ce87cb0fa6038432e8fee8fa706740b587d30fae19742fa8dbf0c291f5e0ce816b06a236fc77a47d3802606743e984bf061604fc1788ef50ba20d4432e86168fa7067457447bf841e1efa3e5c58f21a91f1e2f08d748f7f145c6ff8de28acf13a42f282bf0acd17562ec85cf0baa443a3dbc013066e41a4164862d0dce454481984408d97154c2ad86cb0c65012e016804a8d071a0c7d847b38bba377a3d7c62318011d062f087408f5715e47bb47a58bc645223b9c0d323011d6e2b48f528e97049463b4225844a41323a3c0c716611d0e062915e8e83187c786455d8c46157238cc5e30eb515b631190c4812315b4048466d8bda19b2389c4c32125092600983c70492290a380c66b1afe0b047c0855306251b9e009908d066e057c6cc81f71c5919ce7188e7887170e2c6c381f9088a004c1c5842b1c5a0f6433946e58bd63aca35cc1491e5a396235bc4d70d1b012402285f90906381a25ec68d0d7212f421386e50d6e354a372c78d0976365c3cd46bf89b63a3a25ec68d084e12f435bc6b709b51ae6346805d00b6075c0e68c8909b610b435bc049008a120c350c5f908e91a3626c868c8d33017402d81d68d1b017402d8d9703ae354c644868d008601145ef818f18651a363c984b70f351a167488e5b0ebd1a0e6de8539152101360ed804c8d031184781454f8c0a03d208fc0d31b7d046609c8119023e11ac07a428d8b0e0f4c20640158a1a191c27981f3194a3f5400a828d1baa153a045ccb7017e02ec04585910aed0f1600983c48cf7062c088446f884a17e423745138a2619e6325840c8bcf181407c453b9b2e24fa297c5f90e25146e1d7837c89fb096c050827a880704e48ae41ad835a3aa21fec6ed1cc61c9c3b8849700d3154431c40679c76369c6b84065802601dc740887e80c7004c0718dad1509016629e850a806f004c26282f11f36177470a40158b1a105429d85aa8027016400a801300ca018c01b806700d23bbc74283fd14de005441686e70f96420c40943fd9b2e005402c888e8027005400980590fe5004e01b870d002a1b9c03280630026019c0348219061a191c1fe805910261b9474240599b2e01621fec6e71b2e00543e580598cba0162109c20f0a2d00d61608f78802b0ff400a8d7721620ab402c8f710b4a16a401a8259105100d66bb82130b1200543738013006a019c20187ef05ee086440783010c8e17b484f88848807084c1278589002a0b041978e831ef21bac2f385e90d9232a444243fd8426162400a832d06860ff412786ef101d0ff600a8b8484271b9c00a8d970f8d00ce198853e802b00d40198741006600dc77780150afa1b9c10983fd0f5620842c485e11d8217b43fb43fd802a15f419e80371dde1b9c7b883fd049a1d0c3df42138c5e00d401b832d21de0bdc2ee9162806700542be80330426278c201832d1ee2096419a87d28807084c01980150afa35ec31a42138bc2178c29740338dce1e9487187bf066a1b6c3b28d6d09fa1b9c01b85eb20221eda00ac403002a1f5c87188370af21b9c3d78589006600d438c881704b209ec19a82ad067e1fea00ac0150a9615e429786e721c61efc71c87771afe3cac5378820802b00543ed853304261f8a00ac033006a178c00a851b0eee19ac319863509660cb48598c7e802b00dc2f585e920220054034839d10b214362c690d288071b9c01a80370a1a100c3d788370bc215e433c832d066e1dcc40b467991020ff41988816880700d401b862f00660cf485890b30806016229fc24f0e8514be87187e68a371b9c7a584fd8c8a161c3d944fb841e4342232cda71ada34f21fec03521620bdc156830119310e862f6833121d90e662fb85390f9d0dee01e8b4e85c317dc29c8612852f1df439c42318bc239ea10dc5ed1e39084e019803707b6130c20342118b0e3b020f6c4e916c9072e1a585c2837312d46d08e90834312ec8b4419b883a3eda0ccc191183104be76f863881f730fc7a48c1081e301ec062868d22bd039629f90f881070ed489d404d83da3e3c80940118022015c1bc85d9010601348d88ab2809b020c02b83790bb201340b88444809b020c008804d00ae0de42ec85db01f603940788a9514ea03a40648ae715b209cc2d3919f15aa3fe456b809902f62b7417081011f1e07c2078c5d90106015c1bc91b081cb00cc27b84f50e95030e58b82f9166d020e06a80e501060314541801115ce04fc061851a81cb030c02b83790ada0f0c0729023098a403a073c05706f213f45788fe305f22ad2072c083019a004456c85a915d9020e0418a6301ca3fb453286a1076e3fca072c08314c617342ec84f309ea03943508a6481cb1ae423940d580ae0de48bd40838022294c5348083149606a406a805706f2))) (q (q (ReplayFast.packedGroup 6 0x31c2540c5cf0c29046e818811a860f0be418347598eb23d343714a7d80623ab253dcc6b18c60d6463947b385a21eca53cc5ff08e929de6028c3f031e2eba07dc0fb031a062c5d44009850e00220cccc4303322ef253ac1a71ea1025e68280968ca7194c0d5865494e714340904383870600a2538c35b05f51ae625a83cf0d71142632e850894df0e5c20846c18bee1b02536c5e31b150f1609e80e1078929ae3948a679cc6450a3c2c7851c55004e021801294bb00b47d741d981ba0ef40ec4295852a403251ac429088528b62268a2981d204c24d8c61f21f925c672c814918251b96160832f0bc61b920ccc18d033123be0f2821c912317b42f485eb13612236808808308dd19fe2f9867e90ff17e48b343bb8bf20eec30948638bda0bea430c29d196e15da3fbc3cf226918c62a885b90c6212423d1c2970e4e39423b1c5e3066627aa396c1491d610f861ef83e100511bee0f78f8f0dc50c5e12783168c770b0419783128bab0f7c43f45598976051a2aac37900ad13be533844089db17d432b449780d60c3221dc43b04310e061c08489088510ee11e823f0c290dfe7068218828f17b419882c3213241fc3b286fa82070f3c3b1400f898a131c2598555001e13b41bf8a171d2238ec39681031c6e23da081c5550206131c1bf800f09da131450b89fb028e224c1978987065a177417a81f70fb602747488e3b0e5a12cc0aa817d0392138a0a3c00f09da131c2aa837f098a285c748872312e2130459d843b0836051c24b8eef130d125e24b89c4828f131c2aa84c506fe285c523857b001e13b474887291cc61c9408189fb111a224425989c5163636c4782855b010209440a38a2686ff13b4081800f12e2155421d841b098a12cc1bf85d5066213bc50885790ab117564e9918513e9156625984c50aaa003c276841b09de3edc500437f9dde0dfc8be84ee86ff274c3b489690bc60b041bf44ed8206003c4b885550982131c21d841b096629044f784ed12fa26f41618741228913b620d85e30a9a26f21bfc55d0c6d040e00789710aaa10ec212842b0bba106c26284c70982040c4498a170fee0dfc5208e910e46271459d8497130e0ce433190a511ee135c7e54497857e07b43868a468207155426284c10966125c50789bd0afa040c31c87710dee21dc2ee86e71b0a25f40ab8303193623ba081c877066a040a24bc5550bba125c27685590f4513b62ee84ed0ab3055c6c244ef8afa3ed474844ed892e003c2aa84c511b639542f186e7115d125e00785550876109426284c10312073426b85d5092e0dfc7e489a31caa1c342f089c0892f062402d805d102a075c7e4437f82f205b43f941038dce25f2007c555084a26d42608555084a28b42628a09079e21944308863098e28dc4b88b3b086e10ec20d84b30c7625d4514876b0eca38ec24b814514ce279c2ac84ef0586052c0a6875709d213b4332800f0d2e1bc40818aa115520ebc1bf45598bc21562514c57d084a219437d86e713cd18ee1e7857d084a219420d85e3057e28a451a8f150e461dac24b863b028a0cb419987f313cd28a615f87411462264e29b8d9492e3155421284c70982264c4b88a2d0be626f24c9ca370be627124b8c4c5084a15544c98a090be6268a2acceef1461155621284c5098229742ac8555145217ac4af899312e128a62aa8a5d0ab210ec26284c1096628a44b0857d0e1a25dc2f08f1e9453106c52e85590aaa35cc2f08a290876131438689629453297470286488aab297426084c7167610ec212841b098a29ac2aa85eb1452264c3868a048aab178c6b98a6d1cf61dac3b28d6d0c8a15543ab82bf0e1a26da536c70d141528a63868a2894d7297425984c1084a106c2628a6b0bda17ac4d68ed70eca38ec728899a94d712cc2bc85e31e3d29962c0888e8ab32974212841b098a130425985590b6a17b42f5899b1cf21d9471d8e511359156652e85591e3a2992534c9ad0f56277a532c5dd067a3c4c26284c109663b5c4348a0b0dce15f437d89e88ab3177420d84c5096635cc2f0833d00161ddc70287351c2e051424885591e26361444789cc94bb131c26284c1084a29945068a0709662974393909713fd299e19c87f294cb1304263841b084a29743938e671ca228ac50f85870ebe298e7e18a3f14c30e3c2864a5f83ee0bd252ec425098e1df452d877d0e7226ca52dc5eb0c9129668978440809719146c08f42800f095c82f4005848e000e12182808003001c00280030002012c7d64a5781d24012330c02b019a359a1b4cd6f0e71051e38587051f86419c6ce888906d203140788af7028e1982380c3330e0102c62ac85552211026e076819102a10036762829680170a5c3248e390e4e3ce2004c227001a1a3c05880090016026a146c2971cce0e5c1464297852e1df43b784b71e6129561db906e852f1df471c82970efa161c39c89a8852f0a5c77346c18a7232947ea86c10c2a184c1e1814100c518ce2e38314852f131c259877d0ede0a5c71a86491c7216d42a586331351294e2fb8ec687e70cc41f94667807e199c1124a51866e0b2478946238c46455a527ccb91a49293629e85aa949716047054a438bea185a4f1c53d1e2d25fe5c78ba1089a2e7a4a3c2430619223e19886450eee35fc33588858c6e16ec4bf48818aa63e023b4c33506622532384c5ef072e) (ReplayFast.packedGroup 6 0xb0418c45cb8b9618621c1cf091c7a101c12d825707052ec630085de975f109c2204bab8bee1d6a5d4c8910c910dde1de83b706ed256e7de8fe70b5d1d364ad8d52801b1074006416582ca1d32543c159095d19065438d18810b19040424ba1990234e426e8d3a9727233c19788ac893312646ae4a8d86162a325b7c30b06122b32177d0c705dd2b7625f8612959b105c20a8076952f01cc7c34a8798e2137468b44ab84ae00a2253c42709b612aa042c4a709b602140ac818094c7319c1ac8c5e894f021474684a72051256e4ad8c88894f129c220495b89ba353a042c085170a0214269895b1ab9287e70c8fd092b7323c1ae8d530e4316a4674418387a61c84894408595ba060c19a8ef9097612dc042896083072a1c0c18a411df2283450f85871bc60f343bd8fbb0e16298a3f9d08d036a3b4a24ccc9309ba356a0c1c4b503063be450b4183896a060c77c841d052e1c9c4ff83d3051a126450981450a1a1fcc75e843e8307256c0c189ed13ca10744fd8b6f13a2292e7488727052d060e4ad8a97170a060c1978acc83070cbc0c1808512e5060e1978183010a261a0c1c41d065e0a5c0068727028a3a440c18a4b014e259a54bc95b152e27b44f284b513a227ec20e8b6f814e060c0a289db07a60a5c3938498952f2a5c56ec4d318e6137468f4a9792b60cbc54b8acd92f6021622081810bba10ac214818705ea021456e4a9792b62a1c20e8a4b096a0cbc4c38439014e0a5c0c1896d0e4e05148534a87945612d477c8a06949711040c085dd159a0bd40aa8a9692b72dbc5c28b6f17260cd44ad89df13de254c2f589e313d217842bc8f1e92b72dbc5c983351496279c4ad841d13c627d42f085791f9a2772525c335149625444f189e11dae1d946b687391319292e19a8fd11c32253c220818108562b34214814502aa1cd45438a4b0c8e04825cfc4d31ab92e4e5b78331170b134c6914b6f896e2e1477c8b6e97171d946b68739131d2e1625d84b7170a283c1988fb3147a1b6c3b28da70302051478289bc970b0cc46be814503012e0e2b485b096ff13f456f4b7d9bce44646de45ff8bfe39ca202c40516f316742bb408b81ae022a5bac58f0b612dbe4e584bb13d92be604190e91bd12a6e57c8a9a87bb0f743f74b6b878641ba57fc3bf15fd2da602b83b107522daa5b3c7010dea366a4d2c9d5028e26925b2c4cb1c5d2d86731906294cb17a45324b5f839a32025adcd4b1abe33125a9c2b5056e01da5a8c2b9057601da034c4b700d12d3e2be84bb025d18c631c86310c6d2cd625b8b34968b17b484349359c56389449a4b438a7a2de259fc6210bd23aac71240699d9a002c7b38777092219ac03443e987d216ba3e3c7c70af21ebc3b64b359c32386c31b4b3386060da2598c77700151d0e8278f8d0e850f8626083e0965304fc734428f851e0a642bb4b27991e30dc0c78be4964b395c31c418d831a2ee460a8191188106360c68bb1031e301a0c6c18d03162eaa2e0c0ed0b812c8e8ba8c92953b10b46c94837898a20da396c579153919ee25b872c8003032c000438188520e022e0c1270cf5151619885c08227049408941ff8a8a07fa031c3c300c51fbe2ee87ee8a27160c28947fb8c5a1fea58fcc5d183e063c5e24b1d834e05fa58ac1e7069d026e03f809a84bb441c12e4b13809200a43ed836d08892c460b184d6863f0c7c1a84357863e0d5a1f0c3e1208107fe0ff850a961b276c197896c83eb07d45744b07825a049c5f64b01825a04cc5fa4aff8786102257ecf4f18e92bee06380cb17192be625d84b5126d2a9e5538c8a95e71e5c107878895e30f6c26a4aeb814e05fa574c25704f5199e0ed8666801303240044ab5977e31140c88c1a88cf0c0c5be42d3907e12d443a41e788ce0b4c0f382a69537249c25b892281b72a6c55a406581b60192554caa915d22ecc0c78c0a8f9f177c30a82e70f9d2ba60c6818b17592b2e56588d9096e235a573c5e11d7523be47782a695c736f447782f295bf0f641c18ace95bb07dc0144ac7827e40ea541cac7150512a621384a91d1e44ca135c26b0aed15be2b7827c87730ee41d14ad99f56111256bc2551da9030604680c095ab165c153443992ce12dc4b0438d88720e32567c0290fb60dda142c28501e109d60bf827503011c264968931127a1c2449b4799825a1e620b3c01f02cd13de825845b09ed0e36012838c82cf008c0b34acd8856109c87d4acb896a12ec476402589ea0092563cac719e20d746644a8398c22a0c6344ac98316314227bc4f70bbd2b1e1ad835f19a12b16023823b00ed2b0e5e38c49032230820fdc04906da020c409802903f60bd2560cbd9190a063c6164abf8b9e184a55ec33d05e92ae62e88616953f2f045ca807b153d29de2e8861481f703ec53b4199839a066255acc6519aa0d6c6664aab95562e4c0628bba9557032c0638b8a9553311c5e0819118392a9e5f0818f18690fb670483ec954b13746754aa18f9220446d28892953f2e545f8809718390f061e08f92953b1b6c2f08f6895370ab467c835d06b231b254cc2611b1e0a9a54bc1f70fb52a5602483b500ed155675a8555202106ce6458d5109ba3552044c1b301112a4e0238a86951b0c2403b411381d2044a1b9cebd073a0dcc2224a89819201ec04b4a87902600a40ee82f4950b01045614a8386b2)) (q (ReplayFast.packedGroup 6 0x3060608d9f140d030632e834311aa07342e18283069a266c4198509140a17d42c7862904b2030419b895f066a366c71986da866f23541648337211a29bc3e986e715f91eae50389c9066224841278833133636c4731877f0f562814715850914111eae4cd8921210627221a1c5f5106641b44fe89211c5e133c50185c30a120d244cd8a051392420c5038d77049e13a41968db10dd615b42bc8343140d1b9e4198331066a27244af86e70ba5195e76a80c080cf195c50184b700cd195e3b28da71636248478281450ee21bdc2fa865680cf1d946d38b1b124217d403388d50cba41b232bc833084e130432b84af11aa175464d830312bd157e4cd855f0662365c503455f8bda0b0c419855f20fe365c5038ecd0f5626c4502882d12bd2b462fc8554892312dc1988e7709212ade16590bc9567167c27b4aaf9ad205745f384ab84b612aa556c3f509ed2a6609580e91f312a4e12c833b1b0a05c413e4a7f851e16c2537ce1305e1295e19a8960945b305436ec5db196e391217fc6dd05fd17be2f78c2c943f035c74b4011802232222cdc0110b35030600880c084df00441374633802218ca3e7c0110f9d1fae00887ea92570044887486180222ec2135c01104d520d60088b788e570044395428f80220a3a202c0110809209e008903484d30044134480f802231e200bc011002d046e008811a8fdf004454c47d18022218214ac0110529100e00884028233004408c45e78022179a2a7c0110a9d022e008808a8f7700448ae429f80220a7a3aec0111c851b060088dca811f00440474667802243aa2efc0111b91176e0088e7e8543004415045d9802240322e9c0111dc10a46008829081f3004407c45cd8022409a07ac01101e915de0088dda8adf00443ae4459802211622b2c0111ba1155e0088dd889ef00442bb44f58022177a279c5f90ee913c62b585aa890b164489e43fd9e9636bc48643f98b0e160449543bb8bc617844b141e9952607a211fc23f15c50c661998318871b16245b0430786620ff2176c4b7143d02f626280bc85b30cc46be4069866201a204cc12901310b4e24283ba8457021c1fc40e7877e0e3206ac58314dd030e36089a88163155c05840bd859a1fba04cc229060d018e1d58a2c805f00bc333405781c60f0c407403185a612dc25d88348023026406a80570092011c02280110bb613c427980310c1e182c0bc82f10f760b643f487ed0fa202f40618ab6806300c4262801120460352018c0310bb600440bb822b01aa159430885aa80af026402b801101aa176c0bb806301ce08ae178900681cf0044244861c80c700440bb856e80af0264018c1790023018c17684f501aa13dc30585cd008e08ac0248b6900ae00c401c804500222acc33a86930092011c02285db09e213cc8d582f305b21f443f487ed01ce2adc59b8b4714ae2ab2115c5d3046e08ac58445d3966e08a458b45cd81aa0bb4244848b16a113de27a8063167113d603182ed0bb613d417a8273030e131417680d51696038c39b44f585da03540a08ea085db035417680630c1e402a176c063165a2bb2031c0990b9a018c1768eaf01aa0bb4413860b09ea13dc03684c50e6d13de02b83790b9a17642e984f1067a13da413c0631b890bb617685cd00c6185432e80d509062dc426084d289eb05ec57242ed81aa182c5bb406382e6035430882ed0282183c2e684f309ea2d2c8c584831712209c53f8b6902f62b94031804500222bb4557879915a12d2e06a860f16ed0bb602b83790b9a17642e984f104860bb427b4b2d965a0d745a54adb89aa0d242694abb8376384a559cabb15b604a45594abb824e04cc55d459b8b3615da64cc7db088132263158dcc953b136454e84da98ff440c1408f091c06080a060c0c10aed31de1db83fe98e708ac5424c718a5e14e4603c5f9084a4044241912c8647460c1914b9599de309417c8caa95f72bec6038b948443078c1104c6f88320ef422145718bf2468a0f1c1e321bd0fe61fc90a888e711cc2ee857086ef0ddc20c4c6ba24e0d3a137c26f0aed10c62388049086131a6243848500ed2d062f68b411b5d125e036849698830afc1818c4098c70d3c69f4c618ac21d3a62ecd7f0c75311e16182fa8d83197c2c686c0986311346184b6196c2450a622c0a90821157620e855c927327bc49c89bc8a87150c1c48d948c4713ac2c28622967f13ac59f45cf8b9e110a3baca8d0c2d18ce09c8c7887fb3b341fe87751bea18ca621c6eb2285306629b8c191d7d24e658d89388f8f13a43e346338c6642e2620c5f3041e398428b4c2d872e144a1cac3930729307e0de912698370b0c8a088629363178c4d84c199d7a3652200cc09080130562c882b30b61304e6c08d64979f1d240e04a7b979e29ea3e7c61506121f3a0f2c1e50875302e67b8c0b18550bae84c830305d5302e17c8cb4981315a42d54ac9959232025e7cbcf19e60d7c6694c0795f603145e04b9397260cc419a88a0980b42b466c45419d1609547f040e58a820392600c07d00fe2e323f5ccb70b421faa5f8c5690b5d2f865eb8c51032230aa203cebd1baa101a5e7c35d06b6332a5dcccd3179e0a1c6574ac997722b246044bdfa20616ba5dfc56b0b5d2ef60759053216d298e5318c6e8e8b1d1466e4bbb9a520d746764bb9831630aa5d9cbd71856063c64043198bc6) (ReplayFast.packedGroup 6 0xb7e2c38e390ef61c2c7e1838f21fe14344c142dd84da0cb416d896d12ce261c26183db014e43942ca858712020b5c3f1814502b238e45c9877d039a1abc6d942db84da0cb43b48111814e165408882d78b42440a138c76912cd09b63f883310fa9092e31182fe84530ee4295861284171bac3bd8d3c835b36d40d641c587a612dc20e909709221ca42dd8a66835b35c439389d882a306040c280d981b2075a094c6570fde02ea089c7250ef63642088caaf0bbd02662448a59088e2afc125906480f32e9c03c8bc1039a01e45e081d1013101e603c8bcb00b62fa46df81ab17b1026e0c48698813301145d68127005a01e45e5804917ba011c5e28045175a017402f830d05aa1d2c64a8697089a31cc5f1861117d5025e1ae803a80f3011c0228bad0ada025c04c8079174d026604c8bc3013609dc1398bd106b200ea04dc2d5003202645e18097008e01142b68bc504522eb4094804917ba01c45c6802b174e044c16d86a317a209c401d80cd0cc22a141d48beb0a0e2f6a04cc2dd174d025e5d38045175a01245ee844d012e113c228830115162a3c16e82db05be0b5c5e18bd10eae1cc41388fdb09c9025e0238045175a2f1404c86e10d261d2c5d3407f83561a6203cc9f7022500ee03f8c6511aa01e404b8ac300762cbc0458ce4812f33b403f8c6511aa30840b48bf3172e026c5e3807b018a025a04dd07b19c901e603f8c650222339c0e2820b00f231240b481ad19c901e603f8c6511aa30840888ce70256257c5f980ff0d221aa40e2844919da00ec26a848d02a2026c03c90f7178d082e03f8c6502ee2e5c0b68c4900fa2354610811119ce07142248ced17e6257c095803b09aa1234103c15120a203fa0e2cbf300fe31940888ce711aa2a6461041ad80fe319407088d5184211242268ce1076e3af46ea900e822301fc632813f0076248203fcce50222339c0d68b97019601fc624803b165e33b480d808b18422f1c03d809717e506b60888ce719ca0f0c0a7c0a71fbd01fe5f980eb1f461a4434586a9039a00ec5978ce501162f1c03f8747029e0a0c187834d19b904460d68111039233940e281d902f907160d68c4917e603ac01d8cdf075e04c422481c500f201fc1368bc6835b06b426e8744835b082c08881c9030e33b424f8bf3039a081c0d68759184106b608881ac840f00ec103420b8222072406d4111822205ec55241c599da073401d80eb1f461a443548ea482232e5c0e28c4900fa33b40e6803b17e603ac6728fa30d221a6c34e86a90e3a05442468111040f112426a411199da1f440e684810222209c61041c582e62a92059ca550d4e0f941b3851a8077337401d8bc7037a33b201dc03b189202cc0da8cec816700ec62480b3184206bc67640b3807631244cd80a9020e20cc0e2403b8076308467681bb19b900ee5f980eb1336319403f80c7031227e434786ab0166053c01d91b30d3d00ee34a824f0b16266c0758c65025a00b403f80c7007606242e089c90be60b0c23391a90d2e081c6fe909d0d8a0d6c7f542078892081c1058d670cca0e9c1c88367073a338234ac99b18ca1d1c3478695136127f609c903c93f31a544cd89b118c927260938f6493633e8c5f9499b99da06ac66e495f91aa30840748bf291ab235409b89219f3a33922a0c28122063c242a048d5834a33b2111c07504460e741b38a7c906706d466e4827875e0eac66f8ce106da3e7a3e8c12d17e51d160b88cea835b06b43a241e186761f4441382591bf6078432e8832904f0cec3e88c5902ae007c316882704b237ec0f088d502b6155c6ac8ad115e123562628827067609646fd8e3f0482029c3168aad088e131457f87e720b520de0398e6890670cec8728cb2905b0e1c20448278ad2209c2628ec8904f168471f415b85a2056c6c247d184b20cec05388371ee51eae2f691368dcf0d543e582a687c3058c1f046cda3363f6430c463f9b7a07746f6907c8b6f009c1ce456d978a0be45d641b3898a06ca2afc569093a3a520f1c2b304aa18a42ed85f50cba41b42e1858f0b621f4456a821d004e007c0f180a707c5152e56980df22f114de3ff882688bb011458c442d9d4e431a1f9c3551ad50d1e207870b13f10d0611680cf055e1b347d1433fa102130c54e43378662093c1f985b70b7615b462143338bf214dc75f845d0c25086e21685d51bc107be2f685e3057e0cd418181cb04361b6c31a854b0c8a2d043bc877f02161b5458586f71ede0b948688d9b045a076c0f78f8f045d072e18183350bc60cfc1b0854b1f8e1bd2060c33308ca1c043b287771b05019e0e5806701820d041a38337140d0d1e50483471406436c3734347941212dc034800b0e6a36344e4434180ce28240e589211e521ddc70b855f13920d0450390c1211a280c0a284b71c9d0d060e5833780ce28242af89c9067235da060c0671412072c2af908f1391019e0e58067140e0d0431f4067818227240e58331106620b4502899b00ce1b6a060c1cb068e03020e5cd97140e0cdc50481cb0f56438446a40c1818224823d5c95f066a20cc4cd830319361bd433586db0a1228120e5c95f140e27243d581cb11aa07345b3899a866f0cdc373c55f13910cde4af8d97140e0cd419b88d5039a2ccc4cd4343896e1cd219bc33b0bc60cd4866892113361624715833f0ef20ab436a90c92115))))) (q (q (q (ReplayFast.packedGroup 6 0x716346886481f701fc02d8061083245cc19f816300ba017c02d80610f3e010c02281d706a22b0203fc07f01f634da03fc0fb051a01fc0e282250b2630546cb82ed910e1f241078810844b03ec6bc8892838b071407d82ed182a0a34024850d008601e402e805b07b61e0c0eb822487b702bc57942ed8f1e03ec021805d00b601140eb8aa6838b012428680fb05da163c7178751099e0d241a58a4d038a200440d87b52106212a0e2c28d038a0f0609087f9041e1eb20e2c331038a13a42bc86db06221db440387af0f510716198805d00b6017c030885710ce07143e0431185860cc42bc86db0bc2420c75c876b0eca1ee43de83110f890bb603f80fb182a03ec14680490a1a461a146c047198108960218045154d07c60f886b3044901fe07d8d590c860bb4024850d0c8603ec231877b0eee1c2c70b807f1af20f6c41f419f80923b5c6a588571d1221ea03fc64300fd03ee14683c10cba03ec03fc07f033e1172231ce251c6a21320cfc19f098645cc25e419f88c60124286868d098212f40da9041079601240cf846d1e6601143378e67095a213442d858709be30c47e144ad9c4a1ddc3358f3d065a0602231c0490a1a18bc25984ad097a13340ac917320820f2c25d819f908a20e44188fbb00cd03ee1e0862f0cba0a3402e805b01f6075c23184ad033e12ec8b98844895b00c4176c68d05d9067e02e805b03ae067c024850d099a45cc25984bb107220c4033904107963eea231c28d0cba118c699446d9116219442983971a81118e260845d8d1a134a07dc043008a117425e84b308c603ec24f86b688c70124286805d00b6011c022805f00c21e7c3cb85e90b02389444787770f1619ac76b879500b2278c19d89470f0e1e2419a8b9488bb01242869115028a05640ab845d11160b64090445d828a0d0c43b882f096e0cc46da8f0510290d0e16c8e250686207a229c68d09a90f6e346885f008e3a4443a84c1097a056442890410ebe2eac44343c1851a012432f865d0a1a224c4438e250ef61c2c346885f05da20fc3af885085db131425e917309a50a367178d97095a0f0414683db05da01240228c33083a12dc6f78d530e4a1c9c382876f1dae1314422857d20ce19642368d4287b7365c1e0828d07b6219425b845d1aa611ec32c8451898a21121edcd9707820a34256868d1c3e019c25b84c51aa50a36256828d0d1a217a146c89300920a3428688868783365c1e0845110e90f063468d97095a13b425e8d53031212b4024804508a221dc42a80311866378c2f5877b0ef21ddc72f87110cd60f040248045186621540238d4f0c06182c30785251aae36ac436886907b6145c36d852d08a633f421082f9066a118a276c049008a12cc228887710aa30cc6f1877d1a8619bc22684de895b21444298451109212b43468846895b3f442f085e31096278c3ee4451898240a40ac84bc87b7011c2888cbe878311346a1418d8092010c022818c868f06ec08c42dd89963a3c2fe862b090615bc43f846f01ea10b41e084c11d850ac61e985bb0b8e124212ecdf90c6d077640984f4832f17cc25b855c82230b6c088832d065e1fc426085411726073412e858f161a07741ed90292082259c26581971202422415982b11ef6449c2288054832f25cc0578f0b0e1e1ac40cb810d1291077626087f1028a0d1c747881712ce077416e8900868f05143f8862b094a00442ed8aaf1202259c16ecf0b1e8e36ca12ec111065e15045c982db098218ac256850705ba097458683e5079a2a5c1a38f9d120213b425285da8a830b6c260815922e20972283c2db0222141c0ac832f0982097228dc45b10c1141e2838b9305b612b4586847b1c6a39943be45078a0e0d4469845078a0e2e4c16d84ad161a161c772450797260b6c5868111065a12cc26e835118f60ac47a88bd3015e0cbc48044ad85fe261a088c2db12b212b45c989db039a044417f85871db638e4259877d0cde30a427244ed86a22d7a088cb65022212b45c985f5039a163c32e854b1915044616d89e5022225642568b930bea07341968a9709da139423d865d0c2e36e418644ed8e622c2c7a0899482230b6c4158110895b0b6c0ac882b065a276c1ed89d1095a45c44fd44ad8982161c1e690f113ca3eec6f181210ef61c2c233ca6108190f6e26183db014e165416b87e285b70cb419a83310faa119c8be84ad02b20b6c2be84bb129e161c1d485b50bc219145bd877b0982150c0ff870510f243646ce42db866a0b6a256c467066a0b74233917d172612ec4f88f3288cf0cc419a894f095a1da423384ed172615f425d8e370e661c1483383790982120c76144ed9ca6119e256876906620cd423388f909da0cd419884ad0ed225444a7857d06620cd425d8af509c61d9c3998b7b0e0a1c2c833875f06f2264c09044ad86620cd43ea8111865a0442233c3350662253c25d846722e22e4a233c9571c6d114632890f31bcd0d1e2c380af068d0ac61588e44875339ec3b28d6d1c690ac63158f7b0a820ac44278c9f20810e4612a82b321123dec73e42ffa2fa45fa16fd17d130d077612b90890b223dec159912703ba09e212ec96d130e161c16e8e390ef61c2c7e1825d0ad216342569061130613341cb897284bb25b44c382dd0b0e38e43bd870b111202a4315826d05be25cc8788b93015e2404159835104b9) (q (ReplayFast.packedGroup 6 0x10c3f687d5006218b471487e90e1a14f46c282590fbe20d41fa84188087006c021807f008e002402d80610bc60cd4022880d0b0217a420c8801166a3b044038551098637747dd8802808f01242864045803617b40e58047008a36bc2bf858701362132022c303057e0cd42f187790eee1b54585866b1ede0b9479b8c0d0db60112023c1cb06060afc2f683350bc61604712868916821de436a8b0b1ede0b946068045845a076c37d404380ba01fc7ce801b0092042c021878903960ab4286879714da1e3471f878a8087006c004807f008601140f78aa9008e03ec406410b80ba01fc7ce800d0012010c02287871552011c07d87ec808f002403f804700860114554818d039a168c55a8511181e2ed40c88c3c821300c453287ec815717a47594031896e12ec3f28d690fb10036084800d00fe00c419e85a11c7900c602d806108310036084800d0566325a006c109001a002400d80311056026c0554031821617b416180310f9201a42ac87bd1ad21ec2018c24f1ef20cc4018410b90221ea40348033100e15f42ef87fc8213003400d864300fe011c021824d0ad60cf412a834f006204243fc87a90662343c6558bcd0b520a1c6674109803617b4006824d0ad60954018809b01560cc416186ef1ef216043e240ab803602ac1e081211c52416485a8822813701240238f1880630124023882b0f92204416185ed1c563de43bd87790d922c2c00c8f1905d900662c4828b06b2218a006d08d00130024259800d00320a6c018809b1c7e02aa057cbbb192502ae4158479096e3e2c40f409b801200342598019053600c40a2807f00ba016c19e80a701360fd40c3844703ae055c23c409b80fe169c02380490a46168400d829b0aca20ac23c81211f160d0a00cc09b001a002400d8031020a0064415881b015a1eb459a8f29103e1ddc389866b0db6208a00cc0a700fe006412c833b1c7e3dcc2d38daa806300c40b1882b09762062006c1450036003404d81091e86398c3bf8e25015e190c0248019020a02ac55085ff0a8a1b9442b4109828a006c16c87f0820b09541598591192d02be00d888701821fb204dcee900110036006801b00f3051416c400d867a0024259829b028a006c321800d00f200c48728aa080f301fc02d80611d1e1062006c00901360cf4259807f00c2053c0c340098012055c0ac81450036365c006881f05b221d2006c07910561cd439c87f880130034004801b0c8613640a2801b093e058c3c582d91dce1e6a04dc05d00b640ea006c05d00b606240eb81890012006c3218043008a003424f816306a22f52006c0090312114a004c14500860114004800d164e05cc0578045003601240828471013617ac32489f10ef904160228043164601fc2d4860f14f5026e00d88551e5e3c82006c09b0013017402d800902da34ec0ce81d68013002400d8643001a1e4c0b180af06a234ea057c07f00b601842618418801b00240a2801b001a1a343c84009828a006c024804502b2055c0048479103e11c4006881c801305640a28009098e006c03c8875028e201a004c0091cc61dfc00d807f015e389443680fb1ab902be731877f0dda1c9c7084009803601fc0238043008a02bc03c81050c7a330c61b8be5191e049c0048720820b006c2f682c30636158476c4079801a1a3403c40af8036011c7a187e505360cf443a83310a8a051c18b8cad10d207c41008c9c80f30c1c42f401b815e006c03f805b0092011c0218061020a16a42ce85a30cbe224c429841900f2449c71f87cd105e0cc438c87f51e2e0cf44418a4f0f8e130c43b4079803602bc32f8893096e21dc3468078820b0124286888a81f7012402385a30a4502be32e801a815b09b4056832f105502b619a826c8157012402383da80f301fc02d8061083200e68b986be803701fc02d806101f6467400d8593008601e402e805b0092011c01c80450cb621443c08887015e1e6c05580ad03ae20440e68b1f183a321c10682090212042c1ca40af8b26221c02480470ea2217c1cb8cbd05da0d2c697401b8d1a01fc02d80610832006c021807900fe163c7d9884710ae15e408284b710aa45c47758d690bbe1e4440e8145049a02bc18c87b921ce1f82082cfb310ae15e42c9885b108e160c275861f008601e40248047198a352c5ad81050816169c3b68563049a0a2456a87b8803701fc00d8045187201246a5844d09be1cbc33584490b26016c0308419020b3ecc0cf401b8892164c021807900fe017402d805f00c212dc25d81c50bea106471785c31f66006c08284d510922b6c433906d103e0c4440341059f66163c2fa847b1eae3bac2ef8d690ade11e41268145057a0c6c3768e630cde1dc4272818f1b121e5200dcfb30b1e17d423d862f0b2601240228c2f044a3d5c77584270bbe35a42b78479049a051415e831b0dda398c337877109ca006c16d86db039a1e5200dc04300f201fc02e804500be0b542228bed160e006c0828b5d171d071625b8593038a3e2c112c86d072e21220e2c049008a352426e8d4d191a026c5b18baf0f2503ee0e280fb10ee35e44498225096e11245cf42259af203ec2628845044a0a344f187f4851b35e444985e3051a03ec43b8451098a3654422837907da39ea228c53d05190f6e29a8522851b03ec6bc8451044b224c43b84b711063b5c3b28e3b1d22) (ReplayFast.packedGroup 6 0x309c3ac804115fa41ec69440b99a5202e40708ac6817301046138bf918ea02e402b803b0c2234ac1bd83b1026502e65fc907b00822bf46138f97078633d406d810f05f2038c6958cb101722b12087c5a701b502e667a8c7500e22fe40208c27007a08dc08780b9026734441d6847e821f33d45fc8041184e00f41d882370171032e3ac8bf8818f05a462740718196043c5cd40419a52010468e81a5026d010602083af07f6313c67a8c750556347469084dd1a4e04cc0638bf902fa3dac038835f19aa169c69582370f310fee02081af1be50ebe55d8d0e8557343c0dd868082630d7c01d404198ea031c224846108d234540988d210756010463a81351a3a036c67a8bf9005a34842d38d2b046e3cfa098c13108c2348463a846b09ba349c68e821507fd04c65fc84611a4211a468a83ab089211cc0d78c4f01d604c2063c0cb018e2e6c7b58bd082670ebc1d983ab08f234446958d1507f6020c15585a72209043e06780c719aa2f441598b2a817331d467a8133005a19d434986690d3a04ec61380e90e96309c63a8cf50266036c1818d0f021e02e457e447f9d7a345223cc3ab075e34541b68d1086f708d4067837a88e704e46e9817c847708ec02e411982322172238c2b30b2219746528c15152211b63e1910c88c70f4c20e8490881f161c207401b8976006c2da8eba860b0c140e7836288bb091c3a442ff814e0a946f386c685bf0bfc16f44538606433a228c66520050f8619d908a842f10ac16884f4822b085c1f0812f13a2045433389ec87c30e5410bce2f0b1e19742fa84d120da133c4f2800d132a27b44ed841d0be6085c748840b0d0a1c8c090871114a5085e4ed83d313ca26542c589d1002a04840f3c213072e19e208ac5f50cba21c41a68e2f13b60f4c24684d50bea1974438858f0c5204bc4e88995042e04842f882b30b5a16c429485470a92105c045820d0a2609b41c7828d022a079c56842178a72085c3238de519490d1e29e85ae825f197409741b9839a06e2199c4411f7e111a0a8c28d00e608b2097c151025e04842cb85f50caa41b474a862907ca1354199842510ba120c1a38a7901064042097c5971d2a17d432a906d0c52143c09784d5084a2174241834708ea0f666f49010825f0f642cb8e23025e367c4f2412f8bea41b42cb8e23025d0f6622485971d2a17d4836862909aa11741f0892b07b2276c22884bb1872157c24f904287b3102c22986150c262c3c02b83d887c311741f0840b15210f8622485971d2a17d483684d513b623142be84bb07c1114e224850f125608a4229445d8892165c74a85f520da39bc26a4453986a35141cb8451918a04344c543c18c961d7a0a8c4c10cb617d42b783e5078238bc26584c122e218a44ed89e50b86197420587a70c2a0fd418582e703e205443e983d8881714a429c84c902410fd630a861302823a841f6c4970e6e16ca1ecc4c1084e296430a85b30f9e41cc11243c18afa109c26091710c5212ec16e83c107b223142fa81cd07c224ac093898b208604342e187d3182d0f86317894f05b618e43b58b0b1e82262a1ecc4bb0afa0f621edc639164a1db423d870522363b0a1ecc42709823e2c222847b06f21c0a1e0d17105ba04be46384bb0afa18bc0e6891b025e27844f1811086eb12dc318400d801a0dd448a83db1b2e24741ec87651ada38ec1e0891f096e364448943d987c224647d983d912210f861ba8915001a45b476b910b122d0f6e7298916878b0e3c53943759b2e24741e0891f06ea3f4448b800d0782247c8b989110752244a1bac5e30bc20f12006c89707820f6c0e6865f001a0dd21edc9130782247c48e8e350eee19ac1a983d912220f6c26d84d907bb120c7c543db898a3a3c69d84b7122d0f6673d82310bc60f1648c89e311f10f0648983c1122e170c71781051232367c48e85790bc20d342688fcf12290f068b88395869a170a1c5c41d167d0e0e6098f2886eb0d4c642434384ae42aa00ec021003a027404d431b865e0c0c36940f981f205f2149c29304f10c6626c8a7a862f2a5c7ce40f181e2222209bc1371f39078e2e1834d1522152429c81e285172e1c1458808823704ec08d41dd85820cbc1c640098012077204cc0090131078600481e0862300241f0421b8012086a183c009155d0bb600484aa80af002402b429b801213ca146c0090ee90a2e00483c48513002464c426d801231a2132c00908e5039600480e482cb00240b2424980122dba116c00915b908960048a8c810b0024042420d80122b32104c00916fd0806004838283e300245a941ef80120f720edc00916a1019600480648397002456741c580122b7a0cfc00909dd067600487b6831f00241c54037801200da0c6c0090491053e00484be824f00242ea410b801221e2084c00910b10416004850881f7002413240bd801220a2056c009104102ae0048816813700243eb407f801212c203bc0090935018600480bc80bf00241ba405d80121f9a02dc0090c39012600483d8808f00243ed4029801200a2022c00900ed010e2498495079e019a018c47f039e1382004cd970011006e6d18644801b3b9c0bc8d768013011c004801b102200343f888871c4a1de458590d1020a0bb2004c00d003600240238031061e042405685e30ec60b04055880c806301fc023800d00be006c004805b00c2))) (q (q (ReplayFast.packedGroup 6 0x146e6cb8a268a27365c50b45119b2e2902287cd97129114266cb89868a0f365c45644f39b2e25ca277cd9712f513b66cb898289d7365c4ff44e59b2e249a270cd9711b113466cb8a0c899b365c4d044c79b2e259a25fcd9713a112f66cb8a128963365c41d44ad9b2e28ea255cd9711e1128e6cb893a893f365c510449d9b2e28ba24dc497232a1062248c0cd15dd11fe167831088670b4401440258c5610cc012447d8c1e3e2a23ccd692082142c8104473835636fa0d1c1a31c2605e477b446b8e763a6456444699b2e331a008c0111ad11186023844488b316440a781f10b59111e6cb88f7021a2712200cf290e72241a109cd97127e27141098a4887f70cbc1818ffb1b610f1e07589cf01fd0c765318c67063a0d7c66743bf956609f21d8c72b05e104ee09d880e8037161c00d43af88f612cc3a681a71a690eb6161820f0b0a3802137ce8704dd01fe08490f502c6127403f43a9860215c21bdc1592085037603580dd06f50e262c88a7e86fb198c1aa437b9e7605fa1b3c17908810d6e0628440867f110c0078446843717e410d4329867a0612191c12f00190c86053905a84df06040bf826f088d0c76180832d06b6298a173c36f005109be115826e84e70b9c27a42678c9a3a4203cc26704e601e2158d08f03c109ce158827322c226ba158c079056226dc1398b65135d0ac61588991117606b60a484b7066206b2158c8bb00f218b413989af0bfa0ac419a894505921552158c1cd0b1e2d3c05e899e84e7365c4df827300f301e44e0401180223a3a139c65d063a09cc1589171039a22ea18ec58f1b2e26fc25b84bb136e267c18385de856317d42c7827322e213042a58c9084e7170c2fa858f1b2e26fc4db82730a96078c19d8041045e0cd44a242739b2e26fc870834b134e2644485909706620ac453542679b2e26fa03cc0791322269c13389b71c3e2cd44cf832d04b2078405e8dc3211e1f2a133c0791322058c133407980f2267c25d8273134e38642c389b718aa006a03cc07922e601a44db40798c8622ec33d89b700f20cfa139c3a9134d099e7c584270982410c2448ad8809f38bc268804e824b166427b402d824a00b2117c077045e16c403b822f05922e1c1948dc302ae1f2a117c2c9045e163c178807705763f74112422f85920bd4117827302f908be16482f5045e099c6e1422f863a08bc1908efb093e3f4a190c0771ab108be16482f5045e09cc0c3422f85920bc4316822e863b0c8416480771ab20c8c58842ff996e035c3ae80be85b71974521407780ee03f61858ef480ef01dc1848ef480ef0b243168ad101fa01dc07185a9008a08b41de85ce80ef01dc71780fd0592423c7ce8325010a05c48904077859218b40a0807709ea17d43f984da8283134c56d85c281fb0b2431680fd05e20bd40a080570486004c30486110c1e13d440486831b860ca43e582a706aa3a54251845915b503f61e182c902ae03f406e81d502f903f611282f0805b00f401680fc85531354717406183b616c2008c1610bea15bc2c7806100210a8e18e856e854309843f782a1055108e61318c7e84673dec1514169a24208e40b4908d01f60aac1a48345034e0b6c0538d9702ee0f841228fb12046120c1198ce9170a0d64681423395362ee467183590466329a16dd12102d2096419481771c810aae0b48259065244840bb82ab027e3902155c0d92241091609e894682d305a48904239a24205a47aa4233850e0d645e4422f8c12003c27a42238bee36f210bc2450c5a174c28d4201877e0f1c20041efa27e452c50b401182ba058c8b580108353076c2d640a19d96028412d828881433b2c13e80a1051106362938fc50a41062e65a8cdb050e2f5a099c5e10ce5046687382fe813301bc04c410f8bda306a064c0a70191031e16680c6803b0cf400e41018c5e0b6a074c2390c7d032e3168216817b02f40f040c9898a0802063c4c503dd030e2c380c2818b1224245804481672c4c0e24071871203946ca4051957217440c68614809f18a432e811918e10106059804100e231d2020cd29008204cc5e84041817234840208c27018a113468a8449016601440278bf9024a032468e8cd51cba169c28786bd0a6234aa062c0b30082309c06580e917a203140c880c7173503a606581891ef602cc5a68b9b019a34743f58cd4819701040658c26816734740c58d1501662f4405c8d210082309c5fc80e9020231d426e822f1a4e1a5c63b868720922e6a080c18b1a2a0edc05c8d210082309c5fc80e9024a00f45a680e108320f94087844908fa3af41ce8e5d1baa34441b3858d044629f41be84f7008a1bc409e869b19ea0404119857304ce3352087c18b1a2a0edc070841907ca02cc5e88041184e2fe407481250eb203fc0c88697189e1a1c827810e831702e46908041184e11341d58a2917f102ce69480b31a2a347405c8d210082309c2268b4d20f6313c0c581a90115062e5fc8041184e062c63a40b397f2010461380b3026631d468e907b189e062e0c5875882672d340d4808b1a3902ce05c8d210082309c5fc80e9024a112475e8d1101fe1a5c37c80b31a39043e0b48b9a817334741e180b90266043c0e483ff02f9043e0878c74846f1314811413381720604087cfa11a1e06ac69440b9821e02e42248041184e2fe481c8758821f02e42248bf90082) (ReplayFast.packedGroup 6 0x11c198832d1dee12dc04b90e509a6424469d409781aa381439c8991021a2632047c331008e04044f189f5065a025c76b876f0cde023a04bc4b3097612dc06a818f014e437418382d70bbd023e198804702020cb404780d5014e131482d80971c820cfc05082f1070e016a04bc1c908f6139a047c331008e04044f189f51dae1db438289dd0bc215e48338379067e11ec75d4047811e0cc402380d5025e0e52023c58f011e18a4080832d014e1314023844120b62ca47d090ba811f0cc404b80d502020cb405383430b1e18a42fa85c30cba38bc3a88653002a06f40da80f9045240ac0e24047814e0d0c262808f008d025e04b8331078a0f042fa865d22e2184c3a8840b13bd0f168b889d4812f4584198810107820f142fa865d16ae05444f082bb012e246a1e2c3230972395438385e1078a275c2fa865d16ad0f161e7858b0d0a0f1420643c186620f0423d8658878345c423d810515ce27a2080c331066a040419683c105be12dc228894d014e43940068f290e6a0514262818488a30f0416f8331066a2e8c08043c186620cd44a783c10af204145bd43c186620cd408084b71c3a45f42288fcf12a245841e04451820a0842223c4b71c2e19ac8b28dee87830cc419a8101065a228457a84b709c61ccc397870b09723c1c4a690e500190e8e47e88ff0bfe2cd4481429b83fa0312035c07300d6121c14d437d8566164460a86010b5d0dce24281d92111094631d836304a2073c22843419c2e19ac1ba42158a6a0852195cea906563a9a185c4bb096e267217ac339045d0a7e2608108820304044a9428d8782145a108c5e30bc22552094c129224d04560ac8f8b2272410c30184a0821b296c086877b0e16045429080d50b9e43fc2c383c51f8504363bb866b046203564c4828d139a278c08689d30422048425f8e250eee19ac4a685e301aa12cc3b4863681ab271c08689d304220484712877b053e36f43858ef700ce1efc00685910566449c05480d4853f0a3402c89cc851b12fc2bc84f9042204844e3810d13a614cc71289cb0eee19ac76b84b3084e29642548445204209ce77b8a8709b508464e3828d097e09cc4a685e3021a274c2c385ed04223b042bc8c1913990a6675e850c842312fc2f1810d13a6161c2f682110c8a15442bc877b139a1c2c33e911884e70a34139810d13a6271c2c384bf1b5e1ddc33586db1f522732146c273021a274c4e38587097e0cb41468daf0ef61ddc39e866b04aa0acc7d48ecb003a09e44e681eb0bc215e476b850509660de4230428d8ed212fa139c10d13a617b44e38587097e19143bb866b04e614e410a89cd1dae12cc13fc50d090612241b942738a7204344e985ed138e161c25f86450eee19ac10a89cd22da3e2c4e542158b1a36542858fb10c4e147a086c2731396163c32e8215009e17d43148537021a07dc3d3848b035104364e3865d009e019c10a88c30a8e14e41d18121072e30bc086898884e7085446181cd097e12dc08287671399085610a91711395085625f916100ce10744e384b71bde1c9c3b781051dae27320fbc61908fa184a0c7c18f12fa278c288819d13de0cc451e86db0eca369c3b687050af2063c4be89bd03ee24e46d88a0f03de158419e9113211106760c7897d033a0b24659419d831e25f419c825f1d4642240b8819c817b02f414c8e3e831f144416a818f03c2283c2be83350bc618d43b587710daa1bdc4de821386063dbc1b081eb055a0f820c7c18f060626f20c7c511066a178c0c785530c6a1dac36a89ef0e021bd41608eb9049e0d841b187a506820b920c7c9ef0a220cd42f1863b1cc61dc431a86db0c6e15f451e84b3031e283a0fdc2bf218507de28889ef0662439c49c41af888e148a0c8cc57187606445f441738b1e018208fc1090221031e1e18d58813f148c109851a806f131417880370bae031c04f859d011f023c0c240d98c5a055c09d81c081270854146409186fa3c8a00bc5dd14be011a004c009035e11f4302860f0cba134c00b84751eb205cc221815302aa07ea00bc47d0cba10942694009801211f426c40098c0a18a4004811f02f205b41858e6901b2005c2e68f09012607dc023401782f20a02004c6510c5211f4302860f1da600242ba8091002e1734139827f0456110a00bc5dd067a0bd40be81f7010e011a004c33d00121944769864f0c5211f4302829f02f9002632786290c0a005c34780a3013a08941c080088d1f177455e468d8b3e09aa345c3510eba0d520f4c01f004607a2250c4a1024d09c66cb8270822b365c08a42df9b2e0b7a088cd9702210ff66cb83fc8d03365c512467b9b2e2a6a0f7cd9703dd10e66cb84388cf3365c56546759b2e1c22339cd97228d19a66cb914c8ccb365c89146619b2e21aa32fcd971675196e6cb8b488caf365c5ac46559b2e21ca326cd9710dd192e6cb8a468c7f365c41e463d9b2e270a318cd97132918be6cb89ba8c47365c4d9461f9b2e24da30ecd97127917fe6cb89008bfb365c47345d59b2e24c22e7cd9713b516866cb8a188b27365c47145859b2e25b22bfcd97113515ce6cb88be8adb365c4f2456b9b2e25622b1cd9711d9157e6cb89ec8abb365c51545559b2e28fa2a5cd9711ed15166cb890c8a83365c4d445319b2e233a296cd9711e9149e6cb892c8a4b365c51945239b2e28da290cd9713f5)) (q (ReplayFast.packedGroup 6 0x3f619c80fc80ff0cec03f424583121d62038c07300e108e61978452846b2bec54f421f896e08ba10dc4b31e1d077e19d80408347058c0ce41659e0a1bb43578192826b1b645858d7f0ef23f02096c159043503e61648ad0819b0cbc74d40c7867613040b240b99ea211aa04dc5eb0c45022610f8eff0c2901f6015861480f7312c6368bf518022c041e34057898e12d4277403f8a4600fc02b85d4807f148c01f908f09e500fe31185ed0b120a0c1fe8779161613ec01f852480af188c0ab8f3504be42848658345065a0af427983030c46014c6d785870b41014e3bc877f16161bdc4318361040a0ab4725403f82ae16346c2833b0aca1744167875b1bae086201ec5ab077a391a015c60f0056015c14580e1027e0f0c02282431b7205d413d402b8c1e00ac69b402da332468429d91970a4100ae015860f0c1202e401690250ade120c07081d509aa3562016c02b0c1e02e40d181750ee604fc239802d061a091c01d8be91876300c5448ba4805b0c24062402b8c1e00ac0168473018e0892016c0df01c218442d9402b8c1e00ac09f8ea1007500ae24b82ad0ee604fc23981d70c1200b4122903d005500b6156832d02d100ae19690790ca631aa004c271065e0352002c0110a950006016831d000200241ae8b3d17320104015803d000a08e43078d09026a1814306847d1a1a03e411a83b3092201f403d8c4d179a0224685403d807e00f465589fd18490026000831d00762c84140827d03be3a4c302870d01f20e141764001800200b4667803b063a183c66b8cdb09ba3014004817c800300b41ae804117320c7404d80cd17ee033c16a812d0002014a04dc23501350336306860f1a1a0ecc684409b8c1a3432029c2d514ba2fda016cc5f190a0c743068c83046a183c63e847d17220334015805315c2001404d8c11007a04ac248807d00f630fc5db85e7005a08e40448c80805b014c16a802d17dd026e140831d0c0a2b842a782930b9a18cc217809a85270c7409c8005061909ce2ba911684c7011c02041a989820cec08440118022068602782a8802300440d481a10bfa130477d41a18352138432e802503420b8429641a9804a2d942fe84e1079a163c32e848b091206a429485390bde14b20d0c4c90a5217d40fb418da2621dec7a54025804a18b40c68ad1059e17e406585930622237c02784b7045e23920c6c0250b26011c0c685f50b861974717804105462b6a0c6c593008e23740c688e51fa2068446f418d804a164c2f085e311c22944452402584c623941ca826311ca17d413988dd0b26231445a85f3031a0a4c45285e306061c048aa854d0db2237c79b80250cce112c22783a511a6130425d8d4b19f6183c6a342938bea18a42c9810511c21784149418d918a098c47282730b2e17d42c9818d114a0a7c2f08da911c10a7e45a85f511ba18a42c98293a2aa153446f841b024e176a0c6c8dd116a17cc462859305aa178c38091550db2237c6068025040a0632139c263009e2392132c30304a207ea131c8c50b2601a446f82d9028a35a4469855911690686321859311ba136c2f58e8f0c92234c3bb857d034108c6023834100d21ddc2fd422f808e0d0459841f98a7a07da0cec4c1094d04ce3b8877f1b05044e3148e2f0cba170c578838881b71ca43b883748143011c0508f0e817b058c76e40b38b0e3f0a050ce3320e1001e12c82cf04c607e400382931965023e25d843880bf0b2476980bd1965011e02380b305920284047862d065a036c84d90a31dba1f4c11785db05663b2c02f40db808e02cc16480a1196502ce050808f008e0cd419680b31e6a055c62c81e11b0a0af406d84f90a7a1c341bf83790c8e04cc0ce8961087223ec4a0895d12ca002c70c81130d96083c00cc7790d922c2c00c419d811e0cd42be84bb1746250c4b589351bee419a099c3350142023c023819d12d2240c4b781ef129626142be84470be2083c36c872f14e2138a06dc1e11eea025406d896912de26040f7857d046238246ce40db81b6295c4a188ff12ee12ec09940db97460eec4b189410af21eaa059c0b30142011c19682590202036c8008dbf055608a615985a50253431c65940db81660284047832d01b6183c09482b3063104a602380a107e632cc02380b301b6183c19682590202028418f831d0572031206dc04702b6096405980a1011e18b419680db010a04a41f98cb302be05c41678b0305ce0efa094c62d0bb642241598a9304562c0a06dc32d008e023c05080b309b218b42fc80db056604a41328403063104a6196908902e23bda02fc05f0e560c6206dc15b04b218b41f98cb302be0b3c7b0842d0f6600a41b8812481670cb402380a10166036c12c81010c5a0314170822918b20fcc10e82b30b2204a206dc2b91b72036a114c15f04b2056c316822905720acc65982cf0fbe00a42cd836f160508a612c80b304fa05c4086cef70109040615d89f281670aac1598f6d16522ae465940a1808e023c04bce2f0b860d2402784d4811f011c196829e808f040402389e3011e109c260844514b23eac13984a8811f025c198810113c627a42f0808f065a028473d8ed701aa12cc05390e520b60d0c0c289d5001a07240a2898f0bda344c464815502a602ca050c331012e2e2c0474097812e023c19884c501aa387c70287391315025e047810113c6) (ReplayFast.packedGroup 6 0x160445c88bd0bee15ba078c8c1000a005445785e30196234402380f111e61b6c3b587710daa03e637b821281e300544578303057e00142f1804700b23ecc0f588db05c6435c73d4015819603e400a88d10127024c3b28d6d01961ce44584093800a032c02386db22de232c7d980d4802b03e407880cb000a011c32e85c3020a17d4458834d119604bc36d80d50eda1dac72f87111dee231c00a81130be604843b080250492105c04983970a2e11ec67f82f908ad03e600280470672010432e833900ee0014023804101e203e4320860f22a103e607e8339059239a4192833900ee1f4c79191510c1a2efa078c005008e039406580f9072a04bc07840f98966032c00288d1098208bc46440f58646003433380d481e3131406a40e58672010419c82c90c5a033e32e800f0761032e002804701ca03e40f082c322a61c1c06580f50c6e097475b876d0ed61d9438286d51b4e36c42a9855b019e123408188950cce228c01280f11b39040e0238da71b62094c8a986f5060a07ec0758206819f001402381e101ca03d431b87651b4e36c42b08553049a0b0c75b80cb22a61bd407c80cf22aa040c453830f0305040e0f0800501ca03e48a986f501ea0b0c75b80470c6e1d946d38db1049a154c2b080cf029645543b586d50eda1c14065830f06060c140fd8f6f06c207ac1568df10206453c0c1806682073e9c1cf40cf800a011c31b876b0daa1db438288a90606366c0fd8f6f06c2033c07581eb055a3df46f883f111ad03d600280e503c2454c37a80f9061e011c07a834d04aa040c25b86791152029c11c86d10daa369c3b588811b61040e18780f5069a032c3338255000a03940f091530e0e1bd436c82c301f2011c25d88a3060600941b082ad05ba019c2f9854d181a0bf47798205089e311456a40f58b86032e00280e503c2454c37a804713d603e445787a10f3a03d447491550a9a063c210841f04661b6c7c081030afa032a119c30305861dac3b286d51b4e0b946d8825304a103d61ee81e1000a039402389eb01f222bc181830f06a213642fc8b5519ee21fc07a8ea683c303e4002889f03c2030446041e1861e078445b818396ca060a0f0c0e5061e00942e1834d000a118c45c866708e103e64f18005008e078421380f900f208cc260833d14b201042e18651095108ce00280470db61d946d38d6d1a7a230207cc00501ca0b0c02389eb03c2109c31584c1088a29647d585db095e051475c857901f223ca0f0c1e101ca040c00280470db61d94187835104662304841889d067a0e42119cda71ada00140238d3c82070014023807913d623ca072c0050bc20394081823313c623cc03488ea846703940f0c30f030719740f1410381ca00142f185e1115222ac0818105115d040e034800481cb00142f185e1020603940c1889f11561c4c2ac88a28307001408180e50b7616d4023830f20fe14fc1a885e1084e278c44c862b0dba176c1be8126820700142f185e1020604144554103884e18ac2fa81270bb603e6187839481cb00142f185e111e6278c45740cb8e26236a05ec07101ca011428582410b5d014e1028646802315c40ce400580a602f400281e1000f18b407c40058ae6014c05e8007095600142f680110bfa032c7478563083a040c28380251b1a060a065ceeb09ad02f627080070956014c2b98011000a032c05e8103800a17b431085670eee08ca065c4e100a615cc0088005019602f628380bd1dba158c0a281028197014c2b985c70b72004400280cb0bf217dc2fe852d0716068c2b140cb883618b400880050bda032c27a82cf0622158c20e85fd0c921de45858f37020e136443f4233800a36bc2c38024800f08cc0298a510a0e00442b980050bda078400384e1004a161c32287791616434400285730bda00442c386450ef61c2c1e6805304b2103c7e180a9071e0a1c15882b3196611a42e88e7285630814029825900221b9c66d90af09b10a1e0548205055a0a1c895857e84670cec029c57300220014298823321321bcc02983610606141c2f682c31ef215fc1a882b3067a333a029c0050ae617b429882c3002208cc7bc857f06a20ab4158852d0b023894377824d054a014c6de830304f20cf428342b1800a17b41618f790afe14e432385f7040a043c180835f0c323914242903f15c21b72119c5730a620b0c0088351000a0cb415883590466218c58587791c6a0092158c32d00220d441c885310ae600142f6857f0b123d2c3bd86c91bfa08141584233840a0ab411982b18c8e11a2119c2331e4d0aae1b6901f0c310aa62668303098d0a8e27783030c5d047e19684c1023d02e605c911e853f1364218401ba11e006c23d8f8b05620a7c0ab804721c219ec1d18f0f0eda1d943828d6d05460aa42be90671b3a0de404a870d1ee90aa6200892e8547241439c892880370a7c15182a903c223f400d88fa8553031c14f85e3008e078433d8133045e1b5c37b821312110a8e870829f1206178c0f08ebb12510a7e72483490a76151412c81570cc636140f085ff057a17442ee84e5060619942938e3516821dec083870b1f860e3c2868669090611d2149c2cf08650a2e19d816880bf017c0f040e185820fea06ec0e101b9085e300821684e30cbc1754057811e015a00bc33d002d08061e1820083cb17440f2409980e6026212fc0470d11)))) (q (q (ReplayFast.packedGroup 6 0xab40c34055802200244d180171252420c50880591f62191c50a86711401005e02a84b3010e1d946d38011008e00244d18b1b002e24a2043c0110012011c78786db12d2278c5084017802200240338033000a005c02380110012268c02a84b3110a1dc437b87651c761dac36a8db104a63c14033830f1082210c0a58a011bde16e4211826512d201de19e818280ab3bdc03340338066019c0c48011008e00240d68a0f033a05140b289a28067004400481ad141e00442fc80470012120c2608ec303ee0de4294872d03f2284200bce53141d004606580470bea041432e80110256438483680d513322674482807906161f1a008c12b21c203542fa865d20da013c033810501960b0c2f980470022005c20e80db0e82398c58d8924802f282c8418922802312dc33d908314150026008833b04b20404321801701fa18b400485db05663c9c04380550036032476e8d6b017608ac373870d1bcd006e159833b0c5a176c02a8259020228b407c86830dcd00263218011002e0cec00483f30192098a00bc017018e004200bc011211e005c3bf86f70ef21b5400880090036023c02385e304260c2a00dc0170eee19ac004801b008e18da00dc0090b72178c4a08961168a257200bc011219a3ca400d4011802e035400480330ec601dc4b0895d084e13040088005150e394c1e5806701223eec4b24091898217dc29c827f03ed00460c4801701aa0024019876300ee25844ae8e350efe1bdc321804713d635f464d83bb028a0c0429e801080ef035403480088067005c06a89410182002200bc0d500120cf400b804700d201044ce862b08fa3e6c4f180ad00f2176c2bc80331209005e06a833d0012051c004804709663bdc03385ed001201044f590370b72178438a801713c612dc5054017975e045423d845500090026004833d099a0024196801701aa40dc73390990de60b0c2f685bd16163de4272863f0962131c1548271181a0c141b082550566074410282270cee191c89584bd015213ac2c08128802f0cec004c6430012005c03b8259211e423404880c91829005e00480d513c6043c272859104aa0acc0808279003a07f400b80c50886256c1b783810bb608942eb82f083070954159827903fa3b2c00e81010bf209b40c1821d054a44ac1a881bd036e10c20c1c39b0c8e14e41128182821f13342f686490eee35fc3bc8b0b0ef61b2458d866d075a077a004c4cd098e0afc15485ed0c7e12c40f080d500123de41389099021e13940e881cf039a1bcc102859104aa0acc0028361030e04041138677074e106468d41e1898e133432182590202078c2728f35056642243ae800501fa09e404e83cb0e7213440f080f500cd078e26685ed1e961de45858c0d09f6077e10281de83c306243bc87771616385c7a08fd71b1a131a0efc6470979075e26c8d3e83870fdc27b4125824a185a0d0c1db17bd04960928618830f307c15241858b1e19742fa8652804b070401280b5069d02f657c80830b3e02f20c1c61904460bba0c0c02703d105c65f8860b170505ae181876b0ee21b5437b8f6f06c207ac156908a82c713cc1cb84ec82bf0e5c8cc412f82fe09dc0c0412b81960682094c3930821049e2aa8a3909761d52086c4c5014e13f4574828881db0acc89340cb8bea04142c78e2f019603b425284cf02ba05842ab8ad70c52130408684cb0e3e001432e8baf0a6e16c42d6861103b2308c0988234821b09a4135818681db1304213858f1ad2410c1ef827501a7256c22240cb9c5e133c2c78427098219745d78b291f421114069816b0195034e6b4904307be3eac41b895a817f0ddc7f340639c5e02fc007802502ee21fc2218c2b18a234e45fe8b9d0dc6018c34b8d2d0d0e32ec1da839f0a720aac02d8cda80e701cc00240bf90fe009405f8c5101a634d45fe802b19ee30ac1e186e31f2e1a5c60586870476336c1ac8d0b02ea0e7c5ce40d3817e00140e38c2b18a203b469d8d39075e34e40698d2d1cea1a9a069c12b202a0eac2268716817f0624039cbe1004a043469f80730b4a16640698b73017e0a8487b407381a6075c0398dbf20022ff409380d31b7e40047c18442824f30ac69c82ab00c634b2086c0d31a7e400465b8dbf0b46172c2ed80be81930cec32e8259024e032413e8171021a032409381630cba183c24184d714f5032612c810102b618b42d282b9019204a46f9842d15a104a6136901881930ae412c8101018a0acc6b0812702c6057c32e80050252181409782cf06ae0a7c064412f824e1974316872b001e0432094c2b30b4a1974094412784b2040432e880b1b7e4004114411385661b1c15283471bcd042612281fa81f302fc17f8c1481eb327c1f1912b06e22df2078c4b3021207ba065cb8702024002064c18909b62eca049c4c5014e09f4064825704b61bfc1448185030e054c7d040259592070c0024015884e3e2c89c9043033a117c0934005802a19742e180cb000a0d340f1828301e900160028015008e19740ef401581e200940498015000a178c02381330dae03e200ac0f10126001410f8015115203f61ee81a2804b032c45880fd0e1a3ecc1bc8005008e22cc2be916f09761db43829067004903f60788005008e01e407e88b9166a009207ec62d000a011c36d87651ada03f4168847e81fb001400a889f0bc62b4445b8e0b1fa2) (q (ReplayFast.packedGroup 6 0x3562045c4c1003d00ee01d848300760324169808a8193032454b81f30f75032600f84c307ee013c34581d681170b84402403b809e00ec002801f098a130418b801b06a22ecc50f8072807704dc01d8e1300cf186c2d3887c80773e84064401f807600140f9801f1ab2126404580671e062c8a033c0d5003f00ec00f81371ab1007e027803b003e006c1a88d3e803f00ec055801f21ee019a06ac4830931019e02780051a7e3bf40c8403b807612640e981d50a3208b201dc03b086a122c100801b1ab2105c22c80d08077356401d854709120ef455f843e8077013c35d865f000e06247ef841903aa038c06b8499090635740f784b50976019c5518de3170200ec5d28be90b0e1dec14283e681a72a040158abe81a3013c63140cb84ea4492064c6b5000901c60278350808b01c402240c7809e0d44315859100ee1b747228f7b022503162c880ec816317b405881fb01c21b442ad8d6d0c8902c62f680c50eb2107405885c50eee36ba062c5ed026a3cda05dc33d003a060413c810105360a22056c60f07d90296260842722e605641bd809120520f7c0de85910566449c6de805901a50286112814f0c2902667d98118812f013c0d1408980fe159200cc20f058616241278e250dde00643bd4051897612d42af404f809e0142043c57d0af2001c7d9807880cf12ec25a855c80a301442e14065882a20b2030cebd080e1054204405f814e07d2028c58f0cba17d4717806100a206140da80670916122402f8007098a05fc0528065029e16b202fc65d0bea06142c783e500bd01ee044843b0b6e1432033c65d00c217d40a88e2f00a206d40c2858f00be105c0d9405180ce01441a640679c5e032c1a584d480c3018471780cb09aa06d40c28aeb098a0186065858f0cba17d471784d5030a019c1fa852b0a92151c0da81bd0376041404382db012e3f7c2d38061019638bc32e85f509aa06140be832d05b611ec0c481050c5212cc21b84f5057a116c13d824d09be08d43978d7f02620c4c03d40978cba122c0b940879c5e06d40de81bb030a062432e858f019618a4308851d0936048c6298bff186a03ac07f87590d2e1a1c5ba8087011f0274135822b146a0f8a043caab15ee25fa037c5390c8e0e6411e861480cf14e42868fd5076e391a030c333013205fc2458fdf00c1017e19e817d0146054424584890e6e0182028c0cb0037025c19d801b219a055c7248cb30bba014402f8067028206ec24186a102fa17742e8825902b60cec316809d05261fec1b8870d0aca0494346901d20f1019e00d90cd1966014402f8e49211e055c19d806702fa03440e08bcf08ba090c1f040678bba174472482590676019c1f0827d01a201bc863853d042d01be24180d880cf174486682590676040431685a50b3e0ae42ec90c704da036202fc33b1c92423c12c810103a606ac0b4814f236a076c24490c680a3006c8668cb31c92423c19d805f035605a48da805080bf006c7248157219a32cc2e8908f16863dd406881e50c8e177412c862d00be07040a084831572184c3509195203a328c2cd83e080bf096419d810102b61ffc08e84830459006e12c833b0202001403385d109b2006c02f80c9063e3a5c55c8ad306562eca02fc06705921744002805f04b20cec080862d07e60acc3ae908907c20a2c64f809d033203d4495401b80be096419d810102b62db4800873700360324305848507e5006e00282590676040407c801b06aa2eca033cd851966032400d4055868a18c2020c5d503ba13ca01ecf59000d00b62918007005a001401e8f8b0372144201ec52308f600f4315802d09b601046ac811b035e30ca020c4db000a408c5b58737098203741a88bb2805b148c28d8007079a010423d803d02b200b45b587372086038c2ba91a1012246642c1828d03ce0814895853a805b148c020847b007a056401680550916410c0a78c0880ab056428d852300de1304726809102be3512016c47b007a0564821802d057605c2016c159018a410c08a81712342024428482ad056a0c0c01640418a46146c0038f8b0a221a148cc850d1d7a0cfa01ec0070a2207bc13340338baa3a4430f40179d221d7c2aa4011879a0f3c5514009880621fa003c0070012144c008804f00cd004600380090a2604ac00380090a26004487080d48023001c00485130cba001c27580090a26112431484cd0bea41b42728671097a1434323853903ca13d430984292059001e00b80d506760044004800712d2178c00b80d5008e03c4787816b1345001e00b80d52182004400481ef002200244d180110012021c3b28e3b0ed62c2c36a8a0f008e00cc033800712d2178c05081fb000a28046f785bf048a3cda003c017000e0352019c0110012283c00b80d51082210c3b28e3b09261d3c0a283d507ae00cc16282c7057e1ab44b481891db900ce0088009141e005c06a8047032e178c4b4833922a203940cf860f0081005e00880470012005c4d182c30066283c0f7808701b61d947318e3b18c20c4a019c033000a056402a80110012005c2c8803d010e1db472f91391402024450a82b30a2e08140c3403d806600140ac80110012005c2599041140202441e58a15072e160c01e8fb90ed900f60048011006600140ac8091227201542c889a3008e1b6c508870d0a7a016401e81eb1b7a04544b485e30636) (ReplayFast.packedGroup 6 0x379c3638df104f2028c003817b0f46106c1ad4055830e3404181863c805f14e429485990b4a14f4016801b046218342d181371c4a1dec72f8515040a00bc2b58057054a0174002818700aa0c0c680405d854a06240384057803608c400687850c6100be2948e250ef6397c28a87771afe1cf43bc85e90b0214f402b805d019a3d0c741832f058205340a584a320fe07b42f285010846123c058802e80bb17fc3c2850e80af14a4712877b1cbe145410287530efa1abc29c85470c1616942cc80c50152015c02e8005039a065202ec2a5018a061c0db8585100a058a02bc5291c4a1dec72f8515040a0a9406285e90b0218342a385490c160334002810b016a06dc0a1814e805b006c016864d0caa12b42aa84ef0abe16042f490591c4a3d8c2f2832f058200d402585c90b7a1ddc3bf907f06d603bc37e86d51afe1bdc280831301020994017402d80ae00b4712825f0aa61ddc4bb8c5d13d1015e4bc81210bc60e844dc402d8bd216040238ec104be3d6a013c02713c6018c06e805700ba019c01680e480cf006c07e807f07d5018e0138da90a6a015c7d98215090a126c2b84057804e3064071802700ae017615985911f66150c1a387c30831015e01389e301a6037407580e518820362016c0d301d60c0c07081510d85009e075805701a6009c00d808901fa01fc3ae80d90b1a11dc07280dd1882038a013c05701a6038401680d500ba1094241806301ca40447ac82b30b22120c2fc800702820f3c4b8800500ce256c041802708de1b340c340678906109428680830885018e02e8483084a015c0a880e101d6034c18186c301ba40447ac80830a19017601680d501c2189402b81510252034c2f280eb057e13a407185f30cfe10740038f010ace1314053806103d61cfc28686c7013d00b61ee805d01ca1b04016405d80ae0f74260842702a2038407580d306061b0c06e82990889015e02b805b898a00da02bc05701c2016c072824f01d60b0c09480070af601740ab8f8b005a020c06a84250d42143408380dd0262083c125405d80ae120c016405b80ae0cf487280770059015e16490f50035014e07c800280a317842f1807a808b17b404d4019896600640038037814e0cf4190809300ca037c15c805b00ba0d6c01b90648033011400d84b307ca12d425d8051028218bc027867b003219b40298554809f0acc12a80ba809b0044551858708ce005a022c4b3004b109c52c89e3088a3eac19e818106f602ac77b812a804719ac1a086db02b645bc0038dab13d2030416c8977028a029c19440138026006c0ea81d3098a003c011902318dd008e0a7817902ee03245ef4013898a003c0098443091205e40bb902303a607540a781a08027074c0ea814f004a1314007804d02da05e40bb843d009e042c02283bd16e6000c00980570e56422403180230239015e8ca90c68027074c0ea814f02f205dc06790c705d2004c140404f898a01d40e981d5029e05e40bb8419034101360ea81d3029e120c808846f111a142c41282431529008e011820304322ff46288cf71942013465a4025898a0092024ce391e520fe2012c1a503aa074c00780f9029e14bc2419011004a1a8201dc5d501c6162476d402598de02f2009c44102da016c123813d1cd216a40e486050c1a11f41808b7309ea316c8da86330ba60b342d48b730b3e0ab401281c71bca03fc323828f0092001c0098364804b0a542ec8647052202dc0248d6321520f22009c6f50de635b4009401f800e050433d805103ba015a009ce171752056c25c8e9101c5000e00f84c5004a00ec84780030026356424d8066804b034415980248073013c01c402d809e00b203bc04f00ed0056027801481fb013c07e4165809e0a7a0afc04f033900fe027803e813f013c04f415b809e063a0abc04f067d054602782de810b013c0424141809e07ba007c04f001d04ee0279090826f013c32f4131809e195a095c04f09b504a6027864a824b013c4874123809e279a08dc04f1435046602789328227013c4ba410f809e26aa082c04f125d040602789dc81ff013c1a740fb809e0d4a07cc04f09a503de02784d681eb013c26c40f1809e26d2076c04f132d03ae02791a081cb013c29d40e3809e148a070c04f0a410376027919881b3013c28d40d5809e1442069c04f0a1102be027896e815b013c4fa40a1809e28c2045c04f144501ee027898080df013c52240258b220a0c6ac803b0312007c0f980250a8e0ffc5d2806f07ca070c3a18be9053a34fa037cd59004a14e42c8846c804b16442d64013809e000c00f81f30906122c0078489002617dc323853900de028403d87cf056e02ba009c04f003e1224007848b0116120c00d8003007607cc1dc80d103e2004c548804f0b22053c3038577016a3a7c09d8b1501ee0092009c04f09161314007848903e2004c2c8843d03e602b40a78577047e02d416582cd054e09cc13081ca815b16442d9880914ee2dac1798683054d004e2c881f30c22182405685b3101213d4184801311dd000e00f81790076074c0ea814f02da035400184f1064e05dc84480d0800700ec0e981d5029e034c00f80d90c3631bc0bb8179082a083402d800281b308dc00f40d58076074c0ea814f003e05dc0bc80d5101209f206ac04f01aa007c0b6817901f62c1206ac01b0193013c582403b8076))) (q (q (ReplayFast.packedGroup 6 0x54c01085a918de01b413e828105da095c1c282028043055c0018011098a004c0be8155215203e400d8b730bb603fc69a40118006000400e8021005200441b98156802300a42c8802100060044363817502de09ba008c003005200ac00d832d004e005413b8033015200dc0088006806f02640d381b102fd0046008802504161c2c20780358b42292c5514033806e0312014c01b002a00840158003004e000400e80f90cca38e43bd87770e16385c0198035000e00940148040806b029c0328061006a03fc5d0403583a60d9c08581db08563e0c121805f041100ce010802b010a07240e9801f0126029c03281da803f000c01380150036199471c877d0cde007c271402180420004244848b08f600ac001801d00661214245848903b600d45b58fdf018a1b1c01bcde7183236f201ac2551f6602640538061041a37c402f8de7038a44ac0a98b1c8067076c00d8003002a000400e80f9005a029c03083e90a1a41dc07f8221031619d2016c003004e005400d86651c721df4337803480430004244848b08f600ac0018027002a00740108155005a076c12d809d04f60e7428686610d021df43378033006e29d40bf40378036000c8158035803e137a019c0b701d20312016c48b0912076c015801b00060004016809d006603e40468d3b16aa007c12d840480670554015801b000640ac07c801f1a7500b613080b71cf900ae016802b0036000c0138015008a19243bd8031852e1c9c01b89e3009e001c019802514961fdc24e402d80560b540c4801b0006009c00a855d0abe17ac52d87770efa385c337862f058600dc4f180190ce6013c00384ad006203fc019857b17f60e0c0c683d1177900ae19e8027000600542628007008a19243bb8e170ef61c1400984b30056157402189e3028a12740be857b012a453a015c015004e000c02286490eee385c3bd870b00533a4402640258abe292c2b6401b8006006a00ac003003600a400384bb008e3cf43b28d6d004a000c0138a5b002a277a014c047098a00047d9802500060074013802900461dda014ca5b1c6a29a450e4025843e009a00ac1471359000e0018027004a12ec00a811f1e7a1d946b680911751005621384c10002009425d862b004e04547c58015000a11ec015816102ba0b2c589850d11222332012c029004a15b401f8096804b009427982c1004e047c21384c1008a188c01a91010b7a09c418185d50de62c2c0e68c4706c2001410282ad150e02942ba8e4a805300a4012c4c1004900a6014802d004e001452d877d0d5e1ddc6bf81110c5600042138f8b02be00ac0a282bd062a064c318402d80520f940008159084e13045d7844514b200b4305847903fe042c097402d884e13043158baf088a180c073402b8c0613d2013c02b07ba00ac0008027008e00740ad8571060200b400281cd01b61bdc1b1402d800200ac00e85710906109401690cd00ee12147ac849a805f120c21290111eb20de48338006805b0004015801d0ae20c04013815b096e120c2fc8047003603fc01783d301b60d0436f8e630dee1c1c016836306c23edc31c81d10b7e171c3b28e3b092a00e40768337024900e60a281c908920bf417d81070b82089c70381bf0d4a0e3c05486cf08260aba017c027021e04140808719210602bc4f1808a805700a401380470056040401786d10daa369c3b5802d110a3e0400c80ae805f00ac087802902020b0c08d8027008e0004017808b0af2178436d91551d721d940ad814502be04540c48103015d00be013805913c607ac01c80ae805700a40138047005e1ba473186d50ee21b6c01d802b01b615f4001815a8077009c0788123014201644f181eb022600e618187a4805f00a40138047005a00ac07881231b622c6c1268119056600bc00384bb1e7a1db43b587050daa419c6ce8379012a1c3413d9089014207ac19e85e11ede044a017c027008e3ecc01c805b014e09ec028815b022607ac06d86d71edd00b601380470aa615f42bc80871b62001c7d980ac8057009c023819b02b6130401c800709760f6a014c1a90035000e01c800680030004014805310ba14bc28e813918e1000600182f5005601ac2fc802d045a184c2a3833d00ee076c051813b000100b6241802b8052014a001c003005600b409e813f0c3500b67ce8e690b6500ae001802903aa074c02985f900fa08b2001c0290006014c07a806b03aa053a014c3dd0982109c001803902560dec2b483df005200ac2a3853d226500ae30d84891c8d00a61ee800302560dec0ac8f8b005613047c586110195007600e80270a52056c25b802d0c1600a2016c02d003a009c0ad860d0a8e152429e85a50b46006c19e80ad035a00140858a82805b00740ad853d0a7200b4037807b004e056c25b804700a218dc3b58b0b0daa006c05681ad000a01e48aa85f102123cda016c027096e182c294802989fe0de40ab401d803a00b430685390a7a182c2948029008e0cf402d82f7000e07ac8b78e27024d00a619e84ad0aaa16042f486450ef61cf40ab805b05ee0de400381eb0af6140a00ec02d0c02183430585a50b46087c00e833d156e3e6c014801902ae016c178828906de001c2eb85db14962a0c0e480131de2059401d402d8a5216642d2853d0a7200b430685490b46006c118802f09da048419781dd15621874002825500aa) (ReplayFast.packedGroup 5 0x4c00680030892009c00284ef002218bc1518aa306d217b409a8f370b0e073c0258f7f04a61bba002c003004e109424180050b7e1e8c01e40058002003c00e80030ae20c042418425004e0a5c7338013002e196c2fc86490ef22c2c0028e07071e006c323820510c615040618f59003100160008027001e004c3248779161600740018571092e46541808483084a005c32d800d000a041c08b82fd128e3a84287805903ba1514808810d090a408405f401b980e000a00ccfc3000d005e0138013001e15ac000801d000617e431885ed0e721de42418b0b181a3cdc10281070c4e0f647034013801a00140018e53000200740098047004e01a400b896b1c6a04cc3bb8e630cd6008c2598884802f009c0608013804e011c007821f12a627542c380130eee36bc4c7401380020074335821b0045003e00680051ca6000a006c00d008e004c007800d004e000400b85a30a7a14e410881211b16165400340178002004c23e80158ae2000a009c00d004e000c000801d039a04cc37b83a906c5003e0068027000600040238d7d026611940a28e630eca34f48b788850eee001c2598ee3003a008a006c027001e003400884650de60624001865b071a004c00b80270006073400a40178cb60e3406385fe802b062413880c70a89004e1518c9a8023044419784ee801f0034013855f039a15ac0888b330c610036000848d003a000c2b88189092e36fc03880f516bd000e00d800f00e2003c002800301ee2d7c001800f01ee004400680131a7612d404c8006802700340bc8177211100460018015004e157452d877b0e161ddc70b8011009a001a008c01b001e00340388098801b000c00780f7000a006c00a80fb001a004430f80b915450036002800d0172173a008c003004e005400d800f000a00040088007098a03dc3328e390ef63ecc07d8ab102920cb462881670062024c0538f730b521bfa008c0150036009c00780050006009435c80270006005400d800f000a009407d80f70c3e2d7c0ee84ef0022006469d40118006003c07b8b55000205b40bc80cf01e601ca007c011098a00ac0008003003a004c0bd800f08f600b424286c716d600ca007c02b002600440bd800f098a0004001801d02ae3af42868017090a1b1c63780d70065005e009832d004e000c00a8011098a001c015801b0092009401a877b1ece0104385801680270044262802b0026007c23d848b091207c4016401f800603e400080130b522dcc2cf8011098a023c01040138002000c00880f9002613140158a7b0c1e00840ab81d90456346c5b98ce30bb60d7400f4021800600442628013001e00ac000815702fa)) (q (ReplayFast.packedGroup 2 0x60048001000600541ee801c801301c4000800308fa03d45aa80088017000c1ee8027000a000c21284830882055c7ac84b306f2001c0068aa30b9e002c3bd89e300ee127c3fb8526801b000c22480270b0e38d43bd877d1db61c14385866f03a2073c1f780b31112137c82483ab0e361202002c017001e) (ReplayFast.packedGroup 1 0x300ce002c0028003004e0004096842509063d64220800709662e8c2be804722de1db4382802f1349))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25787 : (runProg 6 (evenMask 217) (s25787,get4 s25787 0) p25787).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6137 := (m.poolC false [9, 33] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h31 h32 h40 h47 h48 h64 h74 h78 h86 h91 h96 h103 h106 h112 h120 h124
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u120 (R u117 (R u86 Z2783 86) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s25787 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4328 u91 91) u103 103),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u86 Z908 86),(R Z5662 u103 103),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R Z1971 u118 118),(R (R Z7169 u64 64) u74 74),(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u124 Z3083 124)⟩,⟨⟨(R u1 Z192 1),Z4690,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R (R u86 Z1128 86) u118 118),Z6074,(R (R u86 Z1128 86) u118 118),(R (R u86 Z1128 86) u118 118)⟩,⟨(R (R Z2266 u42 42) u60 60),(R (R Z7458 u31 31) u47 47),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,Z3372⟩,⟨⟨(R Z464 u42 42),Z5206,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1394,Z6394,Z1394,Z1394⟩,⟨Z2582,(R (R Z7720 u40 40) u47 47),Z2582,Z2582⟩,Z3671⟩,⟨⟨(R u78 (R Z701 u74 74) 78),Z5407,(R u78 (R Z701 u74 74) 78),(R u78 (R Z701 u74 74) 78)⟩,⟨(R u106 Z1740 106),(R (R Z6705 u47 47) u64 64),(R u106 Z1740 106),(R u106 Z1740 106)⟩,(R u53 Z2817 53),Z3966⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4398,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z969 u91 91),(R Z5741 u103 103),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u57 Z2099 57),(R Z7237 u64 64),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u86 Z264 86),Z4938,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨Z1174,(R Z6137 u74 74),Z1174,Z1174⟩,⟨Z2332,(R (R Z7536 u31 31) u47 47),Z2332,Z2332⟩,Z3425⟩,⟨⟨(R Z545 u91 91),Z5249,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1487,(R Z6460 u31 31),Z1487,Z1487⟩,⟨Z2661,(R Z7762 u64 64),Z2661,Z2661⟩,Z3735⟩,⟨⟨Z736,(R Z5452 u91 91),Z736,Z736⟩,⟨Z1815,(R Z6877 u64 64),Z1815,Z1815⟩,(R u120 Z2895 120),Z4119⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4509,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1008 68),Z5837,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u122 122),Z7300,(R (R u106 (R Z2185 u74 74) 106) u122 122),(R (R u106 (R Z2185 u74 74) 106) u122 122)⟩,(R (R Z3209 u118 118) u122 122)⟩,⟨⟨(R Z333 u103 103),(R Z4965 u91 91),(R Z333 u103 103),(R Z333 u103 103)⟩,⟨(R u57 Z1242 57),(R Z6222 u47 47),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 (R u78 Z2381 78) 106),(R (R Z7622 u40 40) u64 64),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,Z3503⟩,⟨⟨(R u68 Z592 68),(R Z5315 u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u78 Z1545 78),Z6544,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u120 Z2705 120),(R Z7819 u40 40),(R u120 Z2705 120),(R u120 Z2705 120)⟩,Z3787⟩,⟨⟨Z753,(R Z5498 u91 91),Z753,Z753⟩,⟨(R u68 Z1860 68),(R Z6945 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u57 Z2922 57),Z4232⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4617,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1065 117),Z5998,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2222,(R Z7428 u40 40),Z2222,Z2222⟩,Z3317⟩,⟨⟨(R u68 Z378 68),(R Z5006 u103 103),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1305,(R Z6316 u31 31),Z1305,Z1305⟩,⟨(R (R u48 (R Z2477 u47 47) 48) u64 64),(R Z7672 u64 64),(R (R u48 (R Z2477 u47 47) 48) u64 64),(R (R u48 (R Z2477 u47 47) 48) u64 64)⟩,Z3582⟩,⟨⟨(R u78 Z634 78),Z5355,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),Z6622,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,(R u53 Z2735 53),Z3866⟩,⟨⟨(R u65 Z845 65),Z5553,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1917 117),(R (R Z7026 u40 40) u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u57 Z2951 57),Z4280⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4346 u91 91),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z926,Z5679,Z926,Z926⟩,⟨(R Z1976 u118 118),(R Z7185 u47 47),(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u124 Z3088 124)⟩,⟨⟨(R u65 Z212 65),Z4706,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1141,Z6094,Z1141,Z1141⟩,⟨(R u124 (R u106 Z2282 106) 124),(R (R Z7476 u40 40) u47 47),(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,Z3378⟩,⟨⟨Z499,(R Z5214 u91 91),Z499,Z499⟩,⟨(R u124 Z1435 124),Z6406,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z7736 u31 31),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3683⟩,⟨⟨Z705,(R Z5419 u91 91),Z705,Z705⟩,⟨(R u106 Z1752 106),(R Z6712 u64 64),(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u53 Z2821 53),(R Z4064 u91 91)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4414,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z978 4),Z5790,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7261 u31 31),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z281,Z4944,Z281,Z281⟩,⟨Z1179,(R Z6149 u74 74),Z1179,Z1179⟩,⟨Z2342,Z7586,Z2342,Z2342⟩,Z3441⟩,⟨⟨(R u4 Z554 4),Z5257,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1498,(R Z6482 u47 47),Z1498,Z1498⟩,⟨Z2666,(R (R Z7767 u47 47) u64 64),Z2666,Z2666⟩,Z3741⟩,⟨⟨Z740,(R (R Z5462 u91 91) u103 103),Z740,Z740⟩,⟨(R u4 Z1822 4),(R Z6908 u31 31),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u120 Z2905 120),(R Z4196 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4524 u103 103),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1015 68),Z5868,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2189,(R Z7342 u64 64),Z2189,Z2189⟩,(R (R (R Z3234 u31 31) u47 47) u64 64)⟩,⟨⟨(R u4 Z340 4),Z4971,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1268 121),Z6262,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u78 Z2394 78),(R Z7637 u40 40),(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3540⟩,⟨⟨Z615,(R Z5325 u91 91),Z615,Z615⟩,⟨Z1595,Z6564,Z1595,Z1595⟩,⟨(R u124 (R u120 Z2710 120) 124),(R Z7826 u64 64),(R u124 (R u120 Z2710 120) 124),(R u124 (R u120 Z2710 120) 124)⟩,Z3799⟩,⟨⟨Z758,Z5523,Z758,Z758⟩,⟨Z1865,(R Z6989 u47 47),Z1865,Z1865⟩,(R u57 Z2929 57),Z4248⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4628,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u86 Z1104 86),(R Z6018 u47 47),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z2233,(R Z7438 u40 40),Z2233,Z2233⟩,Z3327⟩,⟨⟨(R u1 Z389 1),Z5028,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1316,(R Z6338 u47 47),Z1316,Z1316⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7682 u47 47),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3593⟩,⟨⟨(R u78 Z680 78),Z5362,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u1 Z1663 1),(R Z6642 u47 47),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2744 117),Z3875⟩,⟨⟨Z859,Z5560,Z859,Z859⟩,⟨Z1942,(R (R Z7035 u47 47) u64 64),Z1942,Z1942⟩,(R u57 Z3010 57),Z4292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4364 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z938,Z5697,Z938,Z938⟩,⟨(R (R Z2002 u40 40) u47 47),(R Z7193 u31 31),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,(R u124 Z3098 124)⟩,⟨⟨(R u65 Z219 65),Z4731,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1158,(R Z6100 u64 64),Z1158,Z1158⟩,⟨(R Z2316 u47 47),(R Z7485 u64 64),(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3412⟩,⟨⟨Z515,Z5223,Z515,Z515⟩,⟨Z1464,Z6422,Z1464,Z1464⟩,⟨Z2623,(R Z7747 u64 64),Z2623,Z2623⟩,Z3719⟩,⟨⟨Z716,(R Z5425 u91 91),Z716,Z716⟩,⟨Z1770,(R Z6784 u31 31),Z1770,Z1770⟩,(R u120 (R u117 Z2836 117) 120),Z4088⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4472 u103 103),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z986 4),Z5806,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u121 Z2125 121),(R Z7279 u40 40),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3175⟩,⟨⟨Z302,(R Z4952 u91 91),Z302,Z302⟩,⟨(R u86 Z1211 86),(R (R Z6168 u64 64) u74 74),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2347,(R Z7596 u64 64),Z2347,Z2347⟩,Z3467⟩,⟨⟨(R u4 Z561 4),Z5283,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1504 32),Z6494,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R (R Z2691 u56 56) u60 60),(R (R Z7782 u31 31) u40 40),(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩,Z3760⟩,⟨⟨Z745,(R Z5476 u91 91),Z745,Z745⟩,⟨(R u4 Z1834 4),Z6925,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u120 (R Z2909 u118 118) 120),Z4208⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4548 u103 103),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u53 Z1041 53),Z5966,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2209,(R (R Z7367 u31 31) u47 47),Z2209,Z2209⟩,Z3247⟩,⟨⟨(R u68 Z361 68),Z4978,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1280 121),(R Z6290 u64 64),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2446,(R Z7646 u40 40),Z2446,Z2446⟩,Z3563⟩,⟨⟨(R Z621 u14 14),Z5331,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z6578 u31 31) u40 40),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u53 Z2724 53),(R (R Z7836 u40 40) u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3830⟩,⟨⟨(R u48 (R u32 Z778 32) 48),Z5530,(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨(R u53 Z1881 53),(R Z7000 u64 64),(R u53 Z1881 53),(R u53 Z1881 53)⟩,(R u121 Z2938 121),(R Z4256 u91 91)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4642,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u86 Z1113 86),(R Z6030 u74 74),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z2237,(R Z7447 u40 40),Z2237,Z2237⟩,Z3339⟩,⟨⟨(R u65 Z424 65),Z5045,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1337 u74 74) u122 122),Z6350,(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7691 u40 40),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3613⟩,⟨⟨(R u78 Z687 78),Z5382,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u65 Z1698 65),(R (R Z6662 u40 40) u47 47),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 Z2749 117),Z3879⟩,⟨⟨Z888,Z5572,Z888,Z888⟩,⟨(R Z1948 u40 40),(R (R Z7081 u64 64) u74 74),(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u57 Z3014 57),Z4308⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4376,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z964 u91 91),(R Z5723 u103 103),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R (R Z2078 u103 103) u112 112),(R Z7199 u47 47),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,(R u124 (R Z3102 u122 122) 124)⟩,⟨⟨(R Z250 u14 14),Z4931,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1164,(R Z6118 u74 74),Z1164,Z1164⟩,⟨(R Z2321 u47 47),Z7494,(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3418⟩,⟨⟨(R Z540 u91 91),Z5229,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1472,(R Z6446 u64 64),Z1472,Z1472⟩,⟨Z2647,(R Z7755 u40 40),Z2647,Z2647⟩,Z3726⟩,⟨⟨Z732,(R (R Z5443 u91 91) u103 103),Z732,Z732⟩,⟨Z1789,(R Z6839 u31 31),Z1789,Z1789⟩,(R u120 Z2890 120),Z4114⟩⟩,⟨⟨⟨Z88,Z4496,Z88,Z88⟩,⟨(R u68 Z999 68),Z5823,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u106 Z2164 106),(R Z7289 u64 64),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R Z3182 u64 64)⟩,⟨⟨Z328,(R Z4958 u91 91),Z328,Z328⟩,⟨(R u120 (R u86 Z1221 86) 120),Z6186,(R u120 (R u86 Z1221 86) 120),(R u120 (R u86 Z1221 86) 120)⟩,⟨Z2356,Z7605,Z2356,Z2356⟩,Z3495⟩,⟨⟨(R u68 Z580 68),Z5291,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u78 Z1532 78),(R Z6530 u64 64),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u124 (R u120 Z2697 120) 124),(R (R Z7788 u31 31) u47 47),(R u124 (R u120 Z2697 120) 124),(R u124 (R u120 Z2697 120) 124)⟩,Z3776⟩,⟨⟨Z749,(R Z5483 u91 91),Z749,Z749⟩,⟨(R u68 Z1853 68),Z6939,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u57 Z2917 57),Z4220⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4602,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z5982,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2216,(R Z7402 u31 31),Z2216,Z2216⟩,(R u124 Z3291 124)⟩,⟨⟨(R u68 Z371 68),Z5000,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1299,Z6302,Z1299,Z1299⟩,⟨(R (R Z2451 u103 103) u112 112),(R Z7656 u31 31),(R (R Z2451 u103 103) u112 112),(R (R Z2451 u103 103) u112 112)⟩,Z3574⟩,⟨⟨(R u78 Z629 78),Z5338,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u32 Z1617 32),(R (R Z6600 u31 31) u64 64),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u53 Z2728 53),(R (R (R Z7841 u40 40) u47 47) u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3840⟩,⟨⟨Z811,(R Z5537 u103 103),Z811,Z811⟩,⟨(R u117 Z1903 117),(R (R Z7008 u31 31) u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u121 Z2942 121),Z4268⟩⟩,⟨⟨⟨Z175,Z4674,Z175,Z175⟩,⟨(R (R u86 Z1124 86) u118 118),Z6050,(R (R u86 Z1124 86) u118 118),(R (R u86 Z1124 86) u118 118)⟩,⟨Z2241,(R Z7454 u31 31),Z2241,Z2241⟩,Z3353⟩,⟨⟨(R u65 Z431 65),Z5194,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1349,(R Z6366 u31 31),Z1349,Z1349⟩,⟨Z2560,(R (R Z7704 u31 31) u64 64),Z2560,Z2560⟩,Z3620⟩,⟨⟨(R u78 Z694 78),Z5392,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1712,(R (R Z6672 u40 40) u64 64),Z1712,Z1712⟩,(R u53 Z2758 53),Z3883⟩,⟨⟨(R u86 Z897 86),Z5580,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1957,(R (R Z7136 u64 64) u74 74),Z1957,Z1957⟩,(R u124 (R u121 Z3028 121) 124),(R Z4316 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4336 u91 91),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z914,Z5672,Z914,Z914⟩,⟨(R Z1973 u118 118),(R (R (R Z7171 u47 47) u64 64) u74 74),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u124 Z3084 124)⟩,⟨⟨(R u65 Z202 65),Z4692,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1129,(R Z6078 u40 40),Z1129,Z1129⟩,⟨(R u124 (R u106 Z2271 106) 124),(R Z7459 u31 31),(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,Z3373⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z5207,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R u32 Z1395 32),(R Z6398 u64 64),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2583,(R Z7727 u47 47),Z2583,Z2583⟩,Z3672⟩,⟨⟨(R u78 Z702 78),Z5410,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u106 Z1743 106),(R (R Z6706 u47 47) u64 64),(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R u53 Z2818 53),Z4056⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4400,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z970,(R Z5742 u103 103),Z970,Z970⟩,⟨(R u57 Z2100 57),(R Z7247 u64 64),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z4940,(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨Z1176,(R Z6138 u74 74),Z1176,Z1176⟩,⟨Z2334,(R Z7579 u31 31),Z2334,Z2334⟩,Z3427⟩,⟨⟨Z546,Z5250,Z546,Z546⟩,⟨Z1495,Z6462,Z1495,Z1495⟩,⟨Z2662,(R Z7763 u47 47),Z2662,Z2662⟩,Z3737⟩,⟨⟨Z737,(R Z5453 u91 91),Z737,Z737⟩,⟨(R Z1816 u103 103),(R Z6880 u64 64),(R Z1816 u103 103),(R Z1816 u103 103)⟩,(R u120 Z2902 120),Z4120⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4511,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1010 68),Z5855,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u122 122),(R Z7304 u47 47),(R (R u106 (R Z2186 u74 74) 106) u122 122),(R (R u106 (R Z2186 u74 74) 106) u122 122)⟩,Z3211⟩,⟨⟨Z334,Z4967,Z334,Z334⟩,⟨(R u57 Z1248 57),Z6226,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u78 Z2383 78),(R Z7627 u47 47),(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3505⟩,⟨⟨(R Z595 u74 74),(R Z5319 u91 91),(R Z595 u74 74),(R Z595 u74 74)⟩,⟨(R u86 (R u78 Z1546 78) 86),(R Z6546 u40 40),(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨(R u124 Z2706 124),(R (R Z7820 u40 40) u47 47),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3789⟩,⟨⟨Z754,(R Z5501 u91 91),Z754,Z754⟩,⟨(R u68 Z1862 68),(R Z6958 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u57 Z2926 57),Z4234⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4619,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1067 117),Z6002,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2223,(R Z7431 u47 47),Z2223,Z2223⟩,Z3321⟩,⟨⟨(R u68 Z379 68),(R Z5010 u103 103),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1310,Z6318,Z1310,Z1310⟩,⟨(R (R u48 (R (R Z2478 u40 40) u47 47) 48) u64 64),(R (R Z7675 u40 40) u47 47),(R (R u48 (R (R Z2478 u40 40) u47 47) 48) u64 64),(R (R u48 (R (R Z2478 u40 40) u47 47) 48) u64 64)⟩,Z3586⟩,⟨⟨(R u78 Z635 78),Z5357,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),(R Z6626 u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,(R u53 Z2736 53),Z3868⟩,⟨⟨(R u65 Z849 65),Z5554,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1919 u103 103),(R Z7030 u64 64),(R Z1919 u103 103),(R Z1919 u103 103)⟩,(R u57 Z2953 57),Z4282⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4350 u91 91),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z928,Z5681,Z928,Z928⟩,⟨Z1990,(R Z7187 u64 64),Z1990,Z1990⟩,(R u124 Z3095 124)⟩,⟨⟨(R u65 Z213 65),Z4708,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1151 u31 31),(R Z6097 u64 64),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u124 (R u106 Z2284 106) 124),(R (R Z7478 u40 40) u64 64),(R u124 (R u106 Z2284 106) 124),(R u124 (R u106 Z2284 106) 124)⟩,Z3382⟩,⟨⟨Z505,(R Z5216 u91 91),Z505,Z505⟩,⟨(R u124 Z1436 124),Z6412,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R (R Z2608 u118 118) u122 122),(R (R Z7738 u31 31) u47 47),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3684⟩,⟨⟨Z706,(R (R Z5420 u91 91) u103 103),Z706,Z706⟩,⟨(R u106 Z1755 106),(R Z6725 u40 40),(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u53 Z2822 53),Z4068⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4416,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z980 4),Z5794,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z7262 u31 31) u47 47),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z290,Z4946,Z290,Z290⟩,⟨Z1180,(R (R Z6158 u47 47) u74 74),Z1180,Z1180⟩,⟨Z2344,(R Z7588 u31 31),Z2344,Z2344⟩,Z3445⟩,⟨⟨(R u4 Z555 4),(R Z5263 u103 103),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1499,Z6486,Z1499,Z1499⟩,⟨Z2669,(R Z7768 u64 64),Z2669,Z2669⟩,Z3756⟩,⟨⟨Z741,(R (R Z5463 u91 91) u103 103),Z741,Z741⟩,⟨(R u4 Z1827 4),Z6910,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u120 (R Z2906 u118 118) 120),Z4198⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4532 u103 103),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u68 Z1016 68),Z5954,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2193,(R Z7352 u64 64),Z2193,Z2193⟩,(R (R (R Z3235 u31 31) u47 47) u64 64)⟩,⟨⟨(R u4 Z345 4),Z4973,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1270 121),Z6266,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2439,(R Z7640 u47 47),Z2439,Z2439⟩,Z3543⟩,⟨⟨Z618,(R Z5326 u91 91),Z618,Z618⟩,⟨Z1599,(R Z6566 u64 64),Z1599,Z1599⟩,⟨(R u53 Z2721 53),(R Z7829 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3801⟩,⟨⟨(R u48 Z765 48),Z5524,(R u48 Z765 48),(R u48 Z765 48)⟩,⟨Z1871,(R Z6991 u64 64),Z1871,Z1871⟩,(R u121 Z2935 121),Z4250⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4630,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u86 Z1105 86),Z6022,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2234,(R Z7441 u47 47),Z2234,Z2234⟩,Z3331⟩,⟨⟨(R u1 Z392 1),Z5030,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1319,Z6342,Z1319,Z1319⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7684 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3594⟩,⟨⟨(R u78 Z681 78),(R Z5365 u103 103),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u1 Z1674 1),Z6646,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u117 Z2745 117),Z3876⟩,⟨⟨Z864,Z5561,Z864,Z864⟩,⟨Z1944,(R Z7036 u64 64),Z1944,Z1944⟩,(R u57 Z3011 57),Z4294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4366 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z940,Z5700,Z940,Z940⟩,⟨(R Z2003 u47 47),Z7194,(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u124 (R Z3099 u122 122) 124)⟩,⟨⟨Z225,Z4732,Z225,Z225⟩,⟨Z1160,(R Z6102 u74 74),Z1160,Z1160⟩,⟨(R Z2318 u47 47),(R (R Z7487 u47 47) u64 64),(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3413⟩,⟨⟨Z517,(R Z5224 u103 103),Z517,Z517⟩,⟨(R Z1469 u31 31),(R Z6426 u40 40),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2634,Z7750,Z2634,Z2634⟩,Z3721⟩,⟨⟨(R (R Z728 u31 31) u47 47),(R Z5426 u91 91),(R (R Z728 u31 31) u47 47),(R (R Z728 u31 31) u47 47)⟩,⟨Z1771,(R Z6787 u40 40),Z1771,Z1771⟩,(R u117 Z2843 117),Z4092⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4480,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z987 4),Z5809,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u121 Z2126 121),(R (R Z7280 u40 40) u47 47),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z3179 u64 64)⟩,⟨⟨Z303,(R Z4954 u91 91),Z303,Z303⟩,⟨(R u120 (R u86 Z1212 86) 120),Z6174,(R u120 (R u86 Z1212 86) 120),(R u120 (R u86 Z1212 86) 120)⟩,⟨Z2348,(R Z7597 u31 31),Z2348,Z2348⟩,Z3488⟩,⟨⟨(R u4 Z563 4),Z5284,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1507,Z6502,Z1507,Z1507⟩,⟨(R (R Z2692 u56 56) u60 60),(R (R Z7783 u31 31) u40 40),(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩,Z3761⟩,⟨⟨Z746,(R Z5479 u91 91),Z746,Z746⟩,⟨(R u4 Z1838 4),(R Z6931 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u120 (R Z2911 u118 118) 120),(R Z4210 u103 103)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4552 u103 103),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u53 Z1043 53),Z5970,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z2210 u47 47),(R (R Z7387 u40 40) u64 64),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3258⟩,⟨⟨(R u68 Z365 68),(R Z4991 u103 103),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1282 u91 91),(R Z6292 u64 64),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R Z2448 u103 103) u112 112),(R Z7649 u47 47),(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,Z3564⟩,⟨⟨(R u78 Z626 78),Z5332,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R Z1603 u96 96),(R (R Z6590 u31 31) u47 47),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u53 Z2725 53),(R (R Z7837 u40 40) u47 47),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3833⟩,⟨⟨(R u78 Z785 78),Z5531,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u53 Z1885 53),(R (R Z7003 u31 31) u40 40),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u121 Z2939 121),Z4258⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4643,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u86 Z1114 86),Z6034,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2238,(R Z7450 u47 47),Z2238,Z2238⟩,Z3341⟩,⟨⟨(R u65 Z427 65),Z5046,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1338 u74 74) u122 122),Z6354,(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7694 u47 47),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3614⟩,⟨⟨(R u78 Z688 78),Z5388,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u65 Z1700 65),(R (R Z6664 u40 40) u47 47),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 Z2750 117),Z3880⟩,⟨⟨(R Z890 u22 22),Z5575,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R Z1950 u40 40),(R (R Z7117 u64 64) u74 74),(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R u57 Z3015 57),Z4310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4380 u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z966,(R Z5724 u103 103),Z966,Z966⟩,⟨Z2083,Z7200,Z2083,Z2083⟩,(R u124 (R Z3104 u122 122) 124)⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z4935,(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨Z1165,(R Z6122 u74 74),Z1165,Z1165⟩,⟨Z2322,(R Z7500 u64 64),Z2322,Z2322⟩,Z3420⟩,⟨⟨Z541,Z5230,Z541,Z541⟩,⟨(R Z1473 u31 31),(R Z6448 u64 64),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2649,(R (R Z7756 u40 40) u47 47),Z2649,Z2649⟩,Z3729⟩,⟨⟨Z733,(R Z5445 u91 91),Z733,Z733⟩,⟨Z1799,(R Z6847 u64 64),Z1799,Z1799⟩,(R u120 Z2892 120),Z4116⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4505,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1002 68),Z5826,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u106 Z2167 106),(R (R Z7291 u47 47) u64 64),(R u106 Z2167 106),(R u106 Z2167 106)⟩,Z3183⟩,⟨⟨(R Z329 u103 103),(R Z4960 u91 91),(R Z329 u103 103),(R Z329 u103 103)⟩,⟨(R u120 (R u86 Z1224 86) 120),Z6190,(R u120 (R u86 Z1224 86) 120),(R u120 (R u86 Z1224 86) 120)⟩,⟨(R u48 Z2362 48),(R Z7611 u64 64),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3498⟩,⟨⟨(R u68 Z581 68),Z5301,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u86 (R u78 Z1534 78) 86),(R Z6532 u64 64),(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨(R u120 Z2698 120),(R (R Z7791 u31 31) u47 47),(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3778⟩,⟨⟨Z750,(R Z5486 u91 91),Z750,Z750⟩,⟨(R u68 Z1854 68),(R Z6940 u40 40),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u57 Z2918 57),Z4222⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4604,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z5986,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2217,(R Z7414 u31 31),Z2217,Z2217⟩,(R u120 Z3292 120)⟩,⟨⟨(R u68 Z372 68),Z5001,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1300,Z6306,Z1300,Z1300⟩,⟨(R (R Z2452 u103 103) u112 112),(R (R Z7657 u31 31) u47 47),(R (R Z2452 u103 103) u112 112),(R (R Z2452 u103 103) u112 112)⟩,Z3575⟩,⟨⟨(R u78 Z631 78),Z5339,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 Z1618 32),Z6602,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u53 Z2729 53),(R (R Z7847 u47 47) u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3841⟩,⟨⟨(R u1 Z814 1),(R Z5540 u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1905 117),(R Z7015 u64 64),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u121 Z2943 121),(R Z4270 u103 103)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4676,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R (R u86 Z1125 86) u118 118),Z6054,(R (R u86 Z1125 86) u118 118),(R (R u86 Z1125 86) u118 118)⟩,⟨Z2242,(R (R Z7455 u31 31) u40 40),Z2242,Z2242⟩,Z3355⟩,⟨⟨(R Z436 u74 74),Z5196,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R Z1363 u31 31),Z6370,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2572,Z7714,Z2572,Z2572⟩,Z3637⟩,⟨⟨(R u78 Z698 78),Z5395,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1724,(R Z6688 u64 64),Z1724,Z1724⟩,(R u53 Z2759 53),Z3884⟩,⟨⟨Z899,Z5586,Z899,Z899⟩,⟨Z1961,(R (R Z7141 u31 31) u74 74),Z1961,Z1961⟩,(R u121 Z3036 121),(R Z4322 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4338 u91 91),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z917,Z5674,Z917,Z917⟩,⟨(R Z1974 u118 118),(R Z7179 u31 31),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u124 Z3085 124)⟩,⟨⟨(R u65 Z206 65),Z4702,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1132,Z6086,Z1132,Z1132⟩,⟨(R u124 Z2276 124),(R (R Z7460 u31 31) u64 64),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3375⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z5210 u91 91),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u32 Z1406 32),(R Z6400 u64 64),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2585,(R Z7729 u64 64),Z2585,Z2585⟩,Z3675⟩,⟨⟨(R u78 (R Z703 u74 74) 78),Z5411,(R u78 (R Z703 u74 74) 78),(R u78 (R Z703 u74 74) 78)⟩,⟨(R u106 Z1746 106),(R (R Z6708 u47 47) u64 64),(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u53 Z2819 53),Z4058⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4402,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z973 4),(R Z5745 u103 103),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z7248 u31 31),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u78 Z269 78),(R Z4941 u103 103),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1177,(R Z6142 u74 74),Z1177,Z1177⟩,⟨Z2336,Z7580,Z2336,Z2336⟩,Z3428⟩,⟨⟨(R u4 Z548 4),Z5252,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1496,(R Z6470 u40 40),Z1496,Z1496⟩,⟨Z2663,Z7764,Z2663,Z2663⟩,Z3738⟩,⟨⟨Z738,(R (R Z5456 u91 91) u103 103),Z738,Z738⟩,⟨(R Z1817 u103 103),(R (R Z6882 u47 47) u64 64),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u120 Z2903 120),Z4190⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4512,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1012 68),Z5856,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u122 122),Z7305,(R (R u106 (R Z2187 u74 74) 106) u122 122),(R (R u106 (R Z2187 u74 74) 106) u122 122)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u4 Z335 4),(R Z4968 u103 103),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1250 57),(R Z6230 u64 64),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u106 (R u78 Z2392 78) 106),(R Z7629 u64 64),(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,Z3538⟩,⟨⟨Z599,(R Z5321 u91 91),Z599,Z599⟩,⟨Z1593,(R Z6558 u47 47),Z1593,Z1593⟩,⟨(R u124 Z2707 124),(R (R Z7822 u40 40) u64 64),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3792⟩,⟨⟨Z756,(R Z5508 u91 91),Z756,Z756⟩,⟨(R u68 Z1863 68),(R Z6970 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u57 Z2927 57),Z4236⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4620,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1069 117),(R Z6006 u40 40),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2224,(R Z7433 u64 64),Z2224,Z2224⟩,Z3323⟩,⟨⟨Z384,(R Z5011 u103 103),Z384,Z384⟩,⟨Z1311,Z6322,Z1311,Z1311⟩,⟨(R (R u48 (R (R Z2479 u40 40) u47 47) 48) u64 64),(R (R Z7677 u40 40) u64 64),(R (R u48 (R (R Z2479 u40 40) u47 47) 48) u64 64),(R (R u48 (R (R Z2479 u40 40) u47 47) 48) u64 64)⟩,Z3589⟩,⟨⟨Z641,Z5358,Z641,Z641⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),(R Z6628 u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,(R u117 Z2742 117),Z3873⟩,⟨⟨(R u65 Z851 65),Z5557,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1924,(R Z7031 u47 47),Z1924,Z1924⟩,(R u57 Z2955 57),Z4284⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4352 u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z932,Z5685,Z932,Z932⟩,⟨(R (R Z1998 u40 40) u47 47),Z7188,(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,(R u124 Z3096 124)⟩,⟨⟨(R u65 Z214 65),Z4729,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1156,(R Z6098 u64 64),Z1156,Z1156⟩,⟨Z2295,(R Z7482 u64 64),Z2295,Z2295⟩,Z3384⟩,⟨⟨Z512,(R Z5220 u91 91),Z512,Z512⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z6416 u31 31),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7739 u31 31),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3686⟩,⟨⟨Z707,(R Z5422 u91 91),Z707,Z707⟩,⟨Z1761,(R Z6730 u64 64),Z1761,Z1761⟩,(R u120 (R u117 Z2833 117) 120),Z4076⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4418,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z982 4),Z5795,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u121 Z2121 121),(R (R Z7264 u31 31) u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z296,Z4950,Z296,Z296⟩,⟨Z1182,(R Z6162 u74 74),Z1182,Z1182⟩,⟨Z2345,Z7593,Z2345,Z2345⟩,Z3446⟩,⟨⟨(R u4 Z557 4),(R Z5266 u103 103),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1500,(R Z6490 u64 64),Z1500,Z1500⟩,⟨Z2670,(R (R Z7779 u31 31) u47 47),Z2670,Z2670⟩,Z3758⟩,⟨⟨Z743,(R Z5473 u91 91),Z743,Z743⟩,⟨(R u4 Z1828 4),(R Z6916 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u120 (R Z2907 u118 118) 120),Z4200⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4536 u103 103),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1023,(R Z5958 u74 74),Z1023,Z1023⟩,⟨Z2198,(R Z7353 u31 31),Z2198,Z2198⟩,(R (R Z3237 u31 31) u47 47)⟩,⟨⟨(R u4 Z346 4),Z4974,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1271 121),(R Z6270 u40 40),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2440,(R Z7642 u64 64),Z2440,Z2440⟩,Z3547⟩,⟨⟨Z619,Z5328,Z619,Z619⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z6568 u64 64),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u53 Z2722 53),(R (R Z7831 u47 47) u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3806⟩,⟨⟨(R u48 (R u32 Z768 32) 48),Z5526,(R u48 (R u32 Z768 32) 48),(R u48 (R u32 Z768 32) 48)⟩,⟨(R u53 Z1874 53),(R Z6992 u31 31),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u121 Z2936 121),Z4252⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4632,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u86 Z1108 86),(R Z6026 u64 64),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2235,(R Z7443 u64 64),Z2235,Z2235⟩,Z3333⟩,⟨⟨(R u1 Z398 1),Z5034,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1325,(R Z6346 u64 64),Z1325,Z1325⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z7686 u47 47) u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3595⟩,⟨⟨(R u78 Z682 78),(R Z5371 u103 103),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u65 Z1689 65),(R Z6652 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2747 117),Z3877⟩,⟨⟨(R Z885 u22 22),Z5564,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R Z1945 u40 40),(R (R Z7052 u64 64) u74 74),(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R u57 Z3012 57),Z4296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4368 u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z950,Z5701,Z950,Z950⟩,⟨(R u120 Z2068 120),Z7195,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u124 (R Z3100 u122 122) 124)⟩,⟨⟨Z228,Z4921,Z228,Z228⟩,⟨Z1161,(R Z6110 u74 74),Z1161,Z1161⟩,⟨(R Z2319 u47 47),Z7490,(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3415⟩,⟨⟨Z523,Z5226,Z523,Z523⟩,⟨(R Z1470 u31 31),(R Z6438 u47 47),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2635,(R Z7753 u64 64),Z2635,Z2635⟩,Z3722⟩,⟨⟨(R (R Z729 u31 31) u47 47),(R Z5429 u91 91),(R (R Z729 u31 31) u47 47),(R (R Z729 u31 31) u47 47)⟩,⟨Z1777,(R Z6792 u64 64),Z1777,Z1777⟩,(R u117 Z2845 117),Z4100⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4484,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z989 4),Z5810,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u121 Z2128 121),(R (R Z7282 u40 40) u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z3180 u64 64)⟩,⟨⟨Z315,(R (R Z4955 u91 91) u103 103),Z315,Z315⟩,⟨(R u120 Z1215 120),Z6178,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u48 Z2350 48),(R (R Z7602 u31 31) u47 47),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3489⟩,⟨⟨(R u4 Z564 4),Z5287,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1513 32),(R Z6510 u40 40),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u120 Z2693 120),(R (R (R Z7784 u31 31) u40 40) u47 47),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3762⟩,⟨⟨Z747,(R Z5480 u91 91),Z747,Z747⟩,⟨(R u68 Z1848 68),Z6933,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u57 Z2914 57),(R Z4212 u103 103)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4592,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z5974,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R Z2212 u47 47),(R Z7394 u64 64),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3259⟩,⟨⟨(R u68 Z366 68),Z4993,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1288,Z6294,Z1288,Z1288⟩,⟨(R (R Z2449 u103 103) u112 112),(R Z7651 u64 64),(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,Z3566⟩,⟨⟨(R u78 Z627 78),Z5334,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z6592 u31 31) u47 47),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u53 Z2726 53),(R (R Z7839 u40 40) u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3835⟩,⟨⟨(R u78 Z786 78),(R Z5534 u103 103),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u53 Z1888 53),(R Z7005 u31 31),(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u121 Z2940 121),Z4260⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4644,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u86 Z1116 86),Z6042,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z2239,(R Z7452 u64 64),Z2239,Z2239⟩,Z3351⟩,⟨⟨(R u65 Z428 65),Z5049,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1339 u74 74) u122 122),Z6358,(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7696 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3615⟩,⟨⟨(R u78 Z692 78),Z5389,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u65 Z1703 65),(R Z6666 u40 40),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u117 Z2751 117),Z3881⟩,⟨⟨(R u86 Z891 86),Z5576,(R u86 Z891 86),(R u86 Z891 86)⟩,⟨Z1951,(R (R Z7127 u64 64) u74 74),Z1951,Z1951⟩,(R u124 (R u121 Z3026 121) 124),Z4312⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4388,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z967 u91 91),(R Z5726 u103 103),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u57 Z2095 57),(R Z7201 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3105⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z4936,(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨Z1169,(R Z6126 u74 74),Z1169,Z1169⟩,⟨Z2323,Z7527,Z2323,Z2323⟩,Z3422⟩,⟨⟨(R Z543 u91 91),Z5233,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1474,Z6450,Z1474,Z1474⟩,⟨Z2659,(R (R Z7758 u40 40) u64 64),Z2659,Z2659⟩,Z3732⟩,⟨⟨Z734,(R Z5446 u91 91),Z734,Z734⟩,⟨(R Z1813 u103 103),(R (R Z6853 u31 31) u47 47),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u120 Z2893 120),Z4117⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4507,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1004 68),Z5827,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u106 Z2173 106),Z7294,(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R (R Z3205 u118 118) u122 122)⟩,⟨⟨(R Z330 u103 103),(R Z4961 u91 91),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1235,Z6206,Z1235,Z1235⟩,⟨(R u106 Z2379 106),(R Z7617 u64 64),(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3500⟩,⟨⟨(R u68 Z589 68),Z5305,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u86 (R u78 Z1543 78) 86),(R Z6536 u31 31),(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨(R u124 (R u120 Z2703 120) 124),(R (R Z7793 u31 31) u64 64),(R u124 (R u120 Z2703 120) 124),(R u124 (R u120 Z2703 120) 124)⟩,Z3780⟩,⟨⟨Z751,(R Z5487 u91 91),Z751,Z751⟩,⟨(R u68 Z1857 68),(R Z6943 u47 47),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u57 Z2920 57),Z4224⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4614,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1062 117),Z5990,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2220,(R Z7422 u64 64),Z2220,Z2220⟩,(R u124 (R u120 Z3295 120) 124)⟩,⟨⟨(R u68 Z373 68),(R Z5003 u103 103),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1302,Z6310,Z1302,Z1302⟩,⟨(R u48 Z2467 48),(R (R Z7659 u31 31) u64 64),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3577⟩,⟨⟨(R u78 Z632 78),(R Z5352 u103 103),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u32 Z1620 32),(R Z6606 u40 40),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u53 Z2731 53),(R (R Z7850 u47 47) u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3854⟩,⟨⟨(R u65 Z840 65),(R Z5541 u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1907 117),(R Z7021 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u121 Z2944 121),(R Z4272 u103 103)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4686,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R (R u86 Z1126 86) u118 118),Z6058,(R (R u86 Z1126 86) u118 118),(R (R u86 Z1126 86) u118 118)⟩,⟨(R u48 Z2247 48),(R Z7456 u31 31),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3357⟩,⟨⟨(R Z461 u14 14),(R Z5197 u103 103),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1364 u31 31),Z6374,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2576,(R Z7715 u47 47),Z2576,Z2576⟩,Z3641⟩,⟨⟨(R u78 (R Z699 u74 74) 78),Z5396,(R u78 (R Z699 u74 74) 78),(R u78 (R Z699 u74 74) 78)⟩,⟨(R Z1734 u42 42),(R Z6700 u64 64),(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u53 Z2761 53),Z3885⟩,⟨⟨(R u86 Z901 86),(R Z5654 u103 103),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1963,(R (R (R Z7142 u31 31) u47 47) u74 74),Z1963,Z1963⟩,(R u121 Z3037 121),(R Z4324 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4340 u91 91),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z922,Z5678,Z922,Z922⟩,⟨(R Z1975 u118 118),Z7181,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u124 Z3086 124)⟩,⟨⟨(R u65 Z208 65),Z4704,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1135,(R Z6090 u47 47),Z1135,Z1135⟩,⟨(R u124 Z2278 124),(R Z7473 u64 64),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3376⟩,⟨⟨Z493,(R (R Z5211 u91 91) u103 103),Z493,Z493⟩,⟨(R Z1418 u60 60),Z6402,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2602,(R (R Z7731 u47 47) u64 64),Z2602,Z2602⟩,Z3682⟩,⟨⟨(R u78 (R Z704 u74 74) 78),Z5417,(R u78 (R Z704 u74 74) 78),(R u78 (R Z704 u74 74) 78)⟩,⟨(R u106 Z1749 106),(R Z6710 u64 64),(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u53 Z2820 53),Z4060⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4404,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z976 4),(R Z5752 u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z7256 u64 64),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z4943,(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨Z1178,(R (R Z6146 u40 40) u74 74),Z1178,Z1178⟩,⟨Z2339,(R Z7585 u47 47),Z2339,Z2339⟩,Z3430⟩,⟨⟨(R u4 Z551 4),Z5256,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1497,Z6478,Z1497,Z1497⟩,⟨Z2665,(R Z7765 u64 64),Z2665,Z2665⟩,Z3739⟩,⟨⟨Z739,(R (R Z5458 u91 91) u103 103),Z739,Z739⟩,⟨Z1818,(R (R Z6900 u64 64) u74 74),Z1818,Z1818⟩,(R u120 Z2904 120),(R Z4194 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4520 u103 103),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1013 68),Z5862,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u122 122),(R Z7306 u64 64),(R (R u106 (R Z2188 u74 74) 106) u122 122),(R (R u106 (R Z2188 u74 74) 106) u122 122)⟩,(R (R Z3233 u31 31) u64 64)⟩,⟨⟨(R u4 Z339 4),Z4970,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1251 57),(R Z6232 u64 64),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u106 (R u78 Z2393 78) 106),(R Z7634 u31 31),(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,Z3539⟩,⟨⟨Z611,(R Z5322 u91 91),Z611,Z611⟩,⟨Z1594,Z6562,Z1594,Z1594⟩,⟨(R u124 (R u120 Z2709 120) 124),Z7823,(R u124 (R u120 Z2709 120) 124),(R u124 (R u120 Z2709 120) 124)⟩,Z3794⟩,⟨⟨Z757,(R Z5521 u103 103),Z757,Z757⟩,⟨(R u68 Z1864 68),(R Z6981 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u57 Z2928 57),Z4246⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4626,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u86 Z1103 86),Z6010,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z2230,(R Z7435 u31 31),Z2230,Z2230⟩,Z3325⟩,⟨⟨Z387,Z5027,Z387,Z387⟩,⟨Z1315,(R Z6326 u40 40),Z1315,Z1315⟩,⟨(R (R u48 (R Z2480 u40 40) 48) u64 64),(R Z7681 u64 64),(R (R u48 (R Z2480 u40 40) 48) u64 64),(R (R u48 (R Z2480 u40 40) 48) u64 64)⟩,Z3591⟩,⟨⟨Z651,Z5361,Z651,Z651⟩,⟨Z1659,(R Z6630 u40 40),Z1659,Z1659⟩,(R u117 Z2743 117),Z3874⟩,⟨⟨(R u65 Z854 65),Z5558,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1933,(R Z7033 u64 64),Z1933,Z1933⟩,Z2999,Z4290⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4362 u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z935,Z5686,Z935,Z935⟩,⟨(R (R Z2001 u40 40) u47 47),Z7189,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,(R u124 Z3097 124)⟩,⟨⟨(R u65 Z218 65),Z4730,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1157,(R Z6099 u64 64),Z1157,Z1157⟩,⟨Z2302,(R Z7483 u47 47),Z2302,Z2302⟩,Z3385⟩,⟨⟨Z514,(R Z5221 u91 91),Z514,Z514⟩,⟨Z1447,Z6418,Z1447,Z1447⟩,⟨Z2613,(R (R Z7740 u31 31) u64 64),Z2613,Z2613⟩,Z3688⟩,⟨⟨Z710,(R Z5423 u91 91),Z710,Z710⟩,⟨Z1765,(R Z6763 u64 64),Z1765,Z1765⟩,(R u120 (R u117 Z2834 117) 120),(R Z4080 u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4420,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z984 4),Z5805,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u121 Z2123 121),(R Z7277 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3158⟩,⟨⟨Z301,Z4951,Z301,Z301⟩,⟨(R (R Z1205 u22 22) u56 56),(R (R Z6166 u64 64) u74 74),(R (R Z1205 u22 22) u56 56),(R (R Z1205 u22 22) u56 56)⟩,⟨Z2346,(R Z7594 u47 47),Z2346,Z2346⟩,Z3465⟩,⟨⟨(R u4 Z560 4),(R Z5267 u103 103),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1501 32),(R Z6492 u64 64),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z2690 u60 60),(R (R Z7781 u31 31) u64 64),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3759⟩,⟨⟨Z744,(R Z5475 u91 91),Z744,Z744⟩,⟨(R u4 Z1833 4),(R Z6923 u31 31),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u120 (R Z2908 u118 118) 120),Z4206⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4546 u103 103),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u53 Z1038 53),Z5962,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2204,(R Z7361 u64 64),Z2204,Z2204⟩,Z3245⟩,⟨⟨(R u4 Z351 4),Z4977,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1279 121),Z6286,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2443,(R Z7643 u31 31),Z2443,Z2443⟩,Z3550⟩,⟨⟨(R Z620 u14 14),(R Z5329 u103 103),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z6570 u31 31),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u53 Z2723 53),(R (R Z7834 u40 40) u47 47),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3823⟩,⟨⟨(R u48 (R u32 Z777 32) 48),Z5527,(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨(R u53 Z1879 53),(R Z6998 u47 47),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u121 Z2937 121),(R Z4254 u91 91)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4641,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u86 Z1110 86),(R Z6028 u64 64),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2236,(R Z7444 u31 31),Z2236,Z2236⟩,Z3337⟩,⟨⟨(R u1 Z405 1),Z5035,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1336 u122 122),(R Z6348 u64 64),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7688 u31 31),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3596⟩,⟨⟨(R u78 Z686 78),(R Z5372 u103 103),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u65 Z1692 65),(R Z6654 u40 40),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2748 117),Z3878⟩,⟨⟨(R Z887 u22 22),Z5565,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1946 u40 40),(R (R Z7073 u31 31) u74 74),(R Z1946 u40 40),(R Z1946 u40 40)⟩,(R u57 Z3013 57),Z4306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4374,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z956,Z5707,Z956,Z956⟩,⟨(R u120 Z2072 120),Z7198,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u124 (R Z3101 u122 122) 124)⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z4923,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨Z1163,(R Z6114 u74 74),Z1163,Z1163⟩,⟨Z2320,(R Z7492 u31 31),Z2320,Z2320⟩,Z3417⟩,⟨⟨Z526,Z5227,Z526,Z526⟩,⟨(R Z1471 u31 31),Z6442,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2639,(R Z7754 u40 40),Z2639,Z2639⟩,Z3725⟩,⟨⟨(R (R Z730 u31 31) u47 47),(R Z5430 u91 91),(R (R Z730 u31 31) u47 47),(R (R Z730 u31 31) u47 47)⟩,⟨Z1782,(R Z6828 u64 64),Z1782,Z1782⟩,(R u117 Z2847 117),Z4104⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4490,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z990 4),Z5816,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u106 Z2163 106),(R Z7287 u47 47),(R u106 Z2163 106),(R u106 Z2163 106)⟩,(R Z3181 u64 64)⟩,⟨⟨Z321,(R Z4957 u91 91),Z321,Z321⟩,⟨(R u120 Z1218 120),Z6182,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u48 Z2351 48),(R (R Z7604 u31 31) u64 64),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3493⟩,⟨⟨(R u68 Z577 68),Z5290,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u86 Z1531 86),Z6526,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u124 Z2694 124),(R (R (R Z7786 u31 31) u40 40) u64 64),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3763⟩,⟨⟨Z748,(R Z5482 u91 91),Z748,Z748⟩,⟨(R u68 Z1851 68),(R Z6937 u31 31),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u57 Z2916 57),Z4218⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4600,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z5978,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R Z2214 u47 47),(R (R Z7396 u47 47) u64 64),(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3263⟩,⟨⟨(R u68 Z367 68),Z4994,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1291,Z6298,Z1291,Z1291⟩,⟨(R Z2450 u112 112),(R Z7655 u31 31),(R Z2450 u112 112),(R Z2450 u112 112)⟩,Z3570⟩,⟨⟨(R u78 Z628 78),Z5335,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R Z1605 u91 91),(R (R Z6598 u31 31) u64 64),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u53 Z2727 53),(R (R Z7840 u40 40) u47 47),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3837⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z5536 u103 103),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u53 Z1891 53),(R (R Z7006 u31 31) u47 47),(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u121 Z2941 121),Z4266⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4648,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u86 Z1119 86),Z6046,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2240,(R Z7453 u31 31),Z2240,Z2240⟩,Z3352⟩,⟨⟨(R u65 Z430 65),Z5056,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1340 u74 74) u122 122),Z6362,(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7702 u31 31) u47 47),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3619⟩,⟨⟨(R u78 Z693 78),Z5391,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1706,(R (R Z6670 u40 40) u64 64),Z1706,Z1706⟩,(R (R u117 Z2752 117) u118 118),Z3882⟩,⟨⟨(R u86 Z895 86),Z5579,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1952,(R (R Z7128 u31 31) u74 74),Z1952,Z1952⟩,(R u124 (R u121 Z3027 121) 124),(R Z4314 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4392,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z968 u91 91),(R Z5730 u103 103),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u57 Z2097 57),(R Z7226 u64 64),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u78 Z263 78),(R Z4937 u91 91),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1172,(R Z6130 u74 74),Z1172,Z1172⟩,⟨Z2325,(R Z7530 u64 64),Z2325,Z2325⟩,Z3424⟩,⟨⟨(R Z544 u91 91),Z5234,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1485,Z6454,Z1485,Z1485⟩,⟨Z2660,(R Z7760 u47 47),Z2660,Z2660⟩,Z3733⟩,⟨⟨Z735,(R Z5448 u91 91),Z735,Z735⟩,⟨(R Z1814 u103 103),(R Z6868 u64 64),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u120 Z2894 120),Z4118⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4508,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1006 68),Z5830,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R u106 Z2183 106) u122 122),(R Z7298 u31 31),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,(R (R Z3206 u118 118) u122 122)⟩,⟨⟨(R Z332 u103 103),(R Z4964 u91 91),(R Z332 u103 103),(R Z332 u103 103)⟩,⟨(R u57 Z1239 57),(R Z6210 u40 40),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z2380 106),(R (R Z7620 u40 40) u47 47),(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3501⟩,⟨⟨(R u68 Z590 68),Z5312,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u86 Z1544 86),Z6538,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u120 Z2704 120),(R (R (R Z7795 u31 31) u47 47) u64 64),(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3786⟩,⟨⟨Z752,(R Z5497 u91 91),Z752,Z752⟩,⟨(R u68 Z1859 68),Z6944,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u57 Z2921 57),Z4230⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4616,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1064 117),(R Z5994 u31 31),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2221,(R Z7425 u31 31),Z2221,Z2221⟩,(R u124 (R u120 Z3301 120) 124)⟩,⟨⟨(R u68 Z377 68),(R Z5004 u103 103),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1304,(R Z6314 u31 31),Z1304,Z1304⟩,⟨(R (R u48 (R (R Z2475 u40 40) u47 47) 48) u64 64),(R Z7666 u64 64),(R (R u48 (R (R Z2475 u40 40) u47 47) 48) u64 64),(R (R u48 (R (R Z2475 u40 40) u47 47) 48) u64 64)⟩,Z3579⟩,⟨⟨(R u78 Z633 78),Z5354,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 Z1623 32),(R Z6618 u47 47),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u53 Z2732 53),(R Z7851 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3861⟩,⟨⟨(R u65 Z843 65),Z5551,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1914 117),(R (R Z7024 u40 40) u47 47),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R (R u121 Z2945 121) u122 122),Z4278⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4688,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R (R u86 Z1127 86) u118 118),Z6070,(R (R u86 Z1127 86) u118 118),(R (R u86 Z1127 86) u118 118)⟩,⟨(R u48 Z2249 48),(R Z7457 u31 31),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3359⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z5200,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R Z1367 u31 31),(R Z6378 u40 40),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2581,(R Z7717 u64 64),Z2581,Z2581⟩,Z3651⟩,⟨⟨(R u78 (R Z700 u74 74) 78),Z5406,(R u78 (R Z700 u74 74) 78),(R u78 (R Z700 u74 74) 78)⟩,⟨(R Z1736 u42 42),(R Z6702 u47 47),(R Z1736 u42 42),(R Z1736 u42 42)⟩,Z2806,Z3886⟩,⟨⟨(R u86 Z903 86),(R Z5661 u103 103),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1965,(R (R (R Z7162 u40 40) u64 64) u74 74),Z1965,Z1965⟩,(R u121 Z3039 121),(R (R Z4326 u91 91) u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25787 ok25787)
