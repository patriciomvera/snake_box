import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s27494 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8926117895) (lf 90117) (lf 90117)) (node (lf 8338730055520019054755) (lf 131953073193006) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 121510062301381) (lf 1022408385884373028) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507192074417) (lf 7674638256163890004000) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1384593) (lf 1144009971790233646) (lf 1384593) (lf 1384593)) (node (lf 26941055082509) (lf 16107044964) (lf 26941055082509) (lf 26941055082509)) (node (lf 1761367) (lf 124807723647038) (lf 1761367) (lf 1761367)) (node (lf 1040507) (lf 140748628885542) (lf 1040507) (lf 1040507))) (node (node (lf 14027202705) (lf 119855693643854) (lf 14027202705) (lf 14027202705)) (node (lf 12550856883) (lf 9371981935014948159574) (lf 12550856883) (lf 12550856883)) (node (lf 8523604059) (lf 1153011673955860492) (lf 8523604059) (lf 8523604059)) (node (lf 3326223) (lf 1153040264479834172) (lf 3326223) (lf 3326223))) (node (node (lf 14698111123) (lf 1135009371282964538) (lf 14698111123) (lf 14698111123)) (node (lf 8338874188302428700867) (lf 1022439171136667668) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 909421) (lf 8191147083631627206676) (lf 909421) (lf 909421)) (lf 3375437))) (node (node (node (lf 1335431) (lf 131951999451143) (lf 1335431) (lf 1335431)) (node (lf 100617059377319) (lf 1135002771931119662) (lf 100617059377319) (lf 100617059377319)) (node (lf 52232238784527) (lf 124805710331942) (lf 52232238784527) (lf 52232238784527)) (node (lf 9445818463007429755056) (lf 7305793446681575456800) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 11476787339) (lf 1106020) (lf 11476787339) (lf 11476787339)) (node (lf 8707709976289488486564) (lf 9298194941127789690934) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 135804116066455) (lf 1130525565414785092) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153060609606779068) (lf 1153043561538371622) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 10268876947) (lf 1035945570965700694) (lf 10268876947) (lf 10268876947)) (node (lf 135252212596886) (lf 1022420478901846028) (lf 135252212596886) (lf 135252212596886)) (node (lf 6376104025) (lf 8191327223218675843084) (lf 6376104025) (lf 6376104025)) (node (lf 3277083) (lf 140752253059134) (lf 3277083) (lf 3277083))) (node (node (lf 14832607387) (lf 1144034162723766362) (lf 14832607387) (lf 14832607387)) (node (lf 963880284776317062) (lf 1022438071759241238) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1958091) (lf 8117288050842128351254) (lf 1958091) (lf 1958091)) (lf 3359067))) (node (node (node (lf 1613957) (lf 837764097616855084) (lf 1613957) (lf 1613957)) (node (lf 7046766631) (lf 138550679928886) (lf 7046766631) (lf 7046766631)) (node (lf 132505178579089) (lf 1022438073504071728) (lf 132505178579089) (lf 132505178579089)) (node (lf 2056419) (lf 1153043561135718432) (lf 2056419) (lf 2056419))) (node (node (lf 1171471) (lf 981884783251111990) (lf 1171471) (lf 1171471)) (node (lf 97318524477583) (lf 1135009369001066554) (lf 97318524477583) (lf 97318524477583)) (node (lf 1777865) (lf 999913473130086480) (lf 1777865) (lf 1777865)) (node (lf 17249067261) (lf 8117540266714912718896) (lf 17249067261) (lf 17249067261))) (node (node (lf 7895918115861830975622) (lf 1080990361923141639) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9224218816401005428890) (lf 1022407284896333838) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1859779) (lf 8117360104038119899150) (lf 1859779) (lf 1859779)) (node (lf 3440943) (lf 1153042464845299792) (lf 3440943) (lf 3440943))) (node (node (lf 990895282853150860) (lf 117659287601196) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 13490512069) (lf 1022439171539320858) (lf 13490512069) (lf 13490512069)) (node (lf 8389500973) (lf 999881586957074454) (lf 8389500973) (lf 8389500973)) (lf 3424615))) (node (node (node (lf 204817) (lf 819750798753185838) (lf 204817) (lf 204817)) (node (lf 3959791659) (lf 139651667968076) (lf 3959791659) (lf 3959791659)) (node (lf 14430134467) (lf 138003205521464) (lf 14430134467) (lf 14430134467)) (node (lf 17114783975) (lf 8117504231320823922724) (lf 17114783975) (lf 17114783975))) (node (node (lf 5435957263) (lf 1080966172666970119) (lf 5435957263) (lf 5435957263)) (node (lf 91882494582086001678942224) (lf 117654455763022) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6241869901) (lf 140752723869788) (lf 6241869901) (lf 6241869901)) (node (lf 3211529) (lf 999913472794427448) (lf 3211529) (lf 3211529))) (node (node (lf 14563877015) (lf 14362591318) (lf 14563877015) (lf 14563877015)) (node (lf 12685025441) (lf 1022401787740766228) (lf 12685025441) (lf 12685025441)) (node (lf 8781695141208057757862) (lf 1153035863346249742) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3473723)) (node (node (lf 999886538786652302) (lf 1035922479140945964) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 13758980235) (lf 1022425977802244128) (lf 13758980235) (lf 13758980235)) (node (lf 8523735087) (lf 8191102050933888303130) (lf 8523735087) (lf 8523735087)) (lf 3187075)))) (node (node (node (node (lf 548871) (lf 94568604278828) (lf 548871) (lf 548871)) (node (lf 95119098552483) (lf 7896026214343152943150) (lf 95119098552483) (lf 95119098552483)) (node (lf 121510062301325) (lf 124805576114212) (lf 121510062301325) (lf 121510062301325)) (node (lf 132507057856689) (lf 1153018272367902752) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1646761) (lf 12214919222) (lf 1646761) (lf 1646761)) (node (lf 90673421238059478307651596) (lf 138554572243056) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 52232641372183) (lf 124809334456382) (lf 52232641372183) (lf 52232641372183)) (node (lf 2089211) (lf 882796790993633318) (lf 2089211) (lf 2089211))) (node (node (lf 1812127763) (lf 126452897726542) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 9372081016405773746266) (lf 12550824083) (lf 12550824083)) (node (lf 52232909938767) (lf 1153018271025725452) (lf 52232909938767) (lf 52232909938767)) (node (lf 3277077) (lf 1153049060572987452) (lf 3277077) (lf 3277077))) (node (node (lf 102815008776339) (lf 1080976071359070284) (lf 102815008776339) (lf 102815008776339)) (node (lf 11953940561512800755716) (lf 1022401787874983958) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 909387) (lf 8191201126827155750932) (lf 909387) (lf 909387)) (lf 3457359))) (node (node (node (lf 1597579) (lf 138549069406332) (lf 1597579) (lf 1597579)) (node (lf 127005338427555) (lf 9371909855430677545006) (lf 127005338427555) (lf 127005338427555)) (node (lf 100948774286038799349235726) (lf 1022438072832983078) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 958547) (lf 8560181050895361425440) (lf 958547) (lf 958547))) (node (node (lf 7453250302387237781643) (lf 16912523388) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707709976289488437388) (lf 102261292908602) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 9076770979996205891734) (lf 1130517868967493702) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 14093884496544902529118) (lf 8191201142220318539824) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1237015) (lf 1135024762902249558) (lf 1237015) (lf 1237015)) (node (lf 1405154423445192728) (lf 1022431474018287628) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 6376071201) (lf 8191020979543525720078) (lf 6376071201) (lf 6376071201)) (node (lf 3277089) (lf 8117504250012521594950) (lf 3277089) (lf 3277089))) (node (node (lf 12684894349) (lf 1135033560538775654) (lf 12684894349) (lf 12684894349)) (node (lf 1035945575395639430) (lf 140752723296278) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2056395) (lf 1153011674626949142) (lf 2056395) (lf 2056395)) (lf 3490139))) (node (node (node (lf 319495) (lf 963864887183458348) (lf 319495) (lf 319495)) (node (lf 3825606697) (lf 117660227125306) (lf 3825606697) (lf 3825606697)) (node (lf 131955422757008) (lf 140749300326448) (lf 131955422757008) (lf 131955422757008)) (node (lf 1859763) (lf 792723698129174564) (lf 1859763) (lf 1859763))) (node (node (lf 96216999387275) (lf 1080963975053443126) (lf 96216999387275) (lf 96216999387275)) (node (lf 792729753094504590) (lf 9372080998813587701818) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 51133398212635) (lf 1044959922079203408) (lf 51133398212635) (lf 51133398212635)) (node (lf 17249050865) (lf 1153042462697816112) (lf 17249050865) (lf 17249050865))) (node (node (lf 1677910037) (lf 1144052852877934716) (lf 1677910037) (lf 1677910037)) (node (lf 173726931304492) (lf 1022420479036063758) (lf 173726931304492) (lf 173726931304492)) (node (lf 107598678076773038304280612) (lf 140747018272782) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244337) (lf 8191345279398627213400) (lf 3244337) (lf 3244337))) (node (node (lf 88521357582479) (lf 138550008840236) (lf 88521357582479) (lf 88521357582479)) (node (lf 14027399365) (lf 1022407286104293408) (lf 14027399365) (lf 14027399365)) (node (lf 16175177901) (lf 1153030366324899862) (lf 16175177901) (lf 16175177901)) (lf 3342697))) (node (node (node (lf 598041) (lf 95662746484743) (lf 598041) (lf 598041)) (node (lf 11611234467) (lf 16912449614) (lf 11611234467) (lf 11611234467)) (node (lf 14832836819) (lf 127558583386168) (lf 14832836819) (lf 14832836819)) (node (lf 16577781943) (lf 8191345250811324891172) (lf 16577781943) (lf 16577781943))) (node (node (lf 3288604689) (lf 1144016568389681159) (lf 3288604689) (lf 3288604689)) (node (lf 11879702701) (lf 1135026961187029070) (lf 11879702701) (lf 11879702701)) (node (lf 14832853197) (lf 140752723886174) (lf 14832853197) (lf 14832853197)) (node (lf 3326217) (lf 999920069864292408) (lf 3326217) (lf 3326217))) (node (node (lf 972865490711134356) (lf 16107421808) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 12617908384) (lf 1022408384810631188) (lf 12617908384) (lf 12617908384)) (node (lf 62129454243941) (lf 8191345238716696985614) (lf 62129454243941) (lf 62129454243941)) (lf 3309887)) (node (node (lf 1319071) (lf 9371909854331165917228) (lf 1319071) (lf 1319071)) (node (lf 1679437) (lf 1130517866417356832) (lf 1679437) (lf 1679437)) (node (lf 16175194287) (lf 140747823579162) (lf 16175194287) (lf 16175194287)) (lf 3416479)))) (node (node (node (node (lf 286739) (lf 1294471) (lf 286739) (lf 286739)) (node (lf 94569275629700) (lf 9371765740242601426990) (lf 94569275629700) (lf 94569275629700)) (node (lf 8707854109071898132676) (lf 1022435873675477028) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 141303419314353) (lf 7969840204539308245024) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1812045835) (lf 1089614) (lf 1812045835) (lf 1812045835)) (node (lf 103915728511141) (lf 8486340043499488362550) (lf 103915728511141) (lf 103915728511141)) (node (lf 119311441748119) (lf 127558583386174) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727329366077) (lf 8191237165519779430438) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12013723795) (lf 138546787237893) (lf 12013723795) (lf 12013723795)) (node (lf 34638441930775) (lf 1022399588180606988) (lf 34638441930775) (lf 34638441930775)) (node (lf 122610245099679) (lf 1153024868095590412) (lf 122610245099679) (lf 122610245099679)) (node (lf 3211543) (lf 140750776483902) (lf 3211543) (lf 3211543))) (node (node (lf 10805797005) (lf 131951999451214) (lf 10805797005) (lf 10805797005)) (node (lf 1630279) (lf 1022408384944848918) (lf 1630279) (lf 1630279)) (node (lf 109412288176133264657432618) (lf 1153029266679037972) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3244369))) (node (node (node (lf 7158066364012550996100) (lf 139648581034110) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 9298194936729743179822) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436465229) (lf 140752723427366) (lf 5436465229) (lf 5436465229)) (node (lf 974899) (lf 8191291205416773091360) (lf 974899) (lf 974899))) (node (node (lf 9887797121270128132100) (lf 17046757502) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 26941189316623) (lf 8043744288718243676218) (lf 26941189316623) (lf 26941189316623)) (node (lf 5973401673) (lf 1130525565549002822) (lf 5973401673) (lf 5973401673)) (node (lf 115457101795695841518534718) (lf 140749300023344) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10256777044238889312262) (lf 1135026961791287386) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 34638710399003) (lf 1022439170599796748) (lf 34638710399003) (lf 34638710399003)) (node (lf 6241787937) (lf 7674566188674247294990) (lf 6241787937) (lf 6241787937)) (node (lf 3260709) (lf 8191345269503022563398) (lf 3260709) (lf 3260709))) (node (node (lf 14832279693) (lf 6862972516317008347180) (lf 14832279693) (lf 14832279693)) (node (lf 5973286983) (lf 1022408385213284378) (lf 5973286983) (lf 5973286983)) (node (lf 1941613) (lf 8191147084731138834454) (lf 1941613) (lf 1941613)) (lf 3408225))) (node (node (node (lf 1368199) (lf 1035922479140667399) (lf 1368199) (lf 1368199)) (node (lf 11879653543) (lf 139650460008506) (lf 11879653543) (lf 11879653543)) (node (lf 6107619411) (lf 124807186710584) (lf 6107619411) (lf 6107619411)) (node (lf 8523800679) (lf 1044925280483213348) (lf 8523800679) (lf 8523800679))) (node (node (lf 711647915559436422) (lf 1135007170716205110) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1071953480082833550) (lf 1135019264605536332) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 104576584825607806998102042) (lf 1022438076188426328) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3195139) (lf 140750105313336) (lf 3195139) (lf 3195139))) (node (node (lf 2214797333) (lf 837765198806204462) (lf 2214797333) (lf 2214797333)) (node (lf 2072765) (lf 1130517865209397262) (lf 2072765) (lf 2072765)) (node (lf 108203214782563847118798886) (lf 990869989521604622) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424567) (lf 8560289170271767347292) (lf 3424567) (lf 3424567))) (node (node (lf 122606218076311) (lf 9371765739143089799212) (lf 122606218076311) (lf 122606218076311)) (node (lf 15638077641) (lf 124805307629600) (lf 15638077641) (lf 15638077641)) (node (lf 1957999) (lf 8191345243114743496726) (lf 1957999) (lf 1957999)) (lf 3506539))) (node (node (node (lf 1187975) (lf 981880385204600878) (lf 1187975) (lf 1187975)) (node (lf 12550791339) (lf 138552827412566) (lf 12550791339) (lf 12550791339)) (node (lf 14832836757) (lf 1022425979681292348) (lf 14832836757) (lf 14832836757)) (node (lf 17248887001) (lf 792724797640802342) (lf 17248887001) (lf 17248887001))) (node (node (lf 10805715087) (lf 1035940073541779532) (lf 10805715087) (lf 10805715087)) (node (lf 16174686383) (lf 1135033558256894030) (lf 16174686383) (lf 16174686383)) (node (lf 16980353243) (lf 8191020978444014092300) (lf 16980353243) (lf 16980353243)) (node (lf 3260685) (lf 140750105329724) (lf 3260685) (lf 3260685))) (node (node (lf 1270064574753816586) (lf 100066161967158) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 17181311136) (lf 137998641905684) (lf 17181311136) (lf 17181311136)) (node (lf 13282160193960214593576) (lf 8191029990041315360788) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3227973)) (node (node (lf 1319057) (lf 9298194935630231552044) (lf 1319057) (lf 1319057)) (node (lf 51132727140365) (lf 1130524463487221792) (lf 51132727140365) (lf 51132727140365)) (node (lf 1144046262788341934) (lf 8191246166121964421146) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3359103)))) (node (node (node (node (lf 1335429) (lf 10604306510) (lf 1335429) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 8043699246124900122670) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8707854107422429315212) (lf 140752723410980) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9445818464107210014896) (lf 972865486348337184) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 9597722763) (lf 14630469637) (lf 9597722763) (lf 9597722763)) (node (lf 130304812884133) (lf 1135007169977630774) (lf 130304812884133) (lf 130304812884133)) (node (lf 135804250415255) (lf 1130517868833275972) (lf 135804250415255) (lf 135804250415255)) (node (lf 14020088513050138345532) (lf 1153035864956862502) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1220629) (lf 139646903238734) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 1022407284762116108) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610177982622) (lf 8191246158425383026700) (lf 122610177982622) (lf 122610177982622)) (node (lf 3326231) (lf 990910671452045374) (lf 3326231) (lf 3326231))) (node (node (lf 12684845205) (lf 1135024764445753430) (lf 12684845205) (lf 12684845205)) (node (lf 98531217785703672605851654) (lf 1022425977131155478) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941707) (lf 8191327227616722354196) (lf 1941707) (lf 1941707)) (lf 3227993))) (node (node (node (lf 565253) (lf 11543814188) (lf 565253) (lf 565253)) (node (lf 1384489) (lf 119858981978166) (lf 1384489) (lf 1384489)) (node (lf 7583965261) (lf 1022424879364341808) (lf 7583965261) (lf 7583965261)) (node (lf 2056439) (lf 1153040262600785952) (lf 2056439) (lf 2056439))) (node (node (lf 11611021453) (lf 100060793061383) (lf 11611021453) (lf 11611021453)) (node (lf 34637770711055) (lf 8486484160886587736122) (lf 34637770711055) (lf 34637770711055)) (node (lf 1777879) (lf 1130522267685158992) (lf 1777879) (lf 1777879)) (node (lf 1153061709118554334) (lf 7969930285327948841008) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 118208171532435) (lf 1144034161180262490) (lf 118208171532435) (lf 118208171532435)) (node (lf 94905178124557991190806554) (lf 1022398488803180558) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1585318751787155488) (lf 1153011674090078222) (lf 1585318751787155488) (lf 1585318751787155488)) (node (lf 3227943) (lf 8117540284307098763344) (lf 3227943) (lf 3227943))) (node (node (lf 990879889287708812) (lf 9371729710346070769708) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 7047028805) (lf 1022431474957811738) (lf 7047028805) (lf 7047028805)) (node (lf 7584194605) (lf 140747555143702) (lf 7584194605) (lf 7584194605)) (lf 3391845))) (node (node (node (lf 204807) (lf 1144008871808172039) (lf 204807) (lf 204807)) (node (lf 15637815465) (lf 13691027532) (lf 15637815465) (lf 15637815465)) (node (lf 1794259) (lf 138001997414456) (lf 1794259) (lf 1794259)) (node (lf 2089207) (lf 999889283538468900) (lf 2089207) (lf 2089207))) (node (node (lf 1187857) (lf 102263641718842) (lf 1187857) (lf 1187857)) (node (lf 62125695688745) (lf 9371981929517390020684) (lf 62125695688745) (lf 62125695688745)) (node (lf 9224371956933029609626) (lf 140752723837016) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3416479) (lf 999906875724562488) (lf 3416479) (lf 3416479))) (node (node (lf 5972959257) (lf 12215107638) (lf 5972959257) (lf 5972959257)) (node (lf 69823216672815) (lf 1130525561790906382) (lf 69823216672815) (lf 69823216672815)) (node (lf 131407143297191) (lf 1153030365788028942) (lf 131407143297191) (lf 131407143297191)) (lf 3277113)) (node (node (lf 8191075032088930599054) (lf 9371783753541599313964) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 6107537483) (lf 124805307678752) (lf 6107537483) (lf 6107537483)) (node (lf 7584210991) (lf 8191075029336124031002) (lf 7584210991) (lf 7584210991)) (lf 3457393))) (node (node (node (lf 1253509) (lf 1080959575597105159) (lf 1253509) (lf 1253509)) (node (lf 6862972516324592599178) (lf 131956025983066) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 120960776290452) (lf 1022439173821022268) (lf 120960776290452) (lf 120960776290452)) (node (lf 16510681304) (lf 1153018272770555942) (lf 16510681304) (lf 16510681304))) (node (node (lf 11879456909) (lf 1144026464598868044) (lf 11879456909) (lf 11879456909)) (node (lf 16174686377) (lf 1144052852273938510) (lf 16174686377) (lf 16174686377)) (node (lf 16980353229) (lf 8117288045344570212364) (lf 16980353229) (lf 16980353229)) (node (lf 3211535) (lf 8191291220809935880252) (lf 3211535) (lf 3211535))) (node (node (lf 10671579275) (lf 1144014371514466358) (lf 10671579275) (lf 10671579275)) (node (lf 13356277955) (lf 1022431474555158548) (lf 13356277955) (lf 13356277955)) (node (lf 15638257833) (lf 8191075026037589147668) (lf 15638257833) (lf 15638257833)) (lf 3162439)) (node (node (lf 11476967587) (lf 102266258800686) (lf 11476967587) (lf 11476967587)) (node (lf 100344827939109294114947084) (lf 1044959918857977888) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13577312605488510992432) (lf 8191345245313766752282) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3473791))))) (node (node (node (node (node (lf 90119) (lf 131950455947269) (lf 90119) (lf 90119)) (node (lf 1351717) (lf 138550143057966) (lf 1351717) (lf 1351717)) (node (lf 130306155323589) (lf 1022413883442593828) (lf 130306155323589) (lf 130306155323589)) (node (lf 141303419363537) (lf 7969786161343779700768) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1646737) (lf 1144009971319816199) (lf 1646737) (lf 1646737)) (node (lf 33538393350157) (lf 17046683748) (lf 33538393350157) (lf 33538393350157)) (node (lf 52232775721031) (lf 124807857881150) (lf 52232775721031) (lf 52232775721031)) (node (lf 1007707) (lf 846767993571999782) (lf 1007707) (lf 1007707))) (node (node (lf 1204243) (lf 119855827861582) (lf 1204243) (lf 1204243)) (node (lf 12282388643) (lf 9372081014206750490710) (lf 12282388643) (lf 12282388643)) (node (lf 6376054863) (lf 747674508118507532) (lf 6376054863) (lf 6376054863)) (node (lf 3178773) (lf 8191345264005464424508) (lf 3178773) (lf 3178773))) (node (node (lf 12550627467) (lf 1144016570537721914) (lf 12550627467) (lf 12550627467)) (node (lf 1613893) (lf 1130525562193559572) (lf 1613893) (lf 1613893)) (node (lf 893003) (lf 1153018271562596372) (lf 893003) (lf 893003)) (lf 3457357))) (node (node (node (lf 1597575) (lf 131951999639664) (lf 1597575) (lf 1597575)) (node (lf 127005338443943) (lf 1144009971320078382) (lf 127005338443943) (lf 127005338443943)) (node (lf 43435743043599) (lf 1022424878693253158) (lf 43435743043599) (lf 43435743043599)) (node (lf 974965) (lf 8191237162221244547104) (lf 974965) (lf 974965))) (node (node (lf 13624270987) (lf 15436128358) (lf 13624270987) (lf 13624270987)) (node (lf 8707655931444491223180) (lf 9372080996614564446262) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 9076798002144061571270) (lf 1044959921273897028) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445872513899808129212) (lf 999895880608186416) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10268876947) (lf 1035945571099918422) (lf 10268876947) (lf 10268876947)) (node (lf 1107986125593821334) (lf 124803965501452) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6376104017) (lf 1153040261258608652) (lf 6376104017) (lf 6376104017)) (node (lf 3178785) (lf 140752387293246) (lf 3178785) (lf 3178785))) (node (node (lf 10805747853) (lf 126454441230436) (lf 10805747853) (lf 10805747853)) (node (lf 1035937878814244998) (lf 1022439171270885398) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1958059) (lf 8191075027137100775446) (lf 1958059) (lf 1958059)) (lf 3391835))) (node (node (node (lf 1105927) (lf 837764092583575559) (lf 1105927) (lf 1105927)) (node (lf 3288670245) (lf 139650191573046) (lf 3288670245) (lf 3288670245)) (node (lf 131955422757064) (lf 1022439173015715888) (lf 131955422757064) (lf 131955422757064)) (node (lf 2056403) (lf 747687702258040868) (lf 2056403) (lf 2056403))) (node (node (lf 9961448974183116652550) (lf 981884783385329718) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 131403519221903) (lf 8855473085556978401338) (lf 131403519221903) (lf 131403519221903)) (node (lf 1777817) (lf 1022439175163199568) (lf 1777817) (lf 1777817)) (node (lf 17249067249) (lf 8191327243009885143088) (lf 17249067249) (lf 17249067249))) (node (node (lf 7896026202252887867526) (lf 1135033558256893959) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1126002723126591642) (lf 1022408384407977998) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1859747) (lf 8191147080333092323342) (lf 1859747) (lf 1859747)) (node (lf 3457327) (lf 8560289163674697580624) (lf 3457327) (lf 3457327))) (node (node (lf 88521357615255) (lf 119858310889516) (lf 88521357615255) (lf 88521357615255)) (node (lf 14027399367) (lf 1130525562596212762) (lf 14027399367) (lf 14027399367)) (node (lf 7315497005) (lf 140747555192854) (lf 7315497005) (lf 7315497005)) (lf 3457383))) (node (node (node (lf 335889) (lf 837765192095219719) (lf 335889) (lf 335889)) (node (lf 3959808043) (lf 14630469710) (lf 3959808043) (lf 3959808043)) (node (lf 14430134419) (lf 124809334456376) (lf 14430134419) (lf 14430134419)) (node (lf 17114783959) (lf 8191291207615796346916) (lf 17114783959) (lf 17114783959))) (node (node (lf 2214731789) (lf 1080966174210916410) (lf 2214731789) (lf 2214731789)) (node (lf 11216124826914795094032) (lf 1080981565829988430) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8389369947) (lf 140754334482524) (lf 8389369947) (lf 8389369947)) (node (lf 3227913) (lf 140751447654456) (lf 3227913) (lf 3227913))) (node (node (lf 10805780629) (lf 14631026778) (lf 10805780629) (lf 10805780629)) (node (lf 17248526513) (lf 1022405086275698708) (lf 17248526513) (lf 17248526513)) (node (lf 9076843046387410583718) (lf 8117540248023215046670) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3522875)) (node (node (lf 1318945) (lf 1135001672419491884) (lf 1318945) (lf 1318945)) (node (lf 14698504387) (lf 1130512368859136032) (lf 14698504387) (lf 14698504387)) (node (lf 7449731119) (lf 8191147086930162090010) (lf 7449731119) (lf 7449731119)) (lf 3219847)))) (node (node (node (node (lf 155659) (lf 94568604295212) (lf 155659) (lf 155659)) (node (lf 774711505958748292) (lf 8043600166933097791534) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 130306155323533) (lf 1022424878559035428) (lf 130306155323533) (lf 130306155323533)) (node (lf 141303419347153) (lf 936836688792453152) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 7379454317793767374980) (lf 12483338298) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318390292645) (lf 139654083887216) (lf 97318390292645) (lf 97318390292645)) (node (lf 103367511432038939215151174) (lf 138003473989694) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056411) (lf 990883183661137958) (lf 2056411) (lf 2056411))) (node (node (lf 10134659219) (lf 131950321729614) (lf 10134659219) (lf 10134659219)) (node (lf 837769598262853778) (lf 1144046255204073572) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 69825364451415) (lf 999876089398886412) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293461) (lf 140750642249790) (lf 3293461) (lf 3293461))) (node (node (lf 102815008776331) (lf 1135019266887614540) (lf 102815008776331) (lf 102815008776331)) (node (lf 13758931139) (lf 1022405086409916438) (lf 13758931139) (lf 13758931139)) (node (lf 909355) (lf 1153024868632461332) (lf 909355) (lf 909355)) (lf 3490127))) (node (node (node (lf 1335443) (lf 139648580960261) (lf 1335443) (lf 1335443)) (node (lf 127005875298467) (lf 9298140893534214635566) (lf 127005875298467) (lf 127005875298467)) (node (lf 100949364644900102929465358) (lf 1022439172344627238) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 958515) (lf 1153030366995988512) (lf 958515) (lf 958515))) (node (node (lf 1155085) (lf 16912539772) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 1035930175722340410) (lf 1433647) (lf 1433647)) (node (lf 9076798002144061472918) (lf 1022435875957178438) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14093884496544902529086) (lf 1153024870511509552) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10256632912558071889926) (lf 1144031962022789206) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1405154423445192728) (lf 1130517865075179532) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 6376005665) (lf 8117243010447808053262) (lf 6376005665) (lf 6376005665)) (node (lf 3178789) (lf 8191291226307494019142) (lf 3178789) (lf 3178789))) (node (node (lf 14832377997) (lf 1144046257351671920) (lf 14832377997) (lf 14832377997)) (node (lf 1646665) (lf 1022405086678351898) (lf 1646665) (lf 1646665)) (node (lf 2056363) (lf 8117315072439892623382) (lf 2056363) (lf 2056363)) (lf 3539291))) (node (node (node (lf 581639) (lf 94566926286892) (lf 581639) (lf 581639)) (node (lf 7046832169) (lf 119859250413626) (lf 7046832169) (lf 7046832169)) (node (lf 131955422724240) (lf 140752723509296) (lf 131955422724240) (lf 131955422724240)) (node (lf 1728691) (lf 8191147092427720228900) (lf 1728691) (lf 1728691))) (node (node (lf 96217938927759) (lf 1080963973643681799) (lf 96217938927759) (lf 96217938927759)) (node (lf 1071953480082866342) (lf 981896874993238092) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 104576584825608357357961290) (lf 1130531063778312272) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2105597) (lf 1153043562209460272) (lf 2105597) (lf 2105597))) (node (node (lf 2214797335) (lf 11544018988) (lf 2214797335) (lf 2214797335)) (node (lf 12685107373) (lf 1022424877082640398) (lf 12685107373) (lf 12685107373)) (node (lf 1892455) (lf 1153024868229808142) (lf 1892455) (lf 1892455)) (node (lf 3260721) (lf 1153042465382170712) (lf 3260721) (lf 3260721))) (node (node (lf 122606352326807) (lf 139649520484396) (lf 122606352326807) (lf 122606352326807)) (node (lf 14564270277) (lf 1022408385615937568) (lf 14564270277) (lf 14564270277)) (node (lf 16980484301) (lf 8117504223624242528278) (lf 16980484301) (lf 16980484301)) (lf 3359083))) (node (node (node (lf 598057) (lf 95666571952174) (lf 598057) (lf 598057)) (node (lf 12550774955) (lf 17046683726) (lf 12550774955) (lf 12550774955)) (node (lf 14564352197) (lf 17181728824) (lf 14564352197) (lf 14564352197)) (node (lf 16577650871) (lf 1153042461892509732) (lf 16577650871) (lf 16577650871))) (node (node (lf 5436088337) (lf 1144016568994218042) (lf 5436088337) (lf 5436088337)) (node (lf 132503030849709) (lf 1144034160575987790) (lf 132503030849709) (lf 132503030849709)) (node (lf 16980353243) (lf 140754334498910) (lf 16980353243) (lf 16980353243)) (node (lf 3178765) (lf 1044957166320730168) (lf 3178765) (lf 3178765))) (node (node (lf 1269787) (lf 16912728188) (lf 1269787) (lf 1269787)) (node (lf 17181409456) (lf 1022413882368851988) (lf 17181409456) (lf 17181409456)) (node (lf 62129454227497) (lf 8560289127390813863950) (lf 62129454227497) (lf 62129454227497)) (lf 3350935)) (node (node (lf 10805829785) (lf 8855419034664868462636) (lf 10805829785) (lf 10805829785)) (node (lf 42336231399437) (lf 1022435873407041568) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114718439) (lf 1153024869035114522) (lf 17114718439) (lf 17114718439)) (lf 3441021)))) (node (node (node (node (lf 548883) (lf 100066162434102) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 8486340039101441851438) (lf 1368103) (lf 1368103)) (node (lf 8117504253868195217548) (lf 1022438072698765348) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132506789224625) (lf 8117414157129253093408) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2885787659) (lf 1105998) (lf 2885787659) (lf 2885787659)) (node (lf 97318390243469) (lf 9297996782744185028662) (lf 97318390243469) (lf 97318390243469)) (node (lf 122610110881991) (lf 17181728830) (lf 122610110881991) (lf 122610110881991)) (node (lf 14020088513050675347548) (lf 8191246172719034187814) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14161207443) (lf 138546787237895) (lf 14161207443) (lf 14161207443)) (node (lf 31339772698647) (lf 1022401787203895308) (lf 31339772698647) (lf 31339772698647)) (node (lf 140202699612319) (lf 999876089398935564) (lf 140202699612319) (lf 140202699612319)) (node (lf 3227927) (lf 990906273405468734) (lf 3227927) (lf 3227927))) (node (node (lf 12684894363) (lf 138549069316174) (lf 12684894363) (lf 12684894363)) (node (lf 47834058006599) (lf 1022413882503069718) (lf 47834058006599) (lf 47834058006599)) (node (lf 1958125) (lf 8191246162823429537812) (lf 1958125) (lf 1958125)) (lf 3424599))) (node (node (node (lf 106501) (lf 783720902088310828) (lf 106501) (lf 106501)) (node (lf 8486322021408760414342) (lf 9372080992216517935150) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 62127843434573) (lf 124806381371440) (lf 62127843434573) (lf 62127843434573)) (node (lf 811091) (lf 1153035864554209312) (lf 811091) (lf 811091))) (node (node (lf 9887797121270329483268) (lf 837769590141796359) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 34637904994319) (lf 8486466146488078221370) (lf 34637904994319) (lf 34637904994319)) (node (lf 5973401625) (lf 1044959921408114758) (lf 5973401625) (lf 5973401625)) (node (lf 9445881521099734106334) (lf 1153029268558086192) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 100615985504407) (lf 1135026961925505114) (lf 100615985504407) (lf 100615985504407)) (node (lf 94905178124558541550665770) (lf 1130525561656688652) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 5973352481) (lf 7969714093854136991758) (lf 5973352481) (lf 5973352481)) (node (lf 3309861) (lf 1153042464174211142) (lf 3309861) (lf 3309861))) (node (node (lf 14832607381) (lf 8043564137036567134252) (lf 14832607381) (lf 14832607381)) (node (lf 7047028807) (lf 1022420479841370138) (lf 7047028807) (lf 7047028807)) (node (lf 7584194661) (lf 1153018271696814102) (lf 7584194661) (lf 7584194661)) (lf 3473761))) (node (node (node (lf 1630343) (lf 1080958477495304236) (lf 1630343) (lf 1630343)) (node (lf 15637749927) (lf 13690847308) (lf 15637749927) (lf 15637749927)) (node (lf 5839151123) (lf 15234220088) (lf 5839151123) (lf 5839151123)) (node (lf 8523800663) (lf 140748494667812) (lf 8523800663) (lf 8523800663))) (node (node (lf 783705509597364358) (lf 1144014369366392839) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1071952929991475342) (lf 1144026463994495052) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 122610379350171) (lf 1022439175700070488) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260675) (lf 120952453578808) (lf 3260675) (lf 3260675))) (node (node (lf 3825410069) (lf 1080959578684653614) (lf 3825410069) (lf 3825410069)) (node (lf 34638576148527) (lf 1022435872199081998) (lf 34638576148527) (lf 34638576148527)) (node (lf 108203214782563297027211302) (lf 999877188910563342) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3178809) (lf 1153043565162250332) (lf 3178809) (lf 3178809))) (node (node (lf 122606218076303) (lf 7896044227642150830124) (lf 122606218076303) (lf 122606218076303)) (node (lf 15638143177) (lf 137999447162912) (lf 15638143177) (lf 15638143177)) (node (lf 7584211047) (lf 1153042460952985622) (lf 7584211047) (lf 7584211047)) (lf 3285391))) (node (node (node (lf 1384583) (lf 981880385338818606) (lf 1384583) (lf 1384583)) (node (lf 11745452171) (lf 139652339056726) (lf 11745452171) (lf 11745452171)) (node (lf 14564237461) (lf 1022431477239513148) (lf 14564237461) (lf 14564237461)) (node (lf 140753999036632) (lf 8117360117232259432486) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 11879456911) (lf 1080976068271767559) (lf 11879456911) (lf 11879456911)) (node (lf 11879686313) (lf 1144040757645852750) (lf 11879686313) (lf 11879686313)) (node (lf 16980353229) (lf 8191029985643268849676) (lf 16980353229) (lf 16980353229)) (node (lf 3293453) (lf 1153029269363392572) (lf 3293453) (lf 3293453))) (node (node (lf 1270064576834265106) (lf 963870386419318838) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 140750106263712) (lf 1022424877485293588) (lf 140750106263712) (lf 140750106263712)) (node (lf 16175145191) (lf 1153003977911222292) (lf 16175145191) (lf 16175145191)) (lf 3260741)) (node (node (lf 1335331) (lf 9298239971626505338924) (lf 1335331) (lf 1335331)) (node (lf 51132458639373) (lf 999887084851019808) (lf 51132458639373) (lf 51132458639373)) (node (lf 1974385) (lf 8117504225823265783834) (lf 1974385) (lf 1974385)) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 117658348478550) (lf 1597573) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 9298077843139431333934) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8707854109071898083468) (lf 1022413883576811558) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8892402629997261095088) (lf 990879885126254624) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10403029131) (lf 14630821978) (lf 10403029131) (lf 10403029131)) (node (lf 130303739076749) (lf 9298122883533751631926) (lf 130303739076749) (lf 130303739076749)) (node (lf 122609976631447) (lf 1022435875822960708) (lf 122609976631447) (lf 122609976631447)) (node (lf 114852565098911132447113276) (lf 8191327237512327004198) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1243006692703223812) (lf 139647037456462) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 135801968320663) (lf 1022408384273760268) (lf 135801968320663) (lf 135801968320663)) (node (lf 1144036915530088606) (lf 8191291194421656813580) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3162395) (lf 999917870841004094) (lf 3162395) (lf 3162395))) (node (node (lf 14832328853) (lf 1144031963700510806) (lf 14832328853) (lf 14832328853)) (node (lf 98531217821732469624815622) (lf 1022431474689376278) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941675) (lf 8191345242015231868948) (lf 1941675) (lf 1941675)) (lf 3277145))) (node (node (node (lf 1155205) (lf 11543085063) (lf 1155205) (lf 1155205)) (node (lf 2751782949) (lf 12214632502) (lf 2751782949) (lf 2751782949)) (node (lf 62127843418129) (lf 1022431476434206768) (lf 62127843418129) (lf 62127843418129)) (node (lf 2023651) (lf 8191345248612301635616) (lf 2023651) (lf 2023651))) (node (node (lf 13758505101) (lf 100064618463286) (lf 13758505101) (lf 13758505101)) (node (lf 91277957943850287122169894) (lf 9298140900131284402234) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14564384921) (lf 990906273875329104) (lf 14564384921) (lf 14564384921)) (node (lf 1148555360443678942) (lf 8117504237917893689392) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 118209782145171) (lf 126452763508836) (lf 118209782145171) (lf 118209782145171)) (node (lf 1126003273486450858) (lf 1022399588314824718) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 827491) (lf 8117315068041846112270) (lf 827491) (lf 827491)) (node (lf 3260711) (lf 8191327260602071187536) (lf 3260711) (lf 3260711))) (node (node (lf 990895282853200020) (lf 100067101294636) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 5973352521) (lf 1022435873004388378) (lf 5973352521) (lf 5973352521)) (node (lf 8389501029) (lf 8191201127926667378710) (lf 8389501029) (lf 8389501029)) (lf 3424613))) (node (node (node (lf 335879) (lf 11678031918) (lf 335879) (lf 335879)) (node (lf 1044931881915957412) (lf 126457528238156) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1728707) (lf 124808529051704) (lf 1728707) (lf 1728707)) (node (lf 2023655) (lf 140748494716964) (lf 2023655) (lf 2023655))) (node (node (lf 1140973581) (lf 963872583899070522) (lf 1140973581) (lf 1140973581)) (node (lf 62125695672361) (lf 9372026965513663807564) (lf 62125695672361) (lf 62125695672361)) (node (lf 9224362949183415074970) (lf 1022439175968505948) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3514795) (lf 999907975236206648) (lf 3514795) (lf 3514795))) (node (node (lf 5973155865) (lf 12483543098) (lf 5973155865) (lf 5973155865)) (node (lf 1432179320012849198) (lf 1044959917650018318) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 135805189808295) (lf 7969930266636251168782) (lf 135805189808295) (lf 135805189808295)) (lf 3309881)) (node (node (lf 999887088878043286) (lf 8043699245025388494892) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 6107553867) (lf 137999447212064) (lf 6107553867) (lf 6107553867)) (node (lf 8523735143) (lf 1153009475872096282) (lf 8523735143) (lf 8523735143)) (lf 3482023))) (node (node (node (lf 1384581) (lf 1080959577141149742) (lf 1384581) (lf 1384581)) (node (lf 1417261) (lf 138553095848026) (lf 1417261) (lf 1417261)) (node (lf 118761350267028) (lf 1130525564877914172) (lf 118761350267028) (lf 118761350267028)) (node (lf 140753999036632) (lf 990883183661088806) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 14026940557) (lf 117656670355534) (lf 14026940557) (lf 14026940557)) (node (lf 16174686353) (lf 9298140915524447191126) (lf 16174686353) (lf 16174686353)) (node (lf 1826911) (lf 8191075021639542636556) (lf 1826911) (lf 1826911)) (node (lf 3244303) (lf 1153035866433257532) (lf 3244303) (lf 3244303))) (node (node (lf 12550660251) (lf 102265185222714) (lf 12550660251) (lf 12550660251)) (node (lf 13624713411) (lf 1130517865612050452) (lf 13624713411) (lf 13624713411)) (node (lf 16175145161) (lf 8191093040436098662420) (lf 16175145161) (lf 16175145161)) (lf 3211591)) (node (node (lf 12013838499) (lf 112161863598126) (lf 12013838499) (lf 12013838499)) (node (lf 100344827939109294114897932) (lf 1130531060557086752) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13577312605488510795824) (lf 1153043560733065242) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3506559))))) (node (node (node (node (node (lf 155655) (lf 131950321729543) (lf 155655) (lf 155655)) (node (lf 10773096719422698307588) (lf 139649654702126) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 114912724033677) (lf 124805576065060) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507191877809) (lf 8117360113933724549152) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1384601) (lf 1144009971924451374) (lf 1384601) (lf 1384601)) (node (lf 33538124849165) (lf 131956831289446) (lf 33538124849165) (lf 33538124849165)) (node (lf 52232775720983) (lf 124808529051710) (lf 52232775720983) (lf 52232775720983)) (node (lf 1007675) (lf 8191201136722760400934) (lf 1007675) (lf 1007675))) (node (node (lf 1543675923) (lf 126452763508814) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 1035947767908565082) (lf 12282388627) (lf 12282388627)) (node (lf 8523604055) (lf 8191102043237306908684) (lf 8523604055) (lf 8523604055)) (node (lf 3195157) (lf 1153042463503122492) (lf 3195157) (lf 3195157))) (node (node (lf 14698111115) (lf 112160789872716) (lf 14698111115) (lf 14698111115)) (node (lf 11953832472922519257092) (lf 1044959918052671508) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 892971) (lf 999880487445397524) (lf 892971) (lf 892971)) (lf 3408207))) (node (node (node (lf 1204363) (lf 138549069389948) (lf 1204363) (lf 1204363)) (node (lf 127005875314855) (lf 8043744282121173909550) (lf 127005875314855) (lf 127005875314855)) (node (lf 52232104501263) (lf 1022425978204897318) (lf 52232104501263) (lf 52232104501263)) (node (lf 1007733) (lf 8560172043696106668064) (lf 1007733) (lf 1007733))) (node (node (lf 11476885643) (lf 15436144742) (lf 11476885643) (lf 11476885643)) (node (lf 8707709976289488486540) (lf 8486421110491804434490) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8191327264458147414166) (lf 140752723673156) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1139548160517701820) (lf 1044931877552980016) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1220755) (lf 1080981567239487574) (lf 1220755) (lf 1220755)) (node (lf 135252212498582) (lf 1022424876948422668) (lf 135252212498582) (lf 135252212498582)) (node (lf 6376103969) (lf 8191345237617185357836) (lf 6376103969) (lf 6376103969)) (node (lf 3211553) (lf 8191291225207982391364) (lf 3211553) (lf 3211553))) (node (node (lf 12684894357) (lf 131951999451236) (lf 12684894357) (lf 12684894357)) (node (lf 8486466154191170060422) (lf 1130525562327777302) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1859787) (lf 1153009475603660822) (lf 1859787) (lf 1859787)) (lf 3440987))) (node (node (node (lf 122887) (lf 918828887084204039) (lf 122887) (lf 122887)) (node (lf 3825541157) (lf 112162668904506) (lf 3825541157) (lf 3825541157)) (node (lf 114912656949392) (lf 1130525564072607792) (lf 114912656949392) (lf 114912656949392)) (node (lf 2056371) (lf 8191102056431446442020) (lf 2056371) (lf 2056371))) (node (node (lf 9961593089371192508422) (lf 1035927978779656246) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 96218744414351) (lf 9298194943326812946490) (lf 96218744414351) (lf 96218744414351)) (node (lf 1794139) (lf 999913474740699216) (lf 1794139) (lf 1794139)) (node (lf 2105599) (lf 1153040263674527792) (lf 2105599) (lf 2105599))) (node (node (lf 7896026205551489900678) (lf 1135033558995271782) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1548349) (lf 1022413881966198798) (lf 1548349) (lf 1548349)) (node (lf 57731139018789) (lf 1153018271159943182) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178801) (lf 1153043564356943952) (lf 3178801) (lf 3178801))) (node (node (lf 88521357615247) (lf 11543543852) (lf 88521357615247) (lf 88521357615247)) (node (lf 14564270279) (lf 1044959918455324698) (lf 14564270279) (lf 14564270279)) (node (lf 16980517101) (lf 8191237156723686408214) (lf 16980517101) (lf 16980517101)) (lf 3228009))) (node (node (node (lf 598033) (lf 837765197262700590) (lf 598033) (lf 598033)) (node (lf 3959775243) (lf 15435874382) (lf 3959775243) (lf 3959775243)) (node (lf 14698569923) (lf 124809468690488) (lf 14698569923) (lf 14698569923)) (node (lf 17114783927) (lf 8191327236412815376420) (lf 17114783927) (lf 17114783927))) (node (node (lf 3288473613) (lf 1135009369605242938) (lf 3288473613) (lf 3288473613)) (node (lf 11216124826914660876304) (lf 1135024762163740750) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 68725718605901) (lf 1044959923018727518) (lf 68725718605901) (lf 68725718605901)) (node (lf 3260681) (lf 990910671452045368) (lf 3260681) (lf 3260681))) (node (node (lf 14563877013) (lf 1294436) (lf 14563877013) (lf 14563877013)) (node (lf 17248526497) (lf 1130491477332590612) (lf 17248526497) (lf 17248526497)) (node (lf 9076870067985174806694) (lf 8191327224318187470862) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3309885)) (node (node (lf 158331889188880) (lf 8043744281021662281772) (lf 158331889188880) (lf 158331889188880)) (node (lf 14698504331) (lf 936836690067718176) (lf 14698504331) (lf 14698504331)) (node (lf 16175194343) (lf 1153018271965249562) (lf 16175194343) (lf 16175194343)) (lf 3375485)))) (node (node (node (node (lf 286731) (lf 95668115922990) (lf 286731) (lf 286731)) (node (lf 92370051022980) (lf 8486322024702932336686) (lf 92370051022980) (lf 92370051022980)) (node (lf 121509793800333) (lf 1022425978070679588) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057660081) (lf 972865486348288032) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1138699) (lf 13691297868) (lf 1138699) (lf 1138699)) (node (lf 103915460059301) (lf 139654889193596) (lf 103915460059301) (lf 103915460059301)) (node (lf 103367511432038939215151126) (lf 124809468690494) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056379) (lf 999890383050096678) (lf 2056379) (lf 2056379))) (node (node (lf 10403094675) (lf 131948912164871) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 1022395190134030348) (lf 1499191) (lf 1499191)) (node (lf 69825364451407) (lf 140746884055052) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326229) (lf 936857579513495614) (lf 3326229) (lf 3326229))) (node (node (lf 8043618172539877081226) (lf 117658348077134) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 13758963909) (lf 1130491477466808342) (lf 13758963909) (lf 13758963909)) (node (lf 811051) (lf 999880487445446676) (lf 811051) (lf 811051)) (lf 3178833))) (node (node (node (lf 1597587) (lf 139648581017726) (lf 1597587) (lf 1597587)) (node (lf 127005875364007) (lf 9371927869829187059758) (lf 127005875364007) (lf 127005875364007)) (node (lf 100949364644899552838074382) (lf 1130525563401519142) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 974947) (lf 7969930276531855818784) (lf 974947) (lf 974947))) (node (node (lf 9887652990688889487364) (lf 17046683653) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26941189349391) (lf 1135009369000886330) (lf 26941189349391) (lf 26941189349391)) (node (lf 9076798001593970114710) (lf 1022438074980466758) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14093884496544902398014) (lf 990888681219276848) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10256777027746147745798) (lf 1144031962157006934) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 171527639466008) (lf 1022435872064864268) (lf 171527639466008) (lf 171527639466008)) (node (lf 6241853521) (lf 8191029986742780477454) (lf 6241853521) (lf 6241853521)) (node (lf 3195173) (lf 1153035867104346182) (lf 3195173) (lf 3195173))) (node (node (lf 14832607393) (lf 1144052854421438588) (lf 14832607393) (lf 14832607393)) (node (lf 4899528773) (lf 1130491477735243802) (lf 4899528773) (lf 4899528773)) (node (lf 1663147) (lf 8191102048734865047574) (lf 1663147) (lf 1663147)) (lf 3318163))) (node (node (node (lf 1171591) (lf 94564711235591) (lf 1171591) (lf 1171591)) (node (lf 7046897705) (lf 12483067962) (lf 7046897705) (lf 7046897705)) (node (lf 1080978823225868432) (lf 140749300523056) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1126035161941164210) (lf 8560081973902582349860) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 96217938911371) (lf 1080963975187660854) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781442908838841073806) (lf 112156897558604) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 104576584825608357357961242) (lf 140752723771472) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249050865) (lf 1153049059767681072) (lf 17249050865) (lf 17249050865))) (node (node (lf 3825410071) (lf 11678236718) (lf 3825410071) (lf 3825410071)) (node (lf 1548475) (lf 1022425976594284558) (lf 1548475) (lf 1548475)) (node (lf 57731273252903) (lf 891790796243058702) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309873) (lf 8560289168072744091736) (lf 3309873) (lf 3309873))) (node (node (lf 122606352326799) (lf 6863008545114027376684) (lf 122606352326799) (lf 122606352326799)) (node (lf 15638012101) (lf 1022413883174158368) (lf 15638012101) (lf 15638012101)) (node (lf 15906480301) (lf 8191291199919214952470) (lf 15906480301) (lf 15906480301)) (lf 3391851))) (node (node (node (lf 79791760605869320014184452) (lf 963865983540641799) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11611234443) (lf 119861129461846) (lf 11611234443) (lf 11611234443)) (node (lf 14564352149) (lf 124807186726972) (lf 14564352149) (lf 14564352149)) (node (lf 17249001689) (lf 1153043561404153892) (lf 17249001689) (lf 17249001689))) (node (node (lf 5436219409) (lf 981896878013235276) (lf 5436219409) (lf 5436219409)) (node (lf 11879702697) (lf 131948912345166) (lf 11879702697) (lf 11879702697)) (node (lf 1810651) (lf 140753059471464) (lf 1810651) (lf 1810651)) (node (lf 3195149) (lf 140752387293240) (lf 3195149) (lf 3195149))) (node (node (lf 50031738707979) (lf 17046945918) (lf 50031738707979) (lf 50031738707979)) (node (lf 17181409440) (lf 124804502323220) (lf 17181409440) (lf 17181409440)) (node (lf 13282128667113555558440) (lf 1153043559927758862) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3547567)) (node (node (lf 10805829777) (lf 9298140892434703007788) (lf 10805829777) (lf 10805829777)) (node (lf 51132727140421) (lf 1130522264463933472) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040911023) (lf 999883785980330010) (lf 16040911023) (lf 16040911023)) (lf 3473789)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102265185689658) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 9297996778346138517550) (lf 56628540203047) (lf 56628540203047)) (node (lf 8707800064226900869260) (lf 1022439172210409508) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 141303419117745) (lf 8191201133424225517600) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 5033271307) (lf 14362386518) (lf 5033271307) (lf 5033271307)) (node (lf 130304007577765) (lf 981884780365332534) (lf 130304007577765) (lf 130304007577765)) (node (lf 122610110881943) (lf 1022425980218163268) (lf 122610110881943) (lf 122610110881943)) (node (lf 14020088513050675347516) (lf 1153030367398641702) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12013756563) (lf 138547525812302) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 1022405085738827788) (lf 34638307581975) (lf 34638307581975)) (node (lf 140202699579551) (lf 140746884104204) (lf 140202699579551) (lf 140202699579551)) (node (lf 3277079) (lf 999913472794427454) (lf 3277079) (lf 3277079))) (node (node (lf 14832378011) (lf 139648580960334) (lf 14832378011) (lf 14832378011)) (node (lf 56630687948871) (lf 124804636540950) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941731) (lf 8191291198819703324692) (lf 1941731) (lf 1941731)) (lf 3473751))) (node (node (node (lf 172037) (lf 783720896249823239) (lf 172037) (lf 172037)) (node (lf 8486322024707362447494) (lf 112162400469046) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 7583965263) (lf 1022420481317765168) (lf 7583965263) (lf 7583965263)) (node (lf 811059) (lf 8117540257918819696672) (lf 811059) (lf 811059))) (node (node (lf 11610988683) (lf 918834388467810358) (lf 11610988683) (lf 11610988683)) (node (lf 25841409253391) (lf 9298122885732774887482) (lf 25841409253391) (lf 25841409253391)) (node (lf 1549287205854838808) (lf 140752723689542) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 1153061709118619886) (lf 8191246178216592326704) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 118208171548823) (lf 1144034160575987717) (lf 118208171548823) (lf 118208171548823)) (node (lf 94905178124558541550600218) (lf 1044959917515800588) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1585318752055656528) (lf 8117288046444081840142) (lf 1585318752055656528) (lf 1585318752055656528)) (node (lf 3162407) (lf 8560289158177139441734) (lf 3162407) (lf 3162407))) (node (node (lf 14832607373) (lf 8855220876281263800364) (lf 14832607373) (lf 14832607373)) (node (lf 5436416069) (lf 1022424877887946778) (lf 5436416069) (lf 5436416069)) (node (lf 8389533805) (lf 990874387568066582) (lf 8389533805) (lf 8389533805)) (lf 3490145))) (node (node (node (lf 57349) (lf 1080958476085460999) (lf 57349) (lf 57349)) (node (lf 11879653541) (lf 117661435084876) (lf 11879653541) (lf 11879653541)) (node (lf 6107586627) (lf 16844832824) (lf 6107586627) (lf 6107586627)) (node (lf 8523800631) (lf 8191201135623248773156) (lf 8523800631) (lf 8523800631))) (node (node (lf 783713206245908614) (lf 918836587625283642) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1450033) (lf 9371927886321861476428) (lf 1450033) (lf 1450033)) (node (lf 9224371956933029675210) (lf 1130525566756962392) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293443) (lf 122052099424312) (lf 3293443) (lf 3293443))) (node (node (lf 5972893717) (lf 1135002774213197870) (lf 5972893717) (lf 5972893717)) (node (lf 69823216705591) (lf 1022438071222370318) (lf 69823216705591) (lf 69823216705591)) (node (lf 131407277777095) (lf 140747018321934) (lf 131407277777095) (lf 131407277777095)) (node (lf 3211577) (lf 1153049062854688862) (lf 3211577) (lf 3211577))) (node (node (lf 122606218043535) (lf 8043618180232095678508) (lf 122606218043535) (lf 122606218043535)) (node (lf 1663051) (lf 1022420480244023328) (lf 1663051) (lf 1663051)) (node (lf 8523751535) (lf 8560289131788860375062) (lf 8523751535) (lf 8523751535)) (lf 3375473))) (node (node (node (lf 1646727) (lf 95666437914670) (lf 1646727) (lf 1646727)) (node (lf 12550758563) (lf 14630551642) (lf 12550758563) (lf 12550758563)) (node (lf 14832672917) (lf 1022435875286089788) (lf 14832672917) (lf 14832672917)) (node (lf 17181884648) (lf 8191147093527231856678) (lf 17181884648) (lf 17181884648))) (node (node (lf 14026940559) (lf 1135019265209892940) (lf 14026940559) (lf 14026940559)) (node (lf 11879686289) (lf 1135039055815114830) (lf 11879686289) (lf 11879686289)) (node (lf 1810637) (lf 1153003977374351372) (lf 1810637) (lf 1810637)) (node (lf 3326221) (lf 8191246184813662093372) (lf 3326221) (lf 3326221))) (node (node (lf 1270064576834265098) (lf 1080963976731164726) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 1597507) (lf 1022425976996937748) (lf 1597507) (lf 1597507)) (node (lf 132506789404873) (lf 8191048004439824875540) (lf 132506789404873) (lf 132506789404873)) (lf 3293509)) (node (node (lf 2617548835) (lf 9372080991117006307372) (lf 2617548835) (lf 2617548835)) (node (lf 100344827939109294114947140) (lf 1022439171941974048) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129454063665) (lf 8191291202118238208026) (lf 62129454063665) (lf 62129454063665)) (lf 3408255)))) (node (node (node (node (lf 1138823) (lf 126454441230343) (lf 1138823) (lf 1138823)) (node (lf 96218610196643) (lf 95664223141934) (lf 96218610196643) (lf 96218610196643)) (node (lf 52232238784583) (lf 124805710282790) (lf 52232238784583) (lf 52232238784583)) (node (lf 9445818464107209818288) (lf 999887084515213344) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 13624254603) (lf 14630838362) (lf 13624254603) (lf 13624254603)) (node (lf 130304812884109) (lf 9298140897932261146678) (lf 130304812884109) (lf 130304812884109)) (node (lf 118211661586583) (lf 1022438074846249028) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153060609606910172) (lf 8191345251910836518950) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 151734014066692) (lf 981902375437156438) (lf 151734014066692) (lf 151734014066692)) (node (lf 100617260679318) (lf 1022413881831981068) (lf 100617260679318) (lf 100617260679318)) (node (lf 139652943790238) (lf 1153035863212032012) (lf 139652943790238) (lf 139652943790238)) (node (lf 3195163) (lf 140751984590910) (lf 3195163) (lf 3195163))) (node (node (lf 12684845197) (lf 119857371447386) (lf 12684845197) (lf 12684845197)) (node (lf 127008023060679) (lf 1130517865746268182) (lf 127008023060679) (lf 127008023060679)) (node (lf 1958115) (lf 8560289130689348747284) (lf 1958115) (lf 1958115)) (lf 3293529))) (node (node (node (lf 1220741) (lf 11543830572) (lf 1220741) (lf 1220741)) (node (lf 3288670247) (lf 126456051843126) (lf 3288670247) (lf 3288670247)) (node (lf 101553901283135817486237712) (lf 1130517867491098672) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023635) (lf 1153042461624074272) (lf 2023635) (lf 2023635))) (node (node (lf 13758734477) (lf 963870384741597238) (lf 13758734477) (lf 13758734477)) (node (lf 97318524510375) (lf 9371927876426256826426) (lf 97318524510375) (lf 97318524510375)) (node (lf 14564384969) (lf 1022438075651555408) (lf 14564384969) (lf 14564384969)) (node (lf 17249067261) (lf 8191291214212866113584) (lf 17249067261) (lf 17249067261))) (node (node (lf 118209782210711) (lf 131948912345095) (lf 118209782210711) (lf 118209782210711)) (node (lf 1126003273486450842) (lf 1022405085873045518) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 843875) (lf 8191102044336818536462) (lf 843875) (lf 843875)) (node (lf 3309863) (lf 1153040265822011472) (lf 3309863) (lf 3309863))) (node (node (lf 990895282853200012) (lf 112161729380396) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 7047094345) (lf 1130522264061280282) (lf 7047094345) (lf 7047094345)) (node (lf 7315693613) (lf 1153024868766679062) (lf 7315693613) (lf 7315693613)) (lf 3457381))) (node (node (node (lf 598023) (lf 11678048302) (lf 598023) (lf 598023)) (node (lf 1400875) (lf 131955086458956) (lf 1400875) (lf 1400875)) (node (lf 1728659) (lf 138002668585016) (lf 1728659) (lf 1728659)) (node (lf 2023639) (lf 8191246171619522560036) (lf 2023639) (lf 2023639))) (node (node (lf 2214731791) (lf 981886982408585274) (lf 2214731791) (lf 2214731791)) (node (lf 62125695672337) (lf 9372081008709192351820) (lf 62125695672337) (lf 62125695672337)) (node (lf 9224371956382669815962) (lf 1130525567025397852) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3383707) (lf 972891874627551288) (lf 3383707) (lf 3383707))) (node (node (lf 10268893333) (lf 13691502668) (lf 10268893333) (lf 10268893333)) (node (lf 1432213954964701238) (lf 140752723230734) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 9076870068535266394310) (lf 8117504219226196017166) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3359035)) (node (node (lf 999887088878043278) (lf 9298077842039919706156) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 13758980291) (lf 1022424878290599968) (lf 13758980291) (lf 13758980291)) (node (lf 7449927759) (lf 8191093043734633545754) (lf 7449927759) (lf 7449927759)) (lf 3252619))) (node (node (node (lf 1646725) (lf 1135002772669693998) (lf 1646725) (lf 1646725)) (node (lf 26941055131661) (lf 139652607492186) (lf 26941055131661) (lf 26941055131661)) (node (lf 120960373522580) (lf 1044959920737026108) (lf 120960373522580) (lf 120960373522580)) (node (lf 17181769944) (lf 999890383050047526) (lf 17181769944) (lf 17181769944))) (node (node (lf 11879587985) (lf 117656804573262) (lf 11879587985) (lf 11879587985)) (node (lf 8855234388183685070992) (lf 9371927891819419615318) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 6376087639) (lf 1153009474932572172) (lf 6376087639) (lf 6376087639)) (node (lf 3260687) (lf 8117540273311982485564) (lf 3260687) (lf 3260687))) (node (node (lf 14698143899) (lf 1035930179480633402) (lf 14698143899) (lf 14698143899)) (node (lf 13624729795) (lf 1130522263658627092) (lf 13624729795) (lf 13624729795)) (node (lf 16175145129) (lf 8191102047635353419796) (lf 16175145129) (lf 16175145129)) (lf 3260743)) (node (node (lf 11476983971) (lf 119858445107246) (lf 11476983971) (lf 11476983971)) (node (lf 114912724082829) (lf 140752723378208) (lf 114912724082829) (lf 114912724082829)) (node (lf 13577312605488242360368) (lf 8191093047033168429088) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 3539327))))) (node (node (node (node (node (lf 286727) (lf 139646903238663) (lf 286727) (lf 286727)) (node (lf 10773348921001831055364) (lf 819750794927980590) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 130306960662733) (lf 1022420480512458788) (lf 130306960662733) (lf 130306960662733)) (node (lf 132507057856721) (lf 8191147090228696973344) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1646745) (lf 12214902838) (lf 1646745) (lf 1646745)) (node (lf 59927477723149) (lf 139653412798566) (lf 59927477723149) (lf 59927477723149)) (node (lf 48934106488855) (lf 124809065988158) (lf 48934106488855) (lf 48934106488855)) (node (lf 2072827) (lf 1153024869840420902) (lf 2072827) (lf 2072827))) (node (node (lf 1812111379) (lf 126450682937351) (lf 1812111379) (lf 1812111379)) (node (lf 12550824099) (lf 9371981937213971415130) (lf 12550824099) (lf 12550824099)) (node (lf 8523604047) (lf 8191147079233580695564) (lf 8523604047) (lf 8523604047)) (node (lf 3227925) (lf 1153043563014766652) (lf 3227925) (lf 3227925))) (node (node (lf 14698373275) (lf 981896879556739148) (lf 14698373275) (lf 14698373275)) (node (lf 11953940559313576148996) (lf 140752723279892) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 909411) (lf 140747420925972) (lf 909411) (lf 909411)) (lf 3440975))) (node (node (node (lf 1335435) (lf 138549069316103) (lf 1335435) (lf 1335435)) (node (lf 100617059360931) (lf 9298122879135705120814) (lf 100617059360931) (lf 100617059360931)) (node (lf 100949364644900102929465414) (lf 1022431475763118118) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 958563) (lf 8191246169420499304480) (lf 958563) (lf 958563))) (node (node (lf 13624369291) (lf 16107217008) (lf 13624369291) (lf 13624369291)) (node (lf 8707709974640019669132) (lf 981886979388588090) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9076798002144061571222) (lf 1022431477910601798) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2089087) (lf 140749299974192) (lf 2089087) (lf 2089087))) (node (node (lf 1253525) (lf 1135024762768031830) (lf 1253525) (lf 1253525)) (node (lf 1107986125593821334) (lf 1022425976460066828) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6376071249) (lf 1153043559793541132) (lf 6376071249) (lf 6376071249)) (node (lf 3244321) (lf 8191327254005001420868) (lf 3244321) (lf 3244321))) (node (node (lf 14832378005) (lf 139648580960356) (lf 14832378005) (lf 14832378005)) (node (lf 1035945575462789254) (lf 1044959918186889238) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1859755) (lf 8191093041535610290198) (lf 1859755) (lf 1859755)) (lf 3473755))) (node (node (node (lf 188423) (lf 94566926106668) (lf 188423) (lf 188423)) (node (lf 7046766629) (lf 12482887738) (lf 7046766629) (lf 7046766629)) (node (lf 1080978823225868432) (lf 1044959919931719728) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1859795) (lf 1153012775078117412) (lf 1859795) (lf 1859795))) (node (node (lf 81605370723237347941498886) (lf 1035927978913873974) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 131403384938639) (lf 9371981919621785370682) (lf 131403384938639) (lf 131403384938639)) (node (lf 52233044189211) (lf 1130525566220091472) (lf 52233044189211) (lf 52233044189211)) (node (lf 17249067249) (lf 8191345257408394657840) (lf 17249067249) (lf 17249067249))) (node (node (lf 7896026205551422750854) (lf 1144046255204073479) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 68723570860077) (lf 124804099670030) (lf 68723570860077) (lf 68723570860077)) (node (lf 107598678076773038304280644) (lf 999877188910514190) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211569) (lf 1153049061915164752) (lf 3211569) (lf 3211569))) (node (node (lf 122606352326811) (lf 131952938975276) (lf 122606352326811) (lf 122606352326811)) (node (lf 15638012103) (lf 140752723329050) (lf 15638012103) (lf 15638012103)) (node (lf 16175177933) (lf 8191246163922941165590) (lf 16175177933) (lf 16175177933)) (lf 3309929))) (node (node (node (lf 335897) (lf 95666437734446) (lf 335897) (lf 335897)) (node (lf 11745468587) (lf 16107044942) (lf 11745468587) (lf 11745468587)) (node (lf 14698569875) (lf 138003608223800) (lf 14698569875) (lf 14698569875)) (node (lf 16577781975) (lf 1153040262869221412) (lf 16577781975) (lf 16577781975))) (node (node (lf 5435957261) (lf 1135009369739460666) (lf 5435957261) (lf 5435957261)) (node (lf 97318524526761) (lf 1144031961552699470) (lf 97318524526761) (lf 97318524526761)) (node (lf 8389369933) (lf 1130531064717836382) (lf 8389369933) (lf 8389369933)) (node (lf 3293449) (lf 999917870841004088) (lf 3293449) (lf 3293449))) (node (node (lf 14563942553) (lf 15436333158) (lf 14563942553) (lf 14563942553)) (node (lf 17248428193) (lf 1022407285298987028) (lf 17248428193) (lf 17248428193)) (node (lf 1908841) (lf 1153040261392826382) (lf 1908841) (lf 1908841)) (lf 3162431)) (node (node (lf 10805829777) (lf 9298122878036193493036) (lf 10805829777) (lf 10805829777)) (node (lf 981896882577490058) (lf 1022431475360464928) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 17114734831) (lf 999883785980280858) (lf 17114734831) (lf 17114734831)) (lf 3391869)))) (node (node (node (node (lf 548875) (lf 1294469) (lf 548875) (lf 548875)) (node (lf 94569074278532) (lf 9297978763947629002798) (lf 94569074278532) (lf 94569074278532)) (node (lf 130305886822541) (lf 1022431475628900388) (lf 130305886822541) (lf 130305886822541)) (node (lf 141303419314385) (lf 999887084515164192) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1006739467) (lf 13691314252) (lf 1006739467) (lf 1006739467)) (node (lf 95119232770189) (lf 8043618185729653817398) (lf 95119232770189) (lf 95119232770189)) (node (lf 103367511432038389123694614) (lf 138003608223806) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 68727329366109) (lf 140748628934694) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10403111059) (lf 131950455947342) (lf 10403111059) (lf 10403111059)) (node (lf 34638441930791) (lf 1022398488668962828) (lf 34638441930791) (lf 34638441930791)) (node (lf 69825364418639) (lf 8191201122429109239820) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162391) (lf 999907975236206654) (lf 3162391) (lf 3162391))) (node (node (lf 10805797013) (lf 119857371365454) (lf 10805797013) (lf 10805797013)) (node (lf 918844288368394372) (lf 1022407285433204758) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 614443) (lf 140747420975124) (lf 614443) (lf 614443)) (lf 3211601))) (node (node (node (lf 1597603) (lf 139648580960263) (lf 1597603) (lf 1597603)) (node (lf 6715398561535624495238) (lf 1035923578652753966) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1712209) (lf 1044959919260631078) (lf 1712209) (lf 1712209)) (node (lf 974931) (lf 8117504229121800667168) (lf 974931) (lf 974931))) (node (node (lf 9887797105876965343236) (lf 17046741118) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 34637904994343) (lf 1144016568389845050) (lf 34637904994343) (lf 34637904994343)) (node (lf 1777753) (lf 1022439174492110918) (lf 1777753) (lf 1777753)) (node (lf 14093884496544365527102) (lf 999895880608235568) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 84023517546404981246148614) (lf 1035947770123173978) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1531963) (lf 1022438071088152588) (lf 1531963) (lf 1531963)) (node (lf 6241853473) (lf 1153003977508569102) (lf 6241853473) (lf 6241853473)) (node (lf 3227941) (lf 8191327255104513048646) (lf 3227941) (lf 3227941))) (node (node (lf 12684796045) (lf 6715398563727063498796) (lf 12684796045) (lf 12684796045)) (node (lf 5436416071) (lf 1022407285701640218) (lf 5436416071) (lf 5436416071)) (node (lf 9224444023323630321834) (lf 1153012774138593302) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3375457))) (node (node (node (lf 1237127) (lf 1035922481221517356) (lf 1237127) (lf 1237127)) (node (lf 11342766245) (lf 131953878499386) (lf 11342766245) (lf 11342766245)) (node (lf 1728595) (lf 140754334122032) (lf 1728595) (lf 1728595)) (node (lf 8389566565) (lf 1153018272636338212) (lf 8389566565) (lf 8389566565))) (node (node (lf 6420178585566483398790) (lf 1135007170581987382) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1071953480082866318) (lf 1035940071326990412) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 104576584825608357357895706) (lf 140754334384208) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105585) (lf 999902477677985848) (lf 2105585) (lf 2105585))) (node (node (lf 5972893719) (lf 819750800296689710) (lf 5972893719) (lf 5972893719)) (node (lf 1548461) (lf 1022431474152505358) (lf 1548461) (lf 1548461)) (node (lf 108203214782563847118798918) (lf 936826793187852302) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3326257) (lf 1153043564893814872) (lf 3326257) (lf 3326257))) (node (node (lf 87421577519247) (lf 8043600165833586163756) (lf 87421577519247) (lf 87421577519247)) (node (lf 14564335817) (lf 1130500274231050272) (lf 14564335817) (lf 14564335817)) (node (lf 1135039063399170220) (lf 1153035863883120662) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3457387))) (node (node (node (lf 1106053) (lf 963865986829303854) (lf 1106053) (lf 1106053)) (node (lf 11745452195) (lf 131955757547606) (lf 11745452195) (lf 11745452195)) (node (lf 14832836805) (lf 1022424880169648188) (lf 14832836805) (lf 14832836805)) (node (lf 16577798361) (lf 1153049058962374692) (lf 16577798361) (lf 16577798361))) (node (node (lf 9731956877) (lf 112156897542151) (lf 9731956877) (lf 9731956877)) (node (lf 11879702673) (lf 138546787418190) (lf 11879702673) (lf 11879702673)) (node (lf 14832853197) (lf 1152999579327774732) (lf 14832853197) (lf 14832853197)) (node (lf 3244301) (lf 999902477678002236) (lf 3244301) (lf 3244301))) (node (node (lf 1270046982567772170) (lf 837769596852715574) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 140750106263712) (lf 1022420479438716948) (lf 140750106263712) (lf 140750106263712)) (node (lf 13282160193960348811304) (lf 6936651393026784149524) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3195205)) (node (node (lf 1319065) (lf 9371927868729675431980) (lf 1319065) (lf 1319065)) (node (lf 44535388872717) (lf 1022438072430329888) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718383) (lf 140747823628314) (lf 17114718383) (lf 17114718383)) (lf 3506557)))) (node (node (node (node (lf 1204357) (lf 10604290126) (lf 1204357) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 9371783754641110941742) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8707854109071898132620) (lf 1044959919126413348) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9445818464107210014928) (lf 1153024869437767712) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1812062219) (lf 14362402902) (lf 1812062219) (lf 1812062219)) (node (lf 130304007577741) (lf 1080963973643878454) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311441649815) (lf 1022431477776384068) (lf 119311441649815) (lf 119311441649815)) (node (lf 14020088513050675216444) (lf 8191291208715307974694) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 7748434236364146507923) (lf 139646433083397) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730988573316399126) (lf 1130491476795719692) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 139652943790294) (lf 8191237151226128269324) (lf 139652943790294) (lf 139652943790294)) (node (lf 3293463) (lf 140751447654462) (lf 3293463) (lf 3293463))) (node (node (lf 10403094669) (lf 981902377114878038) (lf 10403094669) (lf 10403094669)) (node (lf 98530627489893313900199942) (lf 1022424877619511318) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2056429) (lf 1153035863748902932) (lf 2056429) (lf 2056429)) (lf 3211609))) (node (node (node (lf 303109) (lf 783720902222528556) (lf 303109) (lf 303109)) (node (lf 8486322024707295297670) (lf 12214452278) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436465169) (lf 124806381420592) (lf 5436465169) (lf 5436465169)) (node (lf 679987) (lf 8191327234213792120864) (lf 679987) (lf 679987))) (node (node (lf 13758472331) (lf 100064484245558) (lf 13758472331) (lf 13758472331)) (node (lf 34637770743823) (lf 9371909862027747311674) (lf 34637770743823) (lf 34637770743823)) (node (lf 14564384969) (lf 1022435876628267088) (lf 14564384969) (lf 14564384969)) (node (lf 1153061709118619870) (lf 1153030368069730352) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 100615985488019) (lf 1144034161046044762) (lf 100615985488019) (lf 100615985488019)) (node (lf 94905178115550791936065562) (lf 140752723214348) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1585318752055590944) (lf 1153009475066789902) (lf 1585318752055590944) (lf 1585318752055590944)) (node (lf 3211559) (lf 1153043563685855302) (lf 3211559) (lf 3211559))) (node (node (lf 846764701211852940) (lf 9297942734051098345516) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 5973286981) (lf 1022425977399590938) (lf 5973286981) (lf 5973286981)) (node (lf 7584194637) (lf 999881586957025302) (lf 7584194637) (lf 7584194637)) (lf 3514795))) (node (node (node (lf 139271) (lf 1144008872278605868) (lf 139271) (lf 139271)) (node (lf 15637749925) (lf 119860458373196) (lf 15637749925) (lf 15637749925)) (node (lf 1761491) (lf 124807723647032) (lf 1761491) (lf 1761491)) (node (lf 7986798679) (lf 1153024869706203172) (lf 7986798679) (lf 7986798679))) (node (node (lf 783713206178758790) (lf 102259816349703) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 62125695688749) (lf 1135019264605716556) (lf 62125695688749) (lf 62125695688749)) (node (lf 9224371956933029675162) (lf 1044959922616074328) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326211) (lf 17180377144) (lf 3326211) (lf 3326211))) (node (node (lf 3825475609) (lf 1144009973467955246) (lf 3825475609) (lf 3825475609)) (node (lf 69823216705583) (lf 1022439170734014478) (lf 69823216705583) (lf 69823216705583)) (node (lf 128108608413863) (lf 8117459183229922230286) (lf 128108608413863) (lf 128108608413863)) (lf 3227961)) (node (node (lf 720663361889681550) (lf 9297996777246626889772) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 5302231115) (lf 1130506871300915232) (lf 5302231115) (lf 5302231115)) (node (lf 7584211023) (lf 1153043560464629782) (lf 7584211023) (lf 7584211023)) (lf 3408241))) (node (node (node (lf 1187973) (lf 1035923580867362862) (lf 1187973) (lf 1187973)) (node (lf 12550758539) (lf 126458467762266) (lf 12550758539) (lf 12550758539)) (node (lf 120960776290500) (lf 1022438074309378108) (lf 120960776290500) (lf 120960776290500)) (node (lf 17181884632) (lf 8560081975002093977638) (lf 17181884632) (lf 17181884632))) (node (node (lf 10805715085) (lf 1135019265344110668) (lf 10805715085) (lf 10805715085)) (node (lf 16174686381) (lf 1144046255204073550) (lf 16174686381) (lf 16174686381)) (node (lf 2072797) (lf 8191048000041778364428) (lf 2072797) (lf 2072797)) (node (lf 3162383) (lf 1153030368875036732) (lf 3162383) (lf 3162383))) (node (node (lf 10671579283) (lf 1135007172259708982) (lf 10671579283) (lf 10671579283)) (node (lf 4765294659) (lf 1130512368053829652) (lf 4765294659) (lf 4765294659)) (node (lf 15638257865) (lf 1153006176934510612) (lf 15638257865) (lf 15638257865)) (lf 3342661)) (node (node (lf 11208532131) (lf 100067235512366) (lf 11208532131) (lf 11208532131)) (node (lf 100344827885064449117683724) (lf 1130525562998865952) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13577312605488510992464) (lf 1153035864151556122) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3441023)))) (node (node (node (node (lf 1204359) (lf 126454441500774) (lf 1204359) (lf 1204359)) (node (lf 127004935774371) (lf 1080959575597367342) (lf 127004935774371) (lf 127004935774371)) (node (lf 44535523106831) (lf 1022420480646676518) (lf 44535523106831) (lf 44535523106831)) (node (lf 9445818464106941382832) (lf 140748226281504) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10403045515) (lf 1089636) (lf 10403045515) (lf 10403045515)) (node (lf 6936768500368374268044) (lf 1035927976699265078) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 122609976533143) (lf 1022439174357893188) (lf 122609976533143) (lf 122609976533143)) (node (lf 1153060609606910140) (lf 8560289140584953397286) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 151734215417860) (lf 981902375571374166) (lf 151734215417860) (lf 151734215417860)) (node (lf 135252212596902) (lf 124803965452300) (lf 135252212596902) (lf 135252212596902)) (node (lf 139652943757470) (lf 8117540246923703418892) (lf 139652943757470) (lf 139652943757470)) (node (lf 3244315) (lf 999920069864292414) (lf 3244315) (lf 3244315))) (node (node (lf 14832328845) (lf 1135026963469008986) (lf 14832328845) (lf 14832328845)) (node (lf 127008023044291) (lf 1022435872735952918) (lf 127008023044291) (lf 127008023044291)) (node (lf 2056431) (lf 1153043560330412052) (lf 2056431) (lf 2056431)) (lf 3342681))) (node (node (node (lf 1351813) (lf 819749699107340332) (lf 1351813) (lf 1351813)) (node (lf 3825541159) (lf 131953610063926) (lf 3825541159) (lf 3825541159)) (node (lf 132505178579145) (lf 1022435874480783408) (lf 132505178579145) (lf 132505178579145)) (node (lf 2023603) (lf 8560289137286418513952) (lf 2023603) (lf 2023603))) (node (node (lf 7527046280383705464964) (lf 963870384875814966) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318524510351) (lf 1035930175722520634) (lf 97318524510351) (lf 97318524510351)) (node (lf 14564384921) (lf 1130524466708447312) (lf 14564384921) (lf 14564384921)) (node (lf 141304359002353) (lf 1153035865627951152) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 6715326495144419672198) (lf 1080990363332509798) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1126003273486385306) (lf 1130491476929937422) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1892579) (lf 1153012773601722382) (lf 1892579) (lf 1892579)) (node (lf 3457325) (lf 8191345275000580702288) (lf 3457325) (lf 3457325))) (node (node (lf 990895282450497676) (lf 11543363628) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 7047159881) (lf 1022438072027676698) (lf 7047159881) (lf 7047159881)) (node (lf 8389501005) (lf 990874387568115734) (lf 8389501005) (lf 8389501005)) (lf 3408231))) (node (node (node (lf 335877) (lf 819750793317302279) (lf 335877) (lf 335877)) (node (lf 3154485291) (lf 138552156323916) (lf 3154485291) (lf 3154485291)) (node (lf 14698602707) (lf 124809065988152) (lf 14698602707) (lf 14698602707)) (node (lf 2023607) (lf 1153030367264423972) (lf 2023607) (lf 2023607))) (node (node (lf 3288473615) (lf 102263641899066) (lf 3288473615) (lf 3288473615)) (node (lf 11215841098488869093392) (lf 981902372551442510) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1810525) (lf 1044959922884509788) (lf 1810525) (lf 1810525)) (node (lf 3178761) (lf 990906273405468728) (lf 3178761) (lf 3178761))) (node (node (lf 10805780631) (lf 1294414) (lf 10805780631) (lf 10805780631)) (node (lf 1432213954964668462) (lf 140754333843470) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 9076870068535266394278) (lf 8191291195521168441358) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3391803)) (node (node (lf 999887088878010510) (lf 94564711514156) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 14698520779) (lf 1130511269347491872) (lf 14698520779) (lf 14698520779)) (node (lf 8523735119) (lf 1153011674895384602) (lf 8523735119) (lf 8523735119)) (lf 3449251))) (node (node (node (lf 1253521) (lf 1144009971319816197) (lf 1253521) (lf 1253521)) (node (lf 33538393350181) (lf 15435874404) (lf 33538393350181) (lf 33538393350181)) (node (lf 120960776175764) (lf 140754334220348) (lf 120960776175764) (lf 120960776175764)) (node (lf 1024123) (lf 1044926379994841126) (lf 1024123) (lf 1024123))) (node (node (lf 14027071633) (lf 119852807864325) (lf 14027071633) (lf 14027071633)) (node (lf 3959873587) (lf 9298194958719975735382) (lf 3959873587) (lf 3959873587)) (node (lf 6376087631) (lf 8191093036038052151308) (lf 6376087631) (lf 6376087631)) (node (lf 3293455) (lf 8191327249606954909756) (lf 3293455) (lf 3293455))) (node (node (lf 12550627475) (lf 1080966175754420282) (lf 12550627475) (lf 12550627475)) (node (lf 14161600707) (lf 1022438071625023508) (lf 14161600707) (lf 14161600707)) (node (lf 1080992019110232232) (lf 1153012774004375572) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3342663)) (node (node (lf 12013854883) (lf 11677761582) (lf 12013854883) (lf 12013854883)) (node (lf 112713566560397) (lf 140754333990944) (lf 112713566560397) (lf 112713566560397)) (node (lf 13577312604388730732592) (lf 8191102054232423186464) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 100064484048903))))))
set_option maxRecDepth 524288 in
private def p27494 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x425632c90938bce1ad2498c93121231164276847ca11f17a417886188fbf196c33a47c18cbe19d23c3c7c10fbe1e1a846c301063d41a625c84a28f7b1f6c3de46f7808a1f8437b80c48dc71f74371806c8f231e4403647eb80da41a410247bb8f761f7c3f5470f8fc21c3a845c7c30f4d3e8634586891f41422620f848711f9420631c90810ced1b96372806c95f32be438947058fc61c127d0c51721111bb63768fa105c9422657e8cb0a10f01b4056908595f61b82840c4b90d161a248405083820a04b2840c51720ff33ac57ec68915fa41f627e84ff0a022b9a57ec68b0d122bae56f8afd0a062baa56fc5050a0e2b7a83dc161027d41e6171832b0eae1d227dcc1e515473ee43764a1586b22852507ca93141e2a8a3a8c7df0ea11e663ee8798a0ef1f8437b4b038f322be63ee872695cb2b945848af90a122c0a83ac35315451e5632b848b0f2a153a57dc7e30dd92b9657d850b15c92bee57d850f15d141ce0b380fd011541c61aa8a0f86ae283a837c347107141b607f808aa0d71bb43f1871095c3142c2868ae0a0d31cb437046e58dca046c3e987088f231b8c3ee8790a0cf0134169472f8fba1cba832c0f501152b962868ae4a0c70bec17c808aa0c30bac82fc5e9059d417622f837f0741416e1bf837908ed3e060bd8f80a0b31a2433085eb0d69415e34283550f69415634584eb0d393dce3438f7286770cec35a47938fbe1e4a7abc4591ead1ede3db878a9fa7040404547f18eda1d8a3e1c7db0f851d7634283551fa51aae3f8875d0d021aac3188332a0a73e2c3f250518bf20b54165504f88a213f4265504d8fd21ec2825c34d030e40927edc53d1fb541261a69024a08f19442ed86a8a08b169432384daa0870e542a75041860e11dc1c58030a07f03cc068503d8b8a1b3434f4fff879a022a7b1c3df08b213a426d4f618d1a3d841a08f63060e0c247ff503b82de1c8c38dc7e10e3540e63948fc39f8601b27b0c68d0b5a09d413b8f60a06f1c9c3abc7dd0ead3fe61a68ff88f3b1e743adc7ad0eb540d6228848ca067171c30b50318baa133a19dc63f067540be2ea86a88f9f1f3c2c8502d8bd20b2a815c6630d651b6636c87e6a05310cc2fd502786023f927f4c68307b216fc7f450258d1a09c419f46dd84e216ba267c6830f461b742674ff982f640623d0c5cd017a0a9236ec7a10d521b7431187e50d251fce3f987a0899f1a0c26784cd0b123fe2357c6810d5d408e3d88536a04313dc350501f8bbe1aba80ec5e70d711ed632a86ac8f4719fc3f887f50dba1b643f287a320391b6e36d87b4a03b133c26685830c521a4a80dc5d50caa1aa27f6c68d1fd940663468301067940462e090110d51405e22d845d006140563468342895719ac09e8326894b12ac31e84a4a0271784340865506b21aaa2a9c53d0aa540467f18698a01f14fc2a182309ed33da435447cb8dba1f2c2c847a98db61ea2806c5c12017138c80250098d1a0cea803c5bf09ca4016286868120061a4c3f286dd0f421fc47bc50038a1a0f6c2ef86810c4618a43548449099540063f487a29fff0f941f180309ffb0f841ee8030889311243d14ffb886a17ea7efcfdf0fed3fe631786a89fef15042a180309feb117c28884dc9fe7194c28786a88f071f6c3c14ff18bf23fbe3f387e90fad3fb6180833a9fd73d9c3ea4fe98fea1b643d187f10dba1f9427286930c52132a7f3c6810d553f96335813d06413f8e7e587f09fc3192c25647418e823f7e3ef87c09fbb097c16b82ba8f9b1f342c84fdb872a154a3cac7c30fb61e527ecc5910f4e1f6c3e74fd7869e0a827eac0bd054d3f4e17f83329fa316142c785fb055a10aa7e7c45f0cd6144409e84ac8d531a043544fcd8f423f2e3f987e48e871f6c3a14fc981ae0354012807f02813f1e32f86789f8b0cac03687591f871f4c3724fc186f20e8a7dfc041013a0ffc05f4fbd807e093c0fb820c9f771c147dcc7e30e4905d622f84d682e705d400581729f6f038c0f2405f80c6017c04880ac9f6b000c002816e9f6704fc33581409ebb19a47ae4fb18786111a7d7c557078e3e7a7d6c53f0ab216ba7d4c0531f513eae028826704d208c2714c541071d38965f083af17cd38867108e29075a3892710c3b3077238827d4c37d07413e9e346826b0b5d0006007800107093e7e0288f9e9f4b09241944fa3801a000412282049f33090c006800104fe08147cc82de9f431f8c3a34f9f846600bc1d24f9d8786112a7cdc053078e022a7ccc7470e5b1f8c3964f97849e01440fb82329f2b014412882348ef31f843bc4f938d1219647c8c5ef0d693e3e1e8808a9f1b197425e84a29f171fcc3ae4f898d020bfc32a83391eea1aaa7c3cf770a69112636c87f48887110c04184489f0b10c41eb83f89ebf3d7c26e4f838d1a3e06135834b067d0cd634083570bc2098c3578f7506693dfe06081dc9ee31a1c7b84f6b8d0e16647b54f7d8d160f7c26d4f7b827a07a40ed4f798d02177c1ed86a90c5e132a7bbcf670f5d3dd63fa875f8fd21d7a7b9c4f70d393dc627b86a49edf10c429a4f6d8d021e843d186dd0db21f943fa86930b021aa27b5c3510d493da62c887f50f9b1fa43e64f678fe61fc27b2c6db0ff53d8e26d864b06813d8626d8f5f88ca119c0184f5d8a7e17b411685649eb70df41d44f598cca1aea7abc4eb09a9) (q (ReplayFast.packedGroup 6 0x82a7b0c187069a3d822e7c5cf0b5d43de1bc83a0a1eb139c86684312187430c3f74e2b88ae11da064c27301920b3a69bce331c56107c69b50f384a608ba878c4f708ed3ece0878fb2a1df400426550ed870a1dac0364da59c7238ac2438da4a1d7027c06750e9898219da873c4c50a31439616782d104de08ca3d2c48b0f261e92871c2712011438604f80d6a1bf1b843a682e2a1bb1cd41c250db86a2408286cc09f207d435e04f80d0a1ab0d4435050d385de0bb404550d189c20f643e844e989d2433e22c84d4a10b138484246b98bde1ae2866c4e7219716fc34950c98cc63e42851c5bf09ca428c863cfcd0d25431607a80d4a1871b6c29a50bf8b9613e434e50a388a21394842c3d90995420e12a8210a09f0f6c26542f585ea0bcc0455043821e04fa172c6e10e9a0b92820c2590afd404613183389fbb03cc06a4fd584be1e7a7e8c37907493f2e18490409f9300cc8424f898bc63f427bcc67f20213d7e02690be8f2b14f43ca47e98d163d7a3f1c65720850cee344833a8fc314347bc47dd86aa3e223edc68b21450d0e34683428fb3011c84146ab8b921aaa3e9c6811f951f46341904e8f9f17647ee47c9809e3f223e3c5cd1fa91ed634087b48f8b0f3c22245478a76151a2a7c53d0a9d081e01b8206840b00dc102438580720e121c3c039070d02c601980b0815b00cc05640af806602ba059c033016504be023812e825b011c0964131808e04c2095c0470255030e02280c2818f011406340c5808a031210cc0490431086e024821a842f012410b411f806a047a1c4c0390711047601a811c823700d408d439980960e621cdc04b07350e5e02583968d5b1a0435647b98fd21ee2369c7d30da51dce3e987728e771f4c39d47318fa61cc2378c7d30de11d2e3e9874a8dfb1f4c37e477d8fa61df23d6c7dd0f891dc63ee87708e731f7439c47138fba1c4a383c7dd0e0d1e7e3ed87ce8eef1f6c3ec476b8ed61dda3bfc76b0f911dbe3b5879e8edb1dac3bf47698f5a1f1a3b3c7ad0ed11d963d687648e9b1eb43a6473d8f5a1cf2399c7ad0e651b463f186d08e6b1f8c3b7471d8fc61c72374c7e10ecd1b9e3f087348b231f442c8406d8dd201b2370c6e700d91b7e370806c8daf1b7c03640158dae0052369c6d300291b5636a80148da31b4400a47638ec61db43fe86b0a03f1a0480f43338d0a0cca19cc68506710cde34283368d2719fc349469b8cfe1a6a34cc67f0d311ac634086b089a31a0c26844cb8d06132a266c6830999152629d8548a16b014c85a50b3809a42ca83dc04f20f542563449094a1271a24849503f809a40fa82ec05320b93e063468f80a0c3099c830501d8d12407281ec687207940ae344902a9f67013c7d950218d0e40827e0c0531f813fce2ef8ff29feb1a2c7fa41758d1605d27d7c2531f5d3e463448f90845f0144117423180a208c2119c051046508de0288236874b014c1d243a980a60ea21d1c05307450e8602983a0874f014c1d34f5b80a63d6a35bc6890d6d1ad634486b48d731a2435c46b38d121aca35dc6890d753d663448f58846b014411a44d98d16136226bc68b09ad137634584dc89ab1a2c26a44db8d16136a7abc68b1ead1a8634386a08403150c10043818a820e02069c04d01a5035e02680d68acb14fc2b24141809e05020a1c04f0285051e0278146828b013c0a240d5809a0352067c04d019d034602680d0817f00ec05f413f809e04fa2b1c53f0ac5158629f85608abf14fc2af455d8a7e1572105c03f0415084601f8210841b00fc106420f807e083a1c7c041071d0cf6346833c867f1a3419f43418d1a0d02352c6870d491a8e34386a28d3f1a1c34f469d8d0e1a7285bc04d216d3d8e3458f629d1300fc744509d8b924272822c68b2089403e028900e9c53010471450c18d8a3e4a680c28304fe340285fc0cf014242f605185aea1770e942a0837f0c99118e32681171ec911862308463006142e670b8efb0a663c027b2c5a70b4a02a47fb478b8d02177c21586b11eca1e2a85bc0f5216542d61be83a2a167028c06842cd809a014416650978a7e08b484b44a580a61292858c3d7086210aa857c4c30ced2bfe328865315fd42b632e84b90ced42ae283850115d142a60b08676a1471164326504d8cbe15f433a4e8980e600841064e839aa63c5420f8f0e9c87013c02883268e831304339401980320bc41b881e9101d006684088a900321d0484a885b113e222c45785bb1a07193c42bc2630cf520e632f831e8cf70d5c33d483383d20dc23f3d04d0fcd1d0601d803f068a1aac837888a8d570bdc154467b8bc2154633f86aa80df054c7e2401980de01ec00c807d003619ec11790a5007e00ec8519095110e154441c885b115e228c1ac82151c860a14681455180de01ec00c822f007600fc0208833115e195442d889f1146178412f83590a7608547448e431a06151414085510e820aea419c83310ae213c1ac8215069a3a0a853c64f0b761a5633f8694a14b14fc84b50a385ee09ac151467b8cbe0c0418f8321201e08c42b985e50cf6157424b83a08e7f1f6c39f46978cfe1a5a84bc5730cb6425a7e5c4510a161332355c6951f961aaa3c4c7db0f11428628586a8a13f0c2c326509d807600fc17582670545426e2d1861ca13308ec6174343857e0d0a842c06d210a02ca84bc5e50abd) (ReplayFast.packedGroup 6 0x24405652638a8645ba930c0ed01be2d3a92fc4f3071d4976639853318e9496e12382411801496601c80371815495e1de83b9192d1fae0fa87eaa4a3494436f525581c603ac59452538dc61b7c37791958e0a4652928c705023d493e04c80d285c317d4170522d878a48b2926d22b0e49492e65e85f51881492606d8fc2a48f41dc0615245a37a1c8a921c54517b949060a5812ca47f1dcc38a523d8096011c5cc523b81d20b9291ccbd10a5e318a91bc63b0c8e14fc2a083a30951334691b85330a62334291bccbd0a5e32da91ac5432467095c106523189fa11442664e29a17e38a2917c7690dc148b629f854109260e92170c2b105c148ae57d80ac88031004914c3c9071d489e31d864906410e26036876b071148961e480fb080a1132911c53f00ea01cc2bf52219f7a0b2a90fc0fb088948760a882412375334e6578cd3090e2e8a90dc2eb0c31464e04380850afd42ee1e886131acf04042254b5f830a06040184ab18a0a2ac2185c047061634ba3cec32b0f3a12d23cdc5930b360b3a3bec4b50efa1e6a185c04b0092356469f8b5f0aae156c33a41ff83fe0c2a5afc0491a7e012c6ac804f16be2d746b3831b063212740258d5916be43a485d4d67809234fc0258d5916be2d746b38233005607fc24e9193028548660b084970285359e0258d590112021490c8d67092e0e940168142a433012469f8253095e19f290bc0ff088912863b9879a893b1274250864ca327021c04283a51f3e0dfc18d9192a42b07dc105521384a209642b15211860219a419049ff8c9e27fa907c30704ea4022879c56521e61572754c5cd054d395632c91f09a1f343c72a82811d5148361b6861506d1482e07890ea83c3013c02681e0a03b1b1c80e520988a21342903c2f70c31481632a8fe6a4070f7c26a520188f6103423c51ff8dfa1c828fec65f064147ee32984510c4147e626887a90ff63fca8fbd0fb0d5147ce22891f28c43138c7b6461f8c42164c30f47e38a7a1f8a8fac15f028147ce2718fcd8d263f3482751f18d8a1ad28f7c7ed0eee17da850c6532141163e32f858ea3db1b3c2b987c0a3d71b2c85f458f8d1a163a8f4c7f10ffa3f9a3a3c0e505be02b457d8746a3cf3f9c2c58332a3cb0f341c751e3872a3fcc28787f90f12109a3cac3950f2947862ea85b7087217da8efc56705aa17e28eec1f7045d476e1ef83e3071d47661c58380a3af11dc8eac63d0cf13fae7f586a8a3a710e42738534803315f400c808a8cdf112c2b983a680d70444089866f0c9901a6034806b2389474606e81e4a39f050c8e6c11302221932380c76d0e01472e1378229239317b416551c7a37a1b5a894c161092e050220dd1290afd104e20d85990825471608d91c3865247063ad870aa34f0eb41bb811b234e0e1210cc54d043146fe00180aea37b1c3c09545558aaa0e8a8ddc0e30066011c08286e480cf1c14033811ea3731db438c51b78096011c6e348638bd61aea170c6e10e9a0b8242fc88310c60d5442f51b58a663d3a8d9c3850ed61bd28d8c101089946be0958011042d46b632c8674a3571164276817d09ad4446277911089d30f7c27451a98b26168420b51378b9a44da8d3c76b0e193d562fa8f54a34b0224040844a8def025c37b516d8b6a45b28d1c3b30dc53f86335813d1fc212aa8d0c6690bda08b42af519f87fa102c2d7432580a20574085808b044204fa18ec3250c7e0c728cec65b0c9911ae235864ca3371004222519981de45aa8cbc10502351bce034806500d60814399870b0de6465608d800b0159464e18c864ca3231ccc379518f8e5e1bbc056518da296046a8c5c1070235462624f83a0a30f1c1408d5185820a454a8c1c7330e15086e18981f5043545f6047917ca3032bec37c51538236454c096517f8cc61ad28bec0c522fa1be238fc10902e204b4389871ea2fb2bec057517b82e245e638d86eaa2ef026407780d0a2eb192431d83228c6b18b431a91739fce45c67ba8332a2df0954106516d9fe21a4a59fc0eb01c22cfa7ffc0411ffd45ae04c80be944b140451251698c620cca8b3c1090255459604b80c4a2c71b843b4857088c311842534fd187823f428b0c1f50409457e149820aa2bb13d423c4f779eee14da8adcfe30d3145660af8144a2af03c406a51558236454e3828710a2a3091c7e1514f869a453619e833f0c7e168c35a514b8de21c22138c271202945267e1879b0969451e1168326a28b043c0a051438c5e162426551418ff61fbc89fc6af0d5a160489ec6230d25163e180864c8673163c19c510f869a0db21a5c34b221d44ee3328f90a2730c0c118513784ce16ba89ac0e3016544ce52e843114cd44c6362912f8cb21ada896c099006144ae2f786baa253196c2b24a1f8bc2287a893c15d027d3f562f18fd4a24b09dc19f51238ace157a890c0bd0b9a099c17482a4a07340e40f2511f8b5a0a9288ec16102890cee2f7827106753d5e7ab8f6b89d63daa88dc38f08fd44661c58476a22f0d8c165511588623cfa14cc2990b5d444e0af813ea2230f7c881510f84d64022886c3df09de136a3c8c7910879442e3fa86d90d2544262dd864f0d25441e27c86a4a20b09d413b9016a207173405e84169edb3db426585830b121a4c7f186a8a2033d9c26585890d5143fe2b383910ab943f622c8476a1f73f8c34a50f983f6))) (q (q (ReplayFast.packedGroup 6 0xfe21fdc03900660fea84fc02d005e427a9d1c27304de00c29d0c4332651448e18280308e671d9c38b42bb8e861ddc15d85f90426448a36ac7330da94e7e05a81bca73b16642d682a6a73700fc01d829ea733063408681c0a72f17bc7ac4ad78b6e16cc56b5395805a06329c9c0f9017d0f9e2e1879e86f70dec1f350298bae40a2207c3ff081e16ba9c8c65b0abd4e3e029839f00614e3611691c8a28f19a48a3538b814e026c20b5389809e01340ef5387859640fc169538582f60cf2877d0a108a2142c87787f4a707172430e47bd9cb60a1468a45498f7a1ddc2a4827f0bf14e06116831ea3bf17b416591df0abd4dfe085814089b34dec5af84d709b2119c9bec3e500614dee23283e309a94de61ef80bd0b9a1062828c5ed234208b42b39050a6ef099c2e485aea6eb3d7497b91a0a2df1734754916f054943ee87d8fe68f3b056c3ce40198af600628cec53f23393f2e3258fcaa21716d488553698b6a4da294bc245252d1e5e0aa8796a57b0eb495e5191847646428e2c153238947a632a91e889430ec4250535382b60caa9a2c3bf26a54c0e06d9344a3c703849814ab18a022ac28ddc14b237547460ab91d08c6b177c8f145878b0e18d2192c03d06494dae17f936aa40b1754902537382a6047a836c04f20d94dc60a9918aa60b038498252b581c24ad2957c3b9255d4a7e0a7929ea2c308ec8b0528581e64a129b7c151023545f606d917c8433090410c5361848a081293cc65f0ced493e0b09360a2d703bc8b552478b2a49e22aac3c70aa91f8e2ee87e2a3130f0c8c4515f84aa457a890c34f22411f660a487d8a11b197c846474581be0b8c9238744a3bb093c8ee430b808a0c2a883c0ef249d218e33088628b97172c883536d878642d27e0c3c11f8147a61aa91e90eb94dae13083550665442e8859204a6d343ec902536787be13bc26c517386a240f22c2c5810b0a45ca9b2c17b20494d8e12a820a8943053c1bb8487070e128425a53618932050a9afc3c3074d4d760e790d6a6b707548625287808e053c37150bd81e6034c94390bca6b3003c063535784e60b1c85e535581ea074e0e990d6a6a709349a8c15b0dc54d3e2e4861aa69b00e43b886e3269700241c250eb81e643aa9a4caa31f6d4d1e57d930aa68b0fcc8be466f892619ba9a1c2b125054d062048444a67f1d2c394533d81ea034a7c7c2591f1d4cee05380a50b5d4ce608082590c260bf299bc0ff08994cd6202838ea66707e4106533186f20e3a997c0f508894cb62e385aea0db057c836532b8cc6424a0bfc18302fe3fda7afc2bf01e63d7a994c3d707e93fbe7f785faa64f18f433b53258a8214fc323863b09464c8e1e183a2a643266c4ca850913410b46005812a85930b442d182c88ffb1ff4357531f86020d2a98ec30106414c6e18090e2a63303c486b4d659aca3cec20f8f2ea62f1ebc7b38ff2a62b144c35b52e1820a4b828cbc149232d4c4e24f8140a6231b1c849530f84f6083a986c3f12617023c06d80ae851f0a3c2d752ed86ee4bb2984c1f5042d4c1e1e2808aa60b025c95a52c782964b1a981c3f122f94c060ea9176a5ff07348bb52fd8be6110a8c3c02d230d4bee07a80d085531c2c3ad832c853f0a7c2cd82a8a30f125c1d04797896a461c3cb52f987860e8297bc3c70741491692281e4802f007c00b83c920d94bd607880d0a5e7101422252f181ce0fbc05752ef812202ba976c3af072d4bae27692e988b2136a973c0f101aa430428f52e5829a093409592e386561d6c38b52e1829249ae8aa926aa5bf036c1f7842122f94b760e19144a5b7023c06d80c4a5b347340a052d7820a4b4a96ac1e5206f40dc19552d382364b4638292cf8e4a079284ac6c321294b361e283a0a59709ac7f652b98cca1ada418c45909ad20b6418882d0115468e02591a2a457039491541d183a24ae28cacafb232948ae0a9824905060cac8e28755001648aa7d2c1531f4a47068e0811e8027004c00583f3236602ba964c3f3015d4b1e0239038a58b473494c5217879e485a961c37b071d4b061e7849307414afe32e865b07494af6025837721d94aee0a8918aa573125495652b78572030a90ac24f24294ad620f80c4a56702140a081450cbe4732372c0350dc94ac601a815507761b92957c3770a9a0e62956c16122894aae01d80f7011545ae205916aa5530f3c22652a78e3e05c403087210de202ba952c3ad06ee0e5c1c287350ef50afe15f82c30b5d4a8e0e89144a5430cc41ad529f890e04b294ec0fb07fa027405f5191816246448b0525b847e496a94dc3c70aae42d294cc161092a05027e2c0491f894a5e3ad8328a2a300dc0a78047077e454224dc49b0226050294ac3a70752020c01480d2a52708c401380cea52308ec0fa8206a51f115c25c847aa51b05248c2528b88961114944c5c708314a1e05082bf01a543de1e090f69f1f04047c75285858208c401380d2a507025c06152818bea48ea93fcb290a662cb2643cc870a66321293ec09f1fed2eee5dd8533177149e62d39278a2eb013c0289174a4f7013c0878ff702f204fa5a7c0dd169d49e61539263054949de2fa8be6a4eb05545f552738c2a110a938c3ef01ce02ca937c153023549b60a4926b820a04aa92dc30f0651495e92b8ca3076a332284cd25b2132305a934c0ef0132033a933c0e324cb) (ReplayFast.packedGroup 6 0x4c62553c501154d51ee7b39012851351ec29b80e901c60a22a3dc0ed01ce0a22880c7f32201289e51391a1153551e67f186aea8ef067c208516986ae1aba2c5c6af0d5a162c8b4510d82fa4432a3ac50d203d45b62b4916ca8df14ec1a394330fda429aa34c5d50d5d513e2b4944ea83f0544969475d8caa1d729eac6090b5d48be1e78d66a283175c2ec8a22a1e348bc2b750c7878a0e927b5c65d0cf1373e1c59378958f0d3c17b87a0958711dc0d3847a957316fc270862f0c46431c8424ab38d96436a555c4e11fd2450435687a90c5e508a552c4b90a3125f68a591968ce7043c04f818c8b23107c6e74405880a11fa22ac97d15562a942c884551566140c2188f6b1572434427087a70f521fcc3bb87fb0f5e3fcc29a8ac7095e196435e86730ace43c456185b728a143c622a8ab3154a3dac55c90d10b221ea43fd8ff3158e1af4a384f6b8b2243c422c817d1ed6136a878c4eb0b212b162828abf8ca640ba552caa523d616465628abf0b2140ae22c817d1ef92afe27384e3154a2ae4548c17d1ec5164656285910fca2afa509c24d0efb055c81c45918b221df456345918b222b122e8c4350b6a14d43f386928b23196433f845515664304362913126221ad4509931509f62b0c2e88ab9155610d42da84e308a20f6ca308fcd0f4e1ea431387890eee3e242c8477d9ece11545598ff31555115655593d5158a1974a368ac72056120422b84b928d22ae422a8a91027a12a47e090f088ab13dc28386550d521fd480083db28de413c22a877d28022b0a3bec7fb0db61fe43c48507086a507c213853707620e6c0ac877ca8df1384a3754698972115c32e851109d6128c7e08476a7ab2aaca3a8aa528da2b1c9ea8abf0fca1fcc7b387e115724fb622f851127d94f569ea84e328d12afe8848abea8eb51d4a368ac6a8eb2aac8039425157151ce2719108a8e317147b9546fa3d62a92a36c515226151ae22b84b9094d519e3148692a7ab137c27193d5157140ae8158ac30baa176456393c1142540ae2e894671426178456385150d8e40aaa34c17d1571519e9e08ac70bbe2aaa15ec25103fa0af411754658cb21aea3f5c23b0fd546be3898739235d518e04780c2a7a31ea49e8546188a2142482747b38f6614d2a2fc1050dc94d4e1269352a5cf0734973534381be4d0a8fdc50123f5506632994188aa719442a94ad78b6a2b5a8e3c049238d3f1601b8fc4a84f0ba4a13545d83d20da2a2dc3d909c20fe2a2cc5c70c31515e0a886e4a79b4f3407981dea0a70bdc829541d8446507221dc0e90875414e3d085a320a54ca62189328a8ab1ddca2854538f6214d2a28c5d7086a17daa27c5d30bed51361a98a04a897025c38f53c98cc64f22199c263066540a62db90288f771eec349534f85d64d3a19cc75f20020ce290dc5c90bd2486aa24c51703b1511e21c85b70bf551162ea85f6a887038c81c54418b6e27724edc4e309ce276a99fd33f03c950fe2838acaa87b13b441846d5806e1b54948433986721342a1dc1e902fa06ea919c1f724654eb62df93aca8730e3c23e543783d206eaa1ac5a1083150ce34282610b721e7aa18c43914a550be283901ea85b03a481c542b879611f2a14c3c908ed509e13382a0a84b13b49eb54238a024212a10c4810e3d3dbe2838f6ea83f141c21a8534a833177c28786b0a1f71784a0c475d85fe0d542c286950eba43eaa0ec667283717b42af54198bbe28822bac5750cce17941ce855ca82f05dc09c81daa82b02dc0bc81bca82702dc1f08416a82316ac167540f82ba050a87dc58521f51d763f2858b1f161d72829c5c7069e0bdca0786188d370ccc829869aa6d317549b4540f85ee02f43d086ab04d248ca9e5c4ef279550369c78564a81716d4349540980fe0bf2a03c3111dd15016027804d03ad500e13091e8a8030d4435153ff87ae43fe2fb90ff084d477e13791dea7fb0f44222510b8baa442a1f3c68504c20f5c1f347d38fa6112622490a0899b112426646cd8b5a0b3a351c5c50d9a1a8a9fdc27305a5178e2f183d70f954fe60f78370a7570f6c9d553f78cca4fd628c86b6a7e70d3c9f8c2f706dd2be617882c882632be409853ef8b460a929f6c4ef24054fae113831ea7d3192c89183e309b94df69bd937d09a94f9e0c283e509b93dee288817d1ef54e161a693848aa7176c2a9467b868e09842e0867aa7cb061c9f1c34d20314ed604293b4a7c3083414f537989de4de29c6c26705d24e329efc10723894a161289284a7bb03f49edc25105f94f663329310a2470c0c89153d782fa4f5235fc5c50d7e1a729eac51102e94dfe0ae937ea7a7178487d53d18fde432a9e7c5e11fcd119e822846709b516361e584a28b0f16342c353cd83be076c04f80d2a6ef17a49bb53cb817a06f236ec1ad18fd17be34485ef0db94f2628a86b6a78f05f49b353a387be13bc886904508cf119423393a30b5d43ce9c790f2a78b078c0dc53c3a73a10629e0c6630bde145435d53bf83c606da1fac78307e94ef629e85dd07b61e7a9ddc669063d4ee62d2864ca3bf08a48ef478f8e6a1e3a9dbc03b007a06e29dac14106414ece1de86e2a763196c2ae53af8c7e19e29d6c3d70f3d4eae2f1879e8e7701440298564842f085c39d8714a753022411853a787b20fe23e7c2150f9d4e960fb8230887710ec07185fb0b12)) (q (ReplayFast.packedGroup 6 0x14b45fc8cd7034a529c23e83cb24bd533e2a19362a99b2c941f88c96a4bf16942ca854124be105c1c754cb979a09fc5ea54c993960d1c52854c7a4020e3a440cb2118de0fbc639417f910222140bf54c5962a2f341408bc8a987094c11854b9a2ea18ec324832102be530a92ecad924ba52e48ba8ad903de1b3ca61c59d0b2a187430c94c181fe0062a5fcc33180a0a0458f54bd848a092460154b78a7e150ca5b54bb8d9e0dc2a5ccad90c76192429f8543063e1b3c1b894b785f20bc411854b5836611daa59c63b0cf2183c33b54b18442096aa57ccad0a62329aa56c53f0a82125c1d254ab98021514611548f8b7e139c34c525d8c76192417c82f1201e0c7a921c17f0681428e9218bc89f1b068c0c78f64978b49745ea4b0989c22c2256ccbc506a22b645464bc595b22a34583c5951ee12b66186917515b22c1c4578f8d18d22e148518c17048a471408181071fee2f140bc896ca147498c7d28c469f1b2a2c3ddc53f0f752c1e7c68b069f8b03947e24f8d95b2191c2a0867108f645748f24ad9950645d431d864915b249f49138b070ce2428c9bf831f24fa14fc01e81270c8e094c2bf8f9b1ffe3e3423b84ed0a39428e01e81251fee049c2d286470b4e192441c817904a6403c7ff80cd08ee06c40544b078c92237c41c4ad995b200f48ba81251fee3f1c23884732496337c5808ad589c6139c56a4b018b4a1654a474ad9807a45d40928ff70c9e2a2c2d285950a7e52ac2b4847108e612e49258b01160e13f4851948f15b1492e2a1854124952bce0ea92988f772a0c2b48a868a8f1eec2a345d38ba6175c57954ab8ace3f1aa54cca7192a0fbc59354a78b2a06a40d586a4a94b01f403a863b0c8e192432081a7032a118aa2ac1ab08214dbe60c8c4b05022cda98bc253201d49f629f9277810602042bf524b96be4112901c199024a06bc7b251eb8c761924160831ea22b150c1489362a14b492c66f506597f249dc5e650558c8e40ce1e58478a057002c9b74f578cee0f4c8204f478c7619e27a0c10f24f93cde31d8649063d23ae33a88df8c7614fc129867711ab0f4c2bf47d1879e112a3dfc0e30f7305440f24795879e41922a9d0471fbe154a361ce3d1e8214ac7a9457d805e08ac1d1457b8af615f404546bf9e7e35a420f8f308d7b35842128f2c8cc33d1479b841f1ad913ae15a807100ea198447384eb11d6407435f88e311ba2364225843509fe1af47a244eb8cc2239c8f584ea8acb117c90144eb8cc2239c15a88d509d613847ab88dc89d7235433088e7056a12bc27588dd0a021b0c2b288d88d873dbc46c44eb91aa0ad4038807509d6236422285072229198615a8053009e198446e86c308be197425646c38cc2237435f88eb056a12bc46d84e911aa139c46c93171edd1afe15a807100a601d42f5901d08aa238c46c844b086a1afc46d8503072a3caa35fc66308be528a330c66109fe2362330c8d909c60ad425785650a6a10d4471901d11d640142dd88de8acb0f6c029804f0f621ebc8008f67209e1f443f0844f11b623ac33184ac8ac313fc218842389c6108ca2942b5856a2362211d0010db24214314938688370f5c31a42b580e201d415a844b0836239c364841b11ce01d403882b5217e111220dc41b00e201d415a844b11be0144852842308a9106e46f85bb0c9e13ec25c88db23e623742898814856b237c20d88e7056a0144852845508461b0c32784fb095e43d446a90330b8e159c2b087bf0fc612e446d45618b76193c3dc86d90a8e44241c184df09c610441ef88dc8847193c27d84af11d6411c87a87f511aa1b6488484df09c612e446e902b0a3d0ad646f841b11ce16ec33f853b09f6014c028804d11c6175c21a856111d6185c22a865b0ac615942b386710bda51446b08f2d1d3221943eb8423056a1f3230bc5bb208e15a4a2a87f88ac3238c21a88df00e601d42f584550afe15a43628f468837237c0398075083623ac2f584550d7a1584471857f086a15a47a345618d7a17ac22a84fb0b8a1afc2f386170ace177425784b909d6236c46e84510f29106e36586a700a601440398075097242fc46d851711aa415421883d70b26171420d85610c6a11522f5c5eb0cc21cea90cc5732761461e1e291872431528e027805309595286487890b0061527e33583030c993fd60be8ff4850f0a1c056549d8cbe1f6aa4dc14f0e3d449e0859126a60f014c9835079849241e2845c3db0fa2422c7ed505b9eba416c9ba535989ea0702267c5c1099d0e6603686e30eda1bec9ac8398a933150c11b8c2aa92f0d1c1308357292b17842a85365869a4d929c3c4e5219512ae2559386a9270d141b5549187860e927edc6571fb54ee634593b909b91ac632886b0a1ab411434584d709b60f8c1f2851f2246199432644f189e24352814c2d72051523e05b8418a8f71f9434c53a78b7e13949d35171a8f61f922a8c551291e18ac8b8548f9fce188c2a8548da0b208c2360c6c121b5522e2da8694a3cf19548f343378c560cdaa44c25704150c1e183827520293f6e2ee8fda9edb114428586531ed9521e129831c8ec7026c01846378c6e18bc1ab8763202110b62a9878708591cbe12182df0e921cbc3718007040940ce2f39032a78717349e15485868a4c6aa41c411036a1052903c5c9240d52062d68410a8ff05f428f547d838a) (ReplayFast.packedGroup 6 0x169c3248bdd21d632748f581af18de0d0461c8ca30a62325a652c04d2259328e92290eb193a14fc9af8c95061a052c023852f193632943388ca318ae0ecc1268313184640e47cb9258a48b052c0849244a1c71c3c8714c3980222dcc01e853f01d603a406e8c9718722d2c9af804d192a3e3c640928519460cc4611854d08a947ae5ee90eb193a052c0848b250122038c8f5812b0e222bec38e80af09c205c28f5cc5706223202875c14b00222dcc0d981b118de2c9407181191f72499a833c61523613f5e15987449f1b042c7fb4af382162bca64fc63b0c8e147428b81d5095104be64f812f193a00445b985951fae3e343524fd78b4a1654097906708322c9464f8c9d1fae2ed4263864709aa00445b9854321d6083c605852517ba0694637828513b627b2875c12f00222dcc64e9067193e491c7c6c1a51f19419e64f812f193a00445b981a31f193f5e0088b73025e327464f818f1f1b14945ee412f80222dcc2388c9f00222dcc64d8529025d31b602694ec8e5b14fc2a09490825f069c5ee411984f60a141418c0b299e30e2008c01118ae09241228c3924c6302a008c119192e315c0a98011172e041408d8709025e1cc40768f8d1872308c170d22724b904be0828047192e315c0a980350a7e150438187090e1e3f0c1d59257075e32541d28481025e0c341898c6d1845004608c8c9718ae054c01a804f1fae52dc384906721d62d2c02286df15f61cb41708c0b26e2046c5da8103002208143b18b2526160a14a66933f18dd1d8e2a1854100761d8a170c119192e419c7eb90eb1696498c61c804518ae054c01a85431f7a48d41078c23194609ec17050eba96e1c240278c5702a643ac605803f1e82462c5da50eba96e1c248758c390232325c8338fd7009e315c0a9803526e2046c5da800500223d0436f803b0e5a2c941408204a1d7013c62b815326e2046c5da81031e82073c03c90eb23d604fa833c0ed01d630e48338bdca96f046464b8731296e03b40708f8d18722d2c61194d184a20b0480754b78232325c7eb8c5702a600d431d8fc300963254a5b83c5078e19e2a5bc0350232325c7eb8c5702a63f0c02594d119293f5e1d583bb075e3f5c64d411982322ed40838c5702a6046c385875b2972315c0a9832ca22f024407280ac8233445c08c8bdca22f315c0a994b701c603745928b4b007601349aa8f41193e2e5c88b9184a96f315c0a994b703c952e629f8239049a09246518c390c260f442bf5195806a0a0405691951076003437986dea96f315ca2ac7250e0a4dca08cc1190c8e065423e544d835611f299fc1a119393e3664b854301da038407380eb18722d2c5928bdd22be3e34605827b22c1074e07881d2a2e7036ca315117890214fc2a084850912326c8638c94a0cf0d9c6524fd7a95a32527b9c18f02163dca7c6c5a50b2a51548cc461184b218442bf4f73809e3d92628c1791fed2c1e29f854305560ae411b8c2285bf03a499f82de95b316742d382cf262d290e06e80e91689285e01e8f8c8f7716742ca94b70f764c5c30c48eb807a480a3ddc2f10c761b3c33a8c6d06e20dac1a894b88c2f18ec475434b8a0e185a0bfc53f0a862b644b68a170f76290c0bf8fd7046601ec8338a5082ff285c155834b1ee60d140bf4a438f76285c4b68a43160e16742d3864904260c5418782d314a22e540e790148f77285c1a58f7314862c1c56c859d0b4e0cbca6487bb04260c3c1658c5106c6445ca7394c08f770d2c7b9832f2992285ca78896d15b216742d3853f0a8615047eb823318da4974044807b059e033401883a30f753f5e50b8ad90b3a169c1658c1f06c6445ca738c2e942f290c583944d142e290c583834d22e5285e29f854315b208dc1a58f731486169c32490092992285c60f434b94862c1c324834b22e62b647eb47bb92da290c583853f150e29ac3dd8c6919660c441ca8ba7027229ca3ddc7bb29ce1b3c5454fd7a9d6169c2ca82e91fad445e2ce85a718da445ca6c54f18b3a169ca77c04d00a20b4aa75c59d0b4e14fc7cb92630595537614087469ee716543658f72a9b316742d38c6d05960bc47ab54c198d20c3c6174c93897219e2583cb071485321e6438bd8990716742ca94c10c39290e56c8a42960f2c1c641836319253d5e31d853f1eae19d292ec53f0a8609441195067a4ba01442ce85a720ce4976324925c990753645838ad90a7e150c2a094dd18a630dca7582331f2e52f4a73808918120e8c1b2803719062f6402583b302ae50b2a76c03d0a86150404f810d006153ae2ce85a7059631b464854e981221d1aa73c63b0ace19d234dc2610d355366a6c8a0498db14fc2a1825304652c1e5838c6ca9cb538406154e381ba4a0ca70d07721c71c8c0f24b07a9b22b642d385950a7e2c1c0bf8a0505d20a847cb94dc82ff169c32494c921c605fc1a054c9a9922a32a6fcb91174e15345cc54dd8b3a169c16554db8b4e19241b19008a9b30aac29f94d9042a2a1aa6cc53f0a862b6411b8c20942f115410a8a16a9af2fd45c08b3123762e8aa69d4d317c1335e1d983b119ad10062a08400a9ab33242a68c26a9a72f2c2a68bf8a9a314fc2a083a2a4bf32542a28c0ca4bb497413850a3a1462fe292ec18903163fda921c5a70c92490a8b9d44d14a12b6656c917324b93dc627b8cdf0b2a3dc466486470a62)))) (q (q (q (ReplayFast.packedGroup 6 0xac4a4c474d964e1094598473983963252241c011187203040208f73002211cc29f8fc10e72120c323863b0952030444b87628e7311cc29f8fc10c8e18ec25483c901fe10042d2844b031e136c9888516881b14fc7e08be1083e10945f38bf50a820f241c783e918722c5498586ef0e0e1004323840d16c611e40dc919703a22e2a206c79918720f24020847317d60ec42068b8b090e053c25a440d824a049c39c8b1501b600cc0608543009e480c7b2924724f6083c567830d17922fe45928ad9179a2f2c12182b12611031e008853f018e10347e08be0881b00442a0840d079230e41c783e9190245f4593471380a618ec32386490c823d940928479295a118a37bc17718a11036008853f1f82004420680c10b4a15041e6838f0b4e192456591030f1a06440d494a718e20d044c9440d81821be409785a70c9214fc6408cb3081a06ac48a83e9032202f40d494a7176e31c41a087130dee2bc422a834713c11c4e57789df068e2aa237bc3bd01c215a437b843c881b03046408b75025e038402280410a822c9c04789bf071e245403a8089079632ac0aa8195035a3d945db9243020613dc8c58a170e1209ec1ccc6f1015904be29f8fc1194d031e0608011025e2dbc063840d07321be60d181a70f190e66063840d190a2de401a8cc90766167406080450b4e316c12681530df230ec167926105660e6486f856914391be6020863b0a7e299444994d504a219e41e59072881b15041e4838f07d245f461c8045166a0ecc2068b1d01be092c37c87130e9a063c587474d82be043c0e1813f061a3e9458f471398722c440c78b0f0dff0524a2f46f981be30e40208b130dfe2c448b286fb0e0e1c4c37c46ff8496037c1d980450182013c7b2810302162c3c3728153163d103661c811d86ce2cda063c3cd018e036c06f840d18722c9458e40c78a820f341c783e90b4e16542a1811d0dde1bec985840d18722c9458e86ff018e025c5898193054a2c84a448f9916311bfe15582b1262e2c6a37cd19702122c3c94f8c1a823b1c1c37c800b011e025c2068c391626063c08e8b0e8df3030461b8bb30a820f341c783e9008a031c37f86f90e9a2bec057840d18722c7463a860f0be60b8c3dd823d163531d638383cd0a7e15fc11c8257163e2c6401b937318ea2c3c60dc473165910362a083cd071e2ca420685a50b4e192460d4c378a820f341c785a50b4e19245928acb0f1a306e8818191294e06a41a0899318e52ece15593171766309c15c8c8497670f345d98b258a7e2c925d9cbb305564c5c60d82b318412ece15882b91766184c61b4c7587624d425d9c3cd0a7e410461b4b6f8a822f9c1e48c39071e2c541f4917c964b184c8204acf808a4d145e8419d88de3d1a097c011025e06745f7846f159b3d1c565c541079a13d41c7419d825e00442d280c1085e038402280410b4e19242a18541033a1e342378195035a069c0548341137e0e3c27b807501120f340188103248e285e2a1820b142e2b2c4c98c069597264c63a8c7d048e4ac250bc99316dd26fe06084f50f1906762d285a70c9206440d594a70352068c1a089bf18ed04be2d28391018210bc00885a70c92137c097819d0f1a0644a5381a903460d045d989bf922a440c4c9ca4714d20d1c4df49158c8e1504819838e8f1b16942ca8541082e0e3c03a90550ec7049450b419d9756067426f842f0b4a16542a08417071e0f2c2968bea833b137c0208595033a1a943c689150ec605dc4c9478d885e150c2a08bfd15962d7c271878c959714fc0288b25121219c4a69478d92061d8c0bb898e825f137c2d2842f0082191c2ca85430a8205ac04b84db0f1a139c2718acb1206504c0188103025e4ad23c6c4df0c8e16940b584db14c6137c2d2842f075e03842ca84e10f1a10f4566841714d2025c2ca86a5294e06bc5b192b50df61c1c9b98bd0959b14fc2a0838f159e2b3456883cd0ad23dc264ac4950a311e363c690772609320629f8fc08def1bdc3c64c6f8c7616748f8851698af0c449724c398a820f2499a4c2386ae05fa605c17f0c76191c29f8fc1095a41f456f4bdd9986107c65745478c9e16ec2a34bb5999a33a42938cd88907334c5da8483090a2e625daccab09122e7a5cbc15f25b92dce027810f0ec52d2e3238541079a531a592cbe717d6013c02989dd171642245f048618842109465342b5a30202b2097d1ff02e104669a38724802300445b9812f056a218464d8b4b093e325402583b1172e066c0d981a703622ed46378bdd164a056401980e30232499c37786e30a66325ca5c8c56972f21845834b4b90c22d2a4eec63b0c8e013c02984a890c312e415a480b93b6277215ac01116e60ad49bf8b9710c200f4605924b208a06640cb8c6f164a0464923880a981704bc15a8518928b24bc271894496972e5c4308b078c8e11da430c01116e6066c0d38bb521d62f7215ac12f00222dcc01e85a50b4e150c15a804f02ba042c0e592a3028607547fb8bdd061a2d2c05480b5041e302c62b815723a2091481b42b580222dcc5cb8861176a0ad40b1816517ba326c875852f193921860088b73007a18ec324810d18da05e47fb8b4b1902014472194f118462c1c18a8860856b04bc0088b73007a191c2d3864902d630e40d181a5039a31bc1a08c810662049456182b51ec930e60b5801116e6) (ReplayFast.packedGroup 6 0x94c12b8bcb179201242418beb08de105c04c80310206046c384870b1f864a5c7128313295a2e2a241c049179a03b45b18035095e0eec5a582330fd5048e2a083bd079a0e3c02680410b4a16542a1847308ea2fac2418be7082e0eec07780990062040c085812317163ffc91a814f0472094c12c8bc917a22f2c5e68037062603b48e344838a820ef42398beb079a0e3c1f4853f1872183c7e08b25162a15fc5f08bd1179a08cc11c804b0762056c30b43bd877a120c30a83c901ea112a241c3c91872100430c8bc90c8e5314244848308f1122661c8619298a2fe4239848917a10ef61de847317d62f9c23a852d17dd0ef65fc8be7077a2d8c39c8b1501ce21843c68619179253445e5804917f2091c01b80410dbe1c1444b918b1755225ea688bcb009a150c2a0809f1e8200c45c58103238e0c545ec486197ce1ce458a80e716c62fe41de86191792091c01b804d008216742d3859520ca186ca6282a310aa21847a086ff1715218642a8b1516c62eac93286ef03721b8c23792748e732d8c39c878d82a62f4239cc04d0a82150c02080990062040c5b18be717f218645e482470c8e1ce40768bcd29a22f2c0fa910705561e3408d87030e121b9c3988219040a2f8413d83c1295a48048cc478d97b253445e5810316c62e2c18a926a8e732fe430c8bc9048e2f9c1de8739009a15042a18041013200c408186e516c51ce632385410096011c5f08b8b078252b4a63461997f201342d285950c322f44126819d0e722d8c9318915006a054c20b80ef0f1a2fac1e58be7179a03b48328bf9077a010429f84b909863f440458be1049e012ca6990f08f1b18ec25786788e7318ec23986788c33150c9878bd1049a14fc7e08be10766012c2a083c9071e0fa461c8b15091211cc5b1926302a62f3430bc0e51f9112262a083c9071e0fa461c8b1508022fbc323853f17d611e41df815b18da2eac7b1809101621bbc3cc84b50a4212045fa8fd117c2146424381d517150066063801917f9120e2398541071e0fa458a804109061c243788731016200349b08bd089072d8c026919717163d040dc440d98720f245928233162a2f340728541071e0fa42398b6317a2054c05986ef0e0e047a119c54304f65224a6240698a861504026809900d100660088619081a30e407f8019079611bc0208233089510362378473122a01042d28595081a105a034c0690061103607b85430a822d74026809900620344034c6470c9207240e281168033120c23983cb164a30e407f8e2902ce10342d386490b2a14fc25c8fd1003215fc30b823904ae0a8c39c92e700d2072441c915880d32ea46188c6b0b4e16541518069196a4dbc24489c080d30c4c0a68b811662310c60a810500d23f1200cc5950032013c026805122ea2cec5a38b43062622ea30cc0110c321acc1e68647080211e45928745834a0daa359c3cd025d1866008861916ba1acc5da412f8b4a191c2ca8541025e0e3a359c1cd01e2035486b853f1f8218ec0e38f91193d04be8ae84f5025d186600883c901fe112c1e48647080211e40b180410b3a165430c86b316b91ce659c8b0d168e2d145a0815326e603948a59194846716742ca82330c31118e29f804d00a22d345ad8b55168615344a2423382ce418c1b0823308c51ace0269062890716542378473122a169420b83cb0b3a169c29f84832082237c5ae82cb220d120e2ca846f08e624542d2841701ee059c020863b0b3a120c2bd86b309d2013c0268c0b16ad10365ae80f1009a1674020863b081a1bdc0e681c9038e1acc6058ce8881b18ec86b80d51f2205fc0e3851d0a0e33a20e3c4ed208904be0d18416818f0044063840d002203040e386f90a7e3f044308bdd0182191c2a0873908f213d40ca81ad09da06ac1c794a50112072c28c851d046604bc06d80e1165108ce31d859d06ce1ad2097c5430b2a169c152820b0a7e3f04323863b0952277406080411eca04ec119812f083e2ee46138c3b18e62ca404b823d05060ac43a3412f808a2c9c6558b75184a30340978c7100660eec0aa82850fd51ce629f8fc110c22f742d285950a820f2c237838f082e064432385a509b607a455244838c8e16542a083cb071e169423784170322136c31d931103d214720e3c011008218ec32383c9080203fc61c848308f2112c0e390450326492c988846388c605fa0e3c647080211e439c83c901fe112c0e384fb203a302a0e3c647080211e439c83c901fe112c2a0838f187214fc7e08745038d1d361aa817e8e8b014407f864708f2112c31d859d0b4e19242ca9311064e53c40bf846306ca0d84a2c923509720a8c637874d188630543c68281106d118ea7885a70c921654352900909d6491c42e883d115622842de83471a05071e2f9864708f2059c2a0838f07d214fc7e080c1008218ec2d386490c82150c04584630472418c91381c703262b1c10787448f770c4c8e24745818218ec2ce85a70a7e4c44167851d29321d3463c8c15011e0a148c841c7838e1e343a68c43011e1d1239cc3c901fe112c0b38c3908020104027873903a249ec18693d920c605fc2838c4317023e9463247398a820e3c1f4853f1f8201042d2864709b61ce43a6930b0dd641dc38d80db011e1ce4060804f1eca040c80e817f28c6141c5e08c8d06ae05ba3c6c0c10b3a169c29f82cf1886)) (q (ReplayFast.packedGroup 6 0x44064847316d6092c61c8b0f0066006423780e916fe24541f4815723461bbc292930b25de2e0459c935516c101a60348011019211bc239891507d200643078325165e038c20b8cad06521ce45df441799020042194c019002203242378069064a2cbc07183cb0b2a11cc48a85a5082e2c9466f860f02a200d41f483b306522d5498586ef2346093463143298022032423783cb0b2a11cc48a85a500d2105c592832519be2cbc307801900820134a688f41185248745d04325802203241e5859508de11cc48a85a500d2105c592801903c6010429f85250c2201347e094d124c6426419293551e82339465783b329ad0c9600880c9079616542378473122a16940348417164a1844a689263213214fc7e084630c1e0404194801902a2004406483cb0b2a11bc23989150b4a01a420b8b2519da2cdc5e38cb501c60c92308c6190c221be23abc0e30e734aec389d14b25dd1be600880c908de11cc03493c50031186600c85250b2a0044064846f08e624542d28069082e04041e5832919d11846307801101920f2c2ca846f08e624542d28069082e2c9400c922d03a218445868b5b169a2cec1d991bb049a2d1a308c60f002203241e5859508de11cc48a85a500d2105c592810107d2006406e861126161bbc383844b232e18545d44611a47a2cd45938b1107664b8437f830d0482497458d460f8b2a0044064846f08e624542d28069082e04041e58b8706531854225432587660c92034c0190c1e054400880c908e6150c8af806908de047c384870b0eb6184419485310a56304c6318cdb048a48b4656804b075e3f0a194c0190c1e05442a1915f00220324239811f0e161d6c308870900d230e423783cb197a316c6078525048a0ca46618ccd061a48b4119925d08c6329c664861787663f0a308c0111872006403180eb018e316ca688329184e0c3c642460f802203242398c3908de0064244cb7f0a622de2064c0c9159a0042241c533181d103688382e923310c9608386e4825f110493e4123809e3e32064c0190022032461c8cd0819303242a08011079a0e3c00c85a50b2a105c5928123187e14bc6204123825e00640648011079a16542a0838f0b4a105c59286b30c8e48d423c812507d2049c020854309060c9402781230062023405786ef0eae10341868489061a078c195923889130cac62f4325802203241e68541071e48d42ca85a5082e120c0978019164a1acc1f4853f246e183c7e8832518220a049a480b289072c94a5e824318090c9619282810a5e304a192d23d1f920ec4389412f8c2e0062064c0190022010431d86470c92120c61c8479024e049430c80c9024604bc07480e3161a2c74a68831e825f006420680110082120c61c864708f2049c09286190246032400c84890a82150c0088041009e00c404683c9071e0fa432384791872006431d86490a7e3d9407a8fc10116184411c812f26fe128c9ad8325063d04be0ea8f371f7a04bc37c804b19561c4e2978cac8df31b7c57d80af165a14a45984123809e49ec09f81431eca075499240c98022120c1e4864708f204942a08543008218640278031071e0fa40938c39003214fc06088eb248e083c06481231f821842091c12f01ba011430b930b0dde103437140c9809e167411c81230116040406446198022120c1e4864708f215041c78c390082169c2a1861901821be41078e89240645ba37cc0190a7e00441e492371fa21844307923d1872185c0088c39025e006406e854107920e3c1f4808f26161bbc37586e320ee048c15580c28c33120c3238479024a049c30c448998da122230cc019002230e41e4853f246e3f4430886170912006407180330a7e00441e492371fa248f42a0838f07d230e40208543009a03d4018808b011a08e430c46b381d2038c58e46198c1e1b7c57d80af0c2f2cb42978b2e8c23335c65583bf1965183e0ac814b173d12265a9852f16a9120e668801888c7012c0248c24881b05640cec15718bd04be01b80331631048e11c900f2131031e0758b4e80d300d401b8b668033004400c8123025e031c0ce8f4701e211cc034836501a2071e04c809f037d01a60b3804d008203c41e5808b047211cc48a924b0c7616742d285950a7e07240e680690d76105c7e0923d0896302c30a8caf174633945c08b3118860ecc07286fe833b0044237812f1e8d031e09781230032031c008819d038d0ef618892e0838f071c5ad83bd122a2d542d385950a860d941b38b490d4a2d143d0820f168209fc4e4840189c6270a1dec0410a7e150c2a0904516be01440298b43169a153445241c7834e01042ca86f9034a063c0e381a307921a943b1871308c504be0918019002204bc1de86f90ec6183c91143bd8022006433883cd0a820e3c323915c825f006400883cd046615041c78123008216742d285a70b2a013407883bd025e10042378167082e3ffc034809904a60b2c06744018022048c1de86b2825f0f34239812e877b048c078801900220f34101c60f0895048e00c80c70022191c59e83bd079a048c11982030802103423c42338a7e1842101c0110032031c59e8123077a0f342b386470a7e120c2bf86710d922d2c23c823309be080c91a8bc88407169c2ca8203054627242a389c489072f445e6824917ce03b45b18153006a15041e6838f009a01042d285950a86) (ReplayFast.packedGroup 6 0x29fa10cc019024200540d18bcd01be031e59e8125018d048600c80110706191c090819f08f9048600c801500c200441c186470c92150c08b80c702422d8c59e810501c2037c5f38bcd22be085c1708bc921462f2c08d91832521081e00883830c8e11f2090c647003200441c1944c819300441c1864708f5031e01d85430a82329200cc01500220e0c323801901ca031c0648ac3179903260648217018e3d1a08ecc2f062631a2064c01901ca039c00a8be718760d9c66640c78032039c0638ccd01ce00545f380e506ce30ea063c0d900220e0c2d283cf018e485c27a928a818f0f3c00c80e5002a03645e6844b0c2a2ff2031c01107062c1a00cc019164e014c5888015162a018400883830c8e14fc2a08063007a069c0c78b2f162611dc092922d078a3fdc59883a5011a131ca10406380322c9c29f854107522c3c5888481020a01848a9401980322c440638b0d01922ca40768b1d29a22c6c587810500c61eec58f40c9802a2c5400c806101920fa45888b0f020a469c00840c980220e0c323921708f5031e00c8b0f00220ddc588806501c2037c5948b1d042e2cd4063854524c62c62063c011070e1dac38691968033006459480ed163a005408e8b148033005458a81a700220e0c2d286470b2a106490b8476802b031c07180151622495406e8b0d0032534458d8217166a0e5c593854d0a7e2c7c91383131479005607180c70032495410b8b3501ba2c34a688b1b072e2c9c2a680c9009a3d0400a40c9802214fc01f80c91275005606380e30032037458694d11636495410b8b35072e2c9c2a685a70c9214fc589801516420d0422a8331164503262a28b18802b005401e8123018e038c00c80dd161a534458d9255042e2cd41cb8b270a9a004488a8b190a8a18ec2ce85a70c9214fc591901508aa268c0ea80cd0d76308c517401581c6031c589801901ba2c34a688b1b24aa085c59a8397164e153402680110c7616742d386490a7e4efc88a8b190a8a005449d8ff71646405422a89a303aa04dc35d874d153d005606380e30032037458694d116362c640fa801124aa085c59a8545161e041c1cb8b270a9a0ddc02b8065007214fc04680150da6268c3b6872103aa4abc1cd81710a122cc2063c01901d6018406c803b0192031c026809929a23fdc6138103040e0c940908219190a1c2c3ad925b18b50c962a1915f181e00441c185a50b2a458413d9477017d048607580c9003200442a1915f181e0c942a28cc904b2031c026803b01323fdc06c86470c92045c09081b101160f4c668420781d6032400c80c729a2309c026803b01323fdc08180610e561cc438482191736081c642421980760862192c0eb0a8600648af80c9181e031ca688c27009a00ec04c8ff70206018464292910e561cc4384820717360866091811b16f1081e0308315237903260648019042e3d1a064c0dd01920e5c5a680110032085c5ad854322be2d042a2853f040e2cec1708b430a9a489c5a38313153d081e1e7801101ba03241cb8b4d06ee006410b8b5b0a86457c5a085450076019406c804f02c2022c1288b430a9a081c3ba8386840f019403187690ad903260648019009a00ec04c8ff702ee40fa0b6c0110706497c2a694aa8193013401d80991fee0064a6882170a86457c02b80d90c9214fc06480d305560d0c192839702da081c6008baf181a30242a6845518320cc41b18c0682db040c00885a50c8e192429f8b89022e2e3c5c88b9929be06c40fa83770432115426d816d0e6d0e5e29f85412645081e00883250a8a026406c80d3003240fc026803b1fee534431d86470c9214fc091930102724ee4895872d02fe081c5c08b69072e2dd2103c0990c760364069912b02fe00442a2804d00763fdc08194d1040d0e5e570854d1609081e030806302361c0c384871b0e624a441038bb1185600345708170864b006404c80d901a60aac064804d00763fdc08194d1042e150c8af806100c62e9c6178c171922048c5c2811b0e061b9ca60930882db004401c853f03ea1514368816d1609085e1e88b248193026406c80c901a504be1bb83968193150c00c915f0132013401d8ff70206191c3248129022e06c406494d100c60aac1928717025e1cf45d88baf042e4c22192c10300325344030812b042e30841888c1c825f00641558099035e013401d8ff7020653442a1915f00ca018c00887170e221c7439a812f042e308460f833102e605bc2708000842f0c541898c52825f1d9c39e812f254230249848c20825f307c9848c0681930064a68806100c603646098c2903ea034c1558c89062a01a610b812a803303a407580d90c8e192452186b31876013404c803b1fee006409480691882067c0d8811680d31acc521804d09be00ec04c8ff700220e0c323812508f900665c99301188614a42928c3f18820f3c9a040118022006403480c90d6630e419240c9803204bc0a881e50e4a0044064812f00321c1495d846f08e624541f48329232e105c61c848916e62e6c2988ba089130044064846f00322ee42988bbe882f0044064846f00322cbc5898b110a4a0744598432995f61c1481580ae864b01a400c80eb01d230ea097c0110a7e3f0400880c908de11cc00c8b75091200440648473064a2e1400880c908e611bc48a812f0796080c5c34325802203242398b6d00d2))) (q (q (ReplayFast.packedGroup 6 0xf4020910909be138c23e84591135181e2448041007a4a3c214860f0bda122432a8041007a4a3c00d807d205e181c45346098c9e43322bfc4890afe1954020803d251e1f947b3860f0c1218442ea86a921220b4a308c4890fca3d9c4928ff31215183e24484290912195435490470bbe2412304c04100fa006c01e928f0bd2181e1d092188aff010401e928f0fca3d9c24488bd1fe622da2bec8491fe6211a2b6c03b00820f7c2779288864f1a541a3888a85a71a9c16983268ab718bc8174559887247ba279c0770076010403e84f3217e104c364844a8913430445744618506392a223c5b50d3110b61b281be884710e421144178c9611f2201c44b08250ad62e0869a852f023c06d82b528c5015602a808b082e100c02a808b00360a5c216813d1f9e0d0c1d1442d882e015404584298a0e141447d441780aa022c27d93971232105c281892a882f015404584fb272e246414b84ff284a24da201c5010a0e24021a1c22d06390c9e48e850f12010b4e193850b05a50c9e495850d11f50b4e2848918852f015404584fb272e20b42838816852b0ba49cd405589f64e5c02a891b00a613ec9cb805500a220b47f08503125907f6028804d0b5a1684169405589f601540fe81e10a0e23f4285817d120507f640d850f103101560298051009e13ec33584ad0c960c9a003c049008a46dc6d68d2d03fa015414a8cf306860a5c2e3921504e2369c6ea82a31b620a0442a884d000e15146e684031b890a8e07993da852f46dc14b84171b9a01246d6834303fa0a8c90a8da7052a33cc1f7884511de0a042a28db10c12375220bc0491b5a0d0c0fe82a3242a369c14a8cf3236e0f0c3068607266236c46ea8dc50502151442642a3808a34b48db82a31b9a0e5e07a8fb085470d0c14a8cf3009236b48db921504e2369c6ea8007127a23cc2a282a3266237121a1c29519e607f40248dad236e17342e482711baa0d0c1e182a31b9a001c479434383fa17242e680451a5a46dc9988dc50686373407a8446868746dc0248dad03fa17241388dd50b9a0a546798007053b0fbc479429580aa01148838d2c84e3094c1e385570afd0156138805519e509c614a827b008a34b40248dad058209c46d84055852a09ec02a80451a5a0d0c0fe429580aa07f40228d2d072e33cc0778099053a0a5405f4397808a34b40248dad058236c4155800300b61d1a151c3c3078237341f78dc480ab01246d680451a5a0b046d882ab0006016c6dd82a300aa1d1c6794055809236b40228d2d058236c415182ab03fa015402b805900ba0a548cc829b0e5e369a14ac0491b5a0a54116939703fa012c2e688590aa62142151c0491b5a09ec13f92151b4d0a560228d2d009236b41608db10556015402b805900ba0a547cb8da7054609ec39742a3809236b414a8f971b4e011469682c11b6207f4151828104fe33cc6dd8343a2d606d40d48dcd1ba214c46d142a3852a07f42c988510546519442c42a38092012c2a94295809236b40228d2d058236c40fe8599236e2e945d185571baa0a549bb85c7242a46646d38cf3050221342a282979b8a0f049984295a36e01246d685571baa0114696854b058236c415581fd0b36164c001805b174a2e8c14a85f51b9a03d41e18447233e1734679921529ba369a14ac2ab00ae017402d820585c61d243d6856e83fb011469680491b5a46dc5d28ba3040a03cc07a8dcd03fa0b1416380cb0b5e4a6c6ea861b000e20820fec0451a5a081407a8dcd01de33cc0798db1010201246d691b7052a08bc11a91dd03fa15642ab8da70546375430d8281000e215214ac2951b820114696820501ea37340798081010601246d691b7174a15f411885590aae3eb44318dd50c36028c003887901ae251c1ab8ff911c10a560228d2d040a03cc6d88dc101ea37340778cf3010201246d691b71746168c2d681fd1eb208c42ab8dd50c36001c43c894706ae23847d3885504e348541408da6840b011469680491b5a46dc5d2820504e1001e00385f51b6109c60698029004e02840518fad27520e8a102c0451a5a01246d691b700862e945d182c505820b1c9ab8db11b8216bc06883d525360df46ea8205052a186c21783c326da0e842ad8223045246844318271100e022c230938f02ce505a138d1b7052e22e44008355271e09c446b4297808a010c02584290bbe1e243fc86a90caa1ffc04584bf08c10a568db837d07aa010c402890d052a0a5c7ad93750452218c4658031128e0d54470827183120c241384297808a0124025839d278225044a385dd08590a56402837d2536010c85a83a10ab6088c11491a110c6022c230938f1196251c0b3835503b606244704205a36e17cc2fa8f9d1b99001e0248dad008a34b45d18ba5236e0d0c2f980491b5a011469682c104a203cc17e829719e60114696827b0006015c02d918f009236b48db8007174a2e8c1a1827b052a08146d3434385824a142ac90bc864b00cc022924885c34d848c1937084333f04a0e90f68243094418e40c788da193200cc01500220e0c3238019018e2e2c0d581a308f9031e00c80150242068c10c8be701c2031a10cc015003204840d185430432457c5e481971756042402b80110706085c8518325167a025c1cb8be106ee0b845e581f50da90c962a1915f00220e0c0d18217214614fca68839729a6) (ReplayFast.packedGroup 6 0x792451c28124cd227e2ab825301e60b043ff823502664a4a358c10524dd1abe07392ee8d5b4bc41f791b2818704240b840698a0201ec35686af0f52450a005c23d235e1bec061800b001a01a227bc1cb26fd01ee28087fb0d5a14043fd86af1146177c32986550a021feca34889f09ee1ac45428a9715c608b403d8990914714043fd9469113e13dc2ef8a1e913f1fec3f7850109c644fa44bc3c3265d13de3fd85010d5e225c27b87fb0a02177c3da889e912f225c27b85010ff61ac43da8aa0912f14043fd901f09ee14043fd86b115e2425c44b44f7a80213dc26f85010ff651a43f788a3114e407c35686af0c461604349889f15e9229e28087fb0f69228e28087fb0d5e137c3fd87ef0a021604451913d0d59228e28087fb0d62177c578489fa1f6425c54c489b83d20db244bd0fb0d5d1ac62ed86b0912b093c9d2489187a21132446c13d1eba08b42f69147073e212c06693fa904b02f49ce91028b1f163c4128fec911707c40f7857a910f16d48ad8ac490f3196433b43f7806600e41eb85b708660fda43ac7e31fbe3fca3bfc0f905f91d3e3bf874e8f9b0d643e6487186b24da2433c10902dd218618992e08def08d411b8089005e0e8a00dc01b0ded048e00d81228f2b006c3ca485b80363d0242bc01b2485215600d924a8af7006c2bd485380364c1a428c01b21a9213e00d90f2909b006ca06484b8036448a424c01b26f9211e00d93e888cf006c233484580364e8a26cc01b09b1210600d906c907f006c7b0482d80363e3a412c01b2209208600d90d285eb006c17a4817803641ca407c01b20c5202600d8fca900f006c7fe48058036405a400c01b1fed1fa600d87e88fff006c7cd4031803600c2045c01b01151f3610a87cc8fd734441408e568f9b3f6c7ef94188f7744eca46478d80360f3c7e94787829a04aa3bac4fd23e510ee2db843a85c31704170432981c60ca23b4c50115551d9e2a1949e8c6f178431b412f875a04ba151c2c105451d8e2ea91408d97115c3654007808e001a0e2c1c524151d36176822105911ce633493808e6f19fc9d647338d064eaa337c3d10cdd1cb601c92bc8e5716dc9d0471780360f4c12c907280ab0fbc9a686ef015e000c00780548e1b0fbc2bf46ffa2e2432a37cc2e928b91b9e22b84b908f11b5628f84e88da704140a491a68d97014c02784b90d93197425446bb9b8e107c6e643378a5a38c2170c261068e0cdc34a41f583ea0b82359c49522391a6e14191168cf742dc06a80d10896111405085e92659188628384ff134118660a994551f6d0e1e1bb83ad070d18461da803901d6055c36f451ba7ee146a307c12b0e660d6a303c4570cba41a22a7c54f0f0e109a2fcc31d22720c822f2c3cf20cd15fe07192ee8afb175c3bb878908664ffa2b6c2b305623a2a2a8cd411a760abc6a84549876e0e12279c14f029a3b92227c1c32631108e0a7812c88070a7c99982a486a3006c04582590ce90b4e00d8f8f0ce9061e0d2819903ad01f6188926c80ef00cc07192c680ab00e41f783b521d900ee2c985a3054d006e01d88af0d8a0154453803b115e01dc00d807d030e225482c844b11220e844518435072a3cb20c3c03b115e4f2440740558076425445740419d5634241428e4e807700ec365902106a200ee01d88a8807f0d3c17e403d86ae13ca01dc03d007613d4446403d807e175401d84df00aa2b1401e8041251e225202ac4390b6a01543fc87f50eee1b642fd86090d320b541a2939b10ea0b5c425403b807600f4020847f095e00fc947847d08b20b4c0c38abf084624720c3c7fb0db6474a01dc88d007e17cc03b803b008201f4201403f914e113c01f854900aa15442b6818710e2401c4334187807a00ec2768187069a06fa2b6c03f089e15442a4856d109615f43fa86d90c1115f62be9013107e409c404456d807e113c2a8889f04be17842a485bf0d0214ec2bf87cd0f3e1fd43f69013270e15b22bfc3d7112115b644d93e5110d15462a485bf0aa215fc2b688408aff41bc42b456d8cf6222a2a8c05510b500fe01d803f069e1aaa2a4c8a7111a15242dd889e8a932244805856d113514e62f2921889e7098ca4a4489868e1542227c64f113d0ce681783279fc6502a14ac2f1297501ee09e831c80f317542fc405586722acc454889f064e010401e928f0b760154853834526360a54837884080ab01ec03c807700fa015424487ed0fca1ddc7b39047089e13cc2ea8abf1092099c82844f3a12e4e34429444f8912213c490909d157e24fa193c041007a4a3c03d807900ee01f402a8489089e0c9c82389211fe62412193c7f50db2227c2e0864f214e5214193444f8b8201ec03c807700fa015424490972342159c22787f90fea1b64453889f0baa193c2a490a6889f229c55f889486730ce444f4429808e1bfa19cc57f091200f4020928f067222f43298505085211fc23e84af089e1164460853911922b143fa9001210a22d427988cf0c9e188229cc489117a141432985e90a72486446290470fee1e4c2458395116d14e600d807d074110a619c84df221213dc46743398912010401e928f0852181c3fa87fb0db6183c559803d008224c4020803d251e249c800848921a223d427a900121a223d4228803d0076010423f8413095e10bc29c882503c64edc0b5817b11ca0d5417f83388c1f)) (q (ReplayFast.packedGroup 6 0x2fc417380e7162e067c0d88bad16ca2f4c9b887030e1e238424084970fb22e32173cbf705ce2e3424b8afc85cf16345f482e7076a128a173c42908e22d920f6c0f1064607b41678be90a462fc2167c52b0a4a32fa0f6c32303da18e4321868b0d122384256816129460b3c0788a9f05ce2fa46548349094e1b7439d859718ba09343388cca8e77036407480e301ba022c61e8b2b16a20bb488346dd82a21a1e2388b7a8b2f012c81c44a7806a00cc5bd81b116550d261d6846f19310b9e0f686390c861a2c344832311c212b40b094a309020b3c0788a9f0d1a14ac5f1841d06920b9c2c684a717a6054c5b281b303362f6c5eb8bad06622a9c557458d8ce22fec1268bd2894f107429584a685cf1a3434380d9167e039c076808b162e2f3c0da910717ae0b9c4c944a7875e012c36b877925da128e2378bde86931a2c34488ff0a02245a191c1ed01e22a7c5fb8cc7196214c4075804b075e337463381570ce2339c1269039006a00cc5c181b116650b3e0f680f107560f2c1e984bd1f422bf40258bf7198e32846738c6701d600e450941ed81e2190c31c84a315fa2fdc663853319a903c6078858d15520d9c1b286dd19aa31ec29681ed19b907d601c90ec83db06540d581a7069103c62c681f515521b7426081ed06ce1304633867119ce059c2d5859f0b2e311430d85f506ca323c16780f10646254c165822112ea45641888ba48647020464786890c8a18e434682ab05662d640678025276a23ea167c6890c8a18e42d5859f0d1a13ac166887b1c8623d2078cc7b191e31142d5859f0b2e4aac0458b33054a03c41418b59059e0acc4da41ed8dba163432286390b3e19c46738c67094e07b4027805100a61cec5d28c2d064632c42a68313118d07b60b381ed0115129e36e858d18ce19c4673824d02ce07d455486450c72237c5cb81c917862d646478097094e0c7c1288c450bea3f5a253c0e10286461c0858cb11706129c95a48df8b1a1b745d28c8f11be04140848b83031e2f0a46fcc670ce2315c67346dd83ea1a2c34481e91219163683f81f5955207d436e81f506ca31ec34581e91549129e4df86fa83eb07d456581c3032a165c345868d021e06349c58029031e190c2c6943883eb2b2c25386430c72528c55481f511be0d9c2c68aab0a4e2b3c25c8bbc959f1a3456f8acf16e22df4198849715b22dda56fc68d18aa3184198849718b22b6620e81e912f52b3e9b881530e161d6c196823903e2022a555cc4518ce2f0c5c1824926e2054c1544349966631146338bc31706323c14181530691237e56584a70b1a07a489386450c720c7c46f84b91f8d237e0f889368b1b18e456c84bd0cf107d65548aab034e07a45548aab0356163425386430c72528c34586890d1a1a1c56780fd05ea022ca64825504a2237c7368b3318ce2f0c5c18c2d050a07d22c6c6430c72273c1e0858c95b3190c31c83d3078e128a567c3450b56165c152868b0d121a3434394c903d2237c6754acd862248aa565c63928d51b7636e8aab9556338a253c6430c72057c0b384a69557148c6754a0b86aa0d5c5054aa983d2331c3458aa58d122a8646f862113292a7e6678bff0a5633aa356c09106ee1ab254bc5950b4a105253fcbf70a4e2fb2380c41f260a1c040974a6594ca29fc125823d1cfd29fe5328e7104823a92532c23f049a092473b4a43811e1ab2429c16110a528be12693b28ecb0b04117c251045d0d268c583310e161d941a44a1fa24a00c250ecea31dc217d47754a178cce12a2005c2b10015263e4c78dfa93ef4ba4552497d92fa02b24f7c1530dc91fae3308421083a356202ac3b500a901060208d010fd51f2e13187ca93cb0e2c01847a588a21e94a30448984c212224f0cf8b1ece0bfc1aa91e693bf138498549dd8b82525a4e8c261068e47a24e7c457096e11ea3cac04d0f2927361e491b0937f093401a8153234526e60128137019d26ce01a92528edb03ec1e492f284070f44101475787d21d5a37ac76d0de926c616090bc935f041492049a3a39a47d24d0c6350bea21d2467c0852811232e46588ce931f37dc2958dda9277375c1888eec926324c44ea89b31276273a4c6c98d0a0214144f2498d93de13f44f44957a64e11ea4a3c51703b5233e46789d8928b2adc27e8abc83d707ac0b4494181e6022a49fc0f101e60dc249ec04f00a20c7249dc26323d124de0288253011524c62ea85e1136907ee0fd820e9257140456f44619a1e118413f82851a0d11862308cfe924f46d47a24925850a24862a289c4923b020c04482fc92331974a3549159dea0cc46f8490da64214142808996921714ac2948f3c920b166c2c994ee920725641ac894c919f26c41ac89cc9197232c46748fb920623d447d88f512dd240e4a889f712030d544ab48fb86b2260a47ac35706a625e23dfc1190f7d084690a821105da0b2a479c8e5132a140c4cd48e58a0e14144c648e1a0fa2baa46fc5070a02263a46bc5450772458a467c9d106a626e2465c35706aa26ba347c5830c521a3c26548c988723dda462c07b0f52508a460c1eb03da15ea45ec3e307ca00c206bc0d701aa009c040822e917305ac97447e78a6e1f9c34c48b78c9a11dc1c1801083130c240c4833c8f9717643e548b593860d1c5254327864e2b12457c14b03c922a6a158478914f04240a583312076) (ReplayFast.packedGroup 6 0x1fc43fe468f8d321a3c34b47e189c6400c34b87e50fe63d9c3f049c5a2021eba4c8c5bb138926264c4843113212d9e12a90f896cb42cc15f46199a3a38cc6cb86191dc52d8e985918122e50d46026835085870b0c7ee4ad3887210d45694b618622361a5afc5230a6239025aec5b51fe2111a35bc5b52061198e33186b696b716d47f7844696b324041ac895096af038c57e439b86ee0eb41cd4b53829629fe0848a7e908f4f9c423497192e2141c4bc4b5190960c8202ac0e700a91a0e34193bc92030d4c48046f9869e1be25a3c5b528a1086e11d821a8ce7073c339485b809a216a15dc5d905751cbe01b872e8a9f17742a7484f869e414a333c667109d21163458844909b199c4264b459af60a0467846c38d862d142928b46969f3ac46d983111d4d26fe07a87d0936b26fc4da40c3812e030a5a5c311061e36aa5a4c24915e12d1e72085231c652d1672085311e891c4e0738712877b3bb47918d9f077a375a366cf451eaa3b2a233c31d126e1f02216c6cd08cd06e621681b896872d0c68b83ed1a352d0e1f883f31e49164e2c9859b05952d0671f8e070bea38c259fc84b27752cf659e80eb01d23af259ece0701da38c259dc0eb01ba357a59ccd811b3a17d46ca4b3782ae052c6da48bd917a4ba2037c03500dd2cd607f92a896673fac2fd4b2b8b6616e44e247eb92da252c4b5895b13ba253235ecb2b1e5119863f586bd0cc12cb607280e71d7d2cae2128d5c815302a48984af3879e104a553c0dd01c633ba4fbc4e709c228aa054c93307a61b142f99059015241041b840a992661b14054905907a617cc0c9904106d5261e82c948708f924fe1a781c092671b148d646b58292054c6dc40bb92d6252c1a3895a815302a47b180bb0a310e2e2e682a4817702a436285f3098213d41c580bb08961ad4239841303460db247bc14b02ae36e235ac5f3015213d4362838b286d02ee05d81e703790e2e27a84c30982196447b844b071611cc0d78412871713d410384f51f221a2435a85930b4246a4a4194130352441c235838b280a2cac0eb48f789ea196405d81e7037211cc35a8593286915b618a83131dad061e6e18daf061e36e2054c0a90d8a0db40c384ed03d214620c3c6c50cb215b40c3489b91ee138449945cf89c227b22b6c6c50152226a23ed13b154d061e35a93f50b424ba2054c47d0d8a15b432c81b30b9e11cc32c93f5035e069423681650cb21a2435a9059030e168c2d0859d05322bcc06383810151061e0d284c102ca50141a881868b9f4ba42d086b48adb11f40d286c506e113c64cf898b09c6261a1a8c0f306a111f61a786c50ada146427884590be6130434484ed13ee11f42d685a10b9d15b6362893f0cb2130c26081e90ad924fe32c86c50d6a167426186890be6079c59691cf127e075a596d05924ee1f0258fc579011515b6a02835106e115462b68551163e3ab2054d40503ae02a4595d1cd1096050a005c14d0015026e04d80be964f0f84054463983ba076c06981610c7110462ca85a508212c962ca85a508312c8e40389e50559287e9078189143d2c7e15c8e72822f19243238116963b042ca07400b8626002a532c161094d26d64da8a651c92091c7524b1b82ae1cb258bce2117a227bc5b14b1384b223ea2b6c56d0aa10a9e2ca85a7054d2c4622c937b09d250e2587c5950b4e0a92009c01307e6469a586c599223d0e9e2c993ee85330f141d3428d851a0a620fcc1f9041d174e2ea85d2960f297c2718a56960b138453d429b886a2a62147c29b051d0ab60188805070109f613e82ad052d2bf63dc8fbb25752bd62da85b928812bc60ab92d49557009c5554aef869e0da2575c4352861173e1c180112586173a4daca651369003e1f9800e95c700a49ca4ae1a14653144e24adf80220a7c58e8c35188e24946014ad986220c5473d4acf9b962b2e1889244955700ac0c6499f89c2139c4cf4aa98b365202553c6650bf12a9604b8596822f045c4004a9f8a82427a53fd0e3248104c60a5813103c928be7dc930a813f027c97d400fa69a28bc0074a658496090c12489bf1ca1003e01c86e30dde0fcc964800f21d928be37791be936b26fc4da4a13a67600c2508c1fb041e150c32649bf9f7a29924dac245049a39324d7c039207126161228686871300dc2a283b9071125062a68a3c924f0144128808a823f037408f49218a5614cc761490b9216249a48bc03524a117f607585fc91ff313c625864c91f701344a048df80a2022a3ecc1f108951d664808a108bff10e421a89848bfb03746b045818bfe16042fe473b8a623afa36ec2490d0f054c8e0832c8783014c1e0808a8c7300940a140b3850602ca30bc281124118461bf847c8b2f5384062458d8096185a256c4852519129e0878142894700e419687550eb21cd49a58fc2869313d4221411f82a24b4408f42e78e0a1842167c1532386047a0f6d08f05e21e6a078c2e701e207b4294852b059e1a1c65c41ed81e20b9c6638b830a6614c466a847119b903c617380f118ce14ac62e40f183da2bf40784323820e4b4a078c2e701e22a7c663853319aa03ac0a8803503ca4b4c3938005145e19c467341ed85ce07b42408323198e14cc66a8497174a04140a89152864712040a885290a5632e424b8b9d135e04148aa42e783da03c454f868b0d122fa45fb8a7f0a46))))) (q (q (q (ReplayFast.packedGroup 6 0x114422443a5805e0e924f6d3390cf927a62b385ed276127968388a3288f718f423d4579844615e49c849db8c7e19da4e9c3db1fb25182242cf011b7a1214783457d8b6e15f22a7c3950a9d1db631d876c85d717a41759382939b238478349ab89861304410400b9aa63b547578dc11d1a037c005499185660ae473a498d8c7e19d210ec21d0591262631e86748c23431c7e88610928b43a449b86748b9324f45a843e58b9214841f247bb8cca0dac18f82510f7513ce0198249050613ca485c24901be27ba45bc01107062a5a3b6c6490c8e22da086c087021917fe2ff89888487090c3b645af9d7a37d477c8d1b1b2a16bc770479d84ce4882279c0ed09e610e4172478784921d1a121c90b04851db64858e388b8b039412485c48ddb000c00281708d5742dc30686051ebd1a6e04b8fd68b8b0a0c376869a8b5f4dc48a5869a89e703b41248fc8894f09cc59343e587ca3b1a200c30323f90e0678b852d1e4109c618e82711f8d0a4e97d826b80524be2121ce410a4e38ca0e0c0c323fe45920bbc3110f0d04c612182de8137018c04d411f8a2e077208cc65f2639043603f844a813709ac19b85c5013502fe1499082814b02946b140a79e96374c2438f328137026c0dd81bd04d62bdc19b83690c2a48940938380814b35742998d34813702fc0bb809b07d209ac5948337014a04342008e3b1e92056408f819726fe029c0e78fb7023235a208fc1c1253a102c9068369023e04c2200c90d15ca26340bd83471562251208fcd9b1c76337415f811f1ad1043659483e9021a065c05388d711c213cc71d8dd11dd2038c18886ab15e20a1411f8e69242a3a72086c8d711c2366c6e8940725c1029613583371652026c0bb80bf014a070420088e1021a264414183e521762dda200c0a5038209ac19b8b2915ee026c0bb80bf11ae23844c88007021a0a0c1f286152176359c1d583c907862e4c2978e0f1b46389c71f8311090e09343ce410d91c204340b584a7299210044f689e713c611441ed91f8894f060c90784058062201488c43e59d8614bc7034131919e0f9425340a584d6026c19b81970809026e0bb80bf04d62ca419b809b0eda029c052817b0306243497d8e3b1e920564071833715ee35a42d7808f050653942e482ab0c2a2dd2052c26b02ee0cdc04d876d014e2ca457b80bf014a19cc44b88d702620a0c93985c99d8e3b042948e048263263471d8f491ba23cc4071848713d2274c1aa8130814b09ac0bb833701361db405381c1021a2ca405f80a503be05742d782830b92238476345af931a38ec7a48d6901c60564047818da49a0792053cd251a3e14a467c40a5866e2bdc486818d19ba029c05285af08851db60bb826b165202fc3b6817b09e1264667d852f1a411db65c68b0514bd172690685c88b9f276c2e7880a8d574d2489a426b817e145a0bbc0bf02ee09aa2e5c63d08ed05de0bb89910382049c08685cb0c0620b417a91d52851180e2e68b0d0f421064136826913c9172e0bb84428b9327341c0c82d23ad05de05f817704d7145c19b417782ee0bdc2e480bd158e0704586826d04d204344f2841882ef02fc17b85c902ee09ac15281970ed905de17b83730c06172c0bc817707022c340cb847f07924b0a1c0c2f70b921db40cb86ab054a09a40188805041a0e0404084448edb1db40e045cb8b922b8c2e5847f032e0434152826d031925467db8aa324cd235e4a88b36812b02544d543e582024ce417e93af04a220e21efc3df088502fe05f88d7037a2b4ca2e86f91ec64e4c1f292e895a7235c05f81bd0376441c0eb836902ba03e456982591ffe43f2569cb1d275e52724bfcad315b502fe05f8b9891af02fc46b409592ea0d544bf4093812a024c3cf40bf817e0f7c974817d017e0f7c28f90ce817f02fc221459781ba165a5c9cee71c6e3d347938d21049a055c01c944292a3254429485211c35254678c85251c311d663ac8950813703ec04d4b75923a46c24c8d225032e11fa05fc83f017d0e061e483c30701235ea3f83368dab17044c840bf817e2a4436a40bf91ae2dd417d8b9325d206f41f280be972705f45c98b998a3e0cda5c9c6151731235e5ba8b9311ae06f25ccc51f15ed2e4e0be8b7508b21a8c28f84d5066e16b485b905f0fd52e362738a4517130d1c4de4b758d9e4fc23b6c76d08fd172e8f292290c3511262ea844909a10cde19b8b748b8b1a942e285cb08852dfe0be84da96532ca45c44b379c3a3c6c2978f1e912349dc4484af795ee2dfa279cb3709e636825c4cefd1c2614a47814b7596ea2e34294852b1e712dd671a8e3b0a4e38ba19bcb89066d2ca65ba8b28887f110421f808a91af43f49748fbf0106476a123c24711ad2e3e1348030971b3cfc2998f4896ff38f47a585291ea52dde7e38b1c866f2dfc19b8e3695ef2bdc5bb4b898a4214942918e2c96ff14bc2988f3a954b03745524b7da00647ea5bdc64f23ed2dde720852f1e9d2dd629085251c212ca670a852f1dfd2bde29085251c7116be30185ae959300441c4872d181928ce519907515912b6e56d843115ed286e14089bc943300441f983ed165119ee0088383017a2c92305c0f50cf516be30585ae94272aac571810f142527de4fb8a1909c6286a5b8ca8909c629e25b7c3cf265d2bce1e58af296d300441dc83ad19651ff6110831c8d2f) (q (ReplayFast.packedGroup 6 0x5602280b529b604e4008838308220054031816501921654352864901f2065c25c84c1124e0bd441c9199023e2c7436f8c768273018c23880148247048c12682411839048e634823f185d045e08086150fa100560229263019202d400a8595022e1a940dd85a700c617943e388570ce20fa40088383164a2dcc00c8b95244e497484c873d0246006c05d41238022301c1c48c7c822f02d40228063002a13d42f24015840e048c27c8011070616942ca8123082a011493180c900c602d42d386c529b602dc27787c7022e20040b08103002a12f409c88210fd500560bf892b0a2e2fd45c08015283d048e03180b50ce200441c19257008a498c29f8541251e431c27986cf002200e454b8a0f18b6303c00a82450ef902d6022863b0cea085c03180b508e2063205ac04524c618ec33a8217024600441c18893033a223c2088011070616942ca8415008602d20cec0450c7619d410b84311999045e05b819f022d048e03184c3008a18ec33a806307a6203c7ab4045808a06742a18233033a00441c18045041a018c1a48671136a0fa45808123172a0064008853f0a8212e439690c7196648f456442338cf6083a106c207033b13d402240ed8c7616742ca853f0c3a285433a40b5833e0672022c045041a0d22022c045040e03242a180ed041e3a245878125016a2002076c063069219c44da853f0a8212e486380c90b2a011435285a7054208cc08f82a715be286430b80ed04fe202a076c0ed00c60d24338853f0a8212e48638b69008a081c2d28647208a135463681d1172a0b9a08fc0630972081c06485950d4a065c8cc90450d8a047c278423381da004401c8bef19be318c8528cad1826055c0258246808b0d24022820d8d9e110a022c06308e2018c1a4867100220e0c92b80ed019200e429f85430a8226d494790c7008a083c1068e89049e09ec5878463016a00c40818b1728ae08cc5b58b8525022de2022c0110706018c1a48671019226d492b85950b3a186c07685a7054201148cc81b7054e2b7c42d8233247a245c1728b850bea2de2022c045141e2a5c119891716f109fe13f828316310d261b980c980220e0c064838709060d241b183490c76190410b86748c8318ec33a80630192165434e8349070e06bc0b283d31626338450c819911d6411444d84e311d90ed600883ad076a329a1a4c0c900220e0c1c3848301920e1c0d7806306920f3c00883830b4a4a2c5b7807111d5120e0d78b24870f0324103434995660e1c0648011070610440318349040e06bc50c80ed0a7e150425c90c70a86120c1a789b5041e202c57094bf163652ba241c19920890e1e1a480110706495c07680c90a7e150403184b9218e00e42a18bef195a31048528cdf0096092c6318157048e48ec9878c12869303240318671031b33845fe8531199903260d9863b031a032410b84828193063406486cf069106361c3863b031a120e1b18674870f00441c185a50b2a520c0da80ed031a14fc2a080630972431c2a1834f136a083c5708387009632cca54925f11dd0e1e11980110706495c4d742e78a7e150486380110072011481c423382a2055c5b6418d80c619c411981a1031908ce2ce85950a7e498c12b861d11a906360318671031a14fc2a084b9218e13cc0cec01117fa333460c8b87178e31ac12282e726e106360318671019318ec323864911fe2e1c36e8c6a80c719043b680c90336018c7a3853f031a52cc27a8890831b169c3248b8b06823d1c0ce863b0cee00441c185a50b2a150c2418233078e2f145a684150dc20e1ca448c87031a2f9c5d583ef066229120c6c01503190e1e3708011070e20ec5f38bab0d5a2f8241dc27b0dc2067400a8fb9162913ce02294d108c5120e1c385a7171606747a385950a8603b45e28b4d054a1b84a44818d17ce2f445e494cb179a20ec279418d9776120c04882850319283e54b8be6854f0a9c5078010971706cc0644b4d83620322241c4831821185e0088b21180e185c63e4b15802249949388bb88dc349fc58a40ed802a2f9c0768bcc8dbf075c05d419d971606745f54045809601145a6438780220ed41db8cb6865b1b7c39a838685cb004401c86e10eb60cb461994bf05c9285612b88d4941f2f245ea8b15124a2fe24f2ca0f13ca28525c5c15b02b22f4239ec049008e2e42226c07500e21132397c2810e5d086e5e58b8b0032004401c923d0dc21cf4a69821a972b2e545e8814d17152e560a5815717291e4620f879097333c5c2998f1c972718049ea4187830e0c445724b8d900a11e25bbc0fd05f92dd6481896c96a30c7490882308adb3a3c2b68dc292a70acc4a94b4b9e0a3c042968efa966f102490f438187023c72594d11b079a11fa593c5192656147250fd17f0a31103e103840e8317287c0c58030963f09042c64b05848a09347374035806a00e46c84ae5862a3a024e7c3c9139d166e2cd909a95b3197464943ff8aae530a1bdc3ff06f512ee56c8b4b1b6907ae25d81ea8953115c2544ae38cd617e256dc153029a35ba35ec6bd083a10846ab4ad381ea3e7211ac5271c05020611b8235004e020406944bf897e12f40454ab18aee2c7a54bcaeb2265100e2e68402881f103c23f49cd8a2e2732464d04715091a5e28288c91589160616a858086670d5c34b833293df1a042f0825f1ed11e461d787908893) (ReplayFast.packedGroup 6 0x694764804107e646420d4c155031e47146c14155802636cc08481050cee3792009c1a91d7e03fc3a28d8302be07a417381912086113c0ca8d091a8a3b2406d834107560f3c1e483c31d8a3acc75b815500250d06186804f011608e41678ea685cf1d146c182e702a63a9a173cea70e8a360c6f2810703d206a475f83f10e161d6c17383ab079e0f447628ecd09224d4a173cde507e21c0c3bc81e903523afc07f815f009e313c04582e71d66163c1a08481092e125475b8ecb025e1094356c3e51a89163e1738eb302be013c0d48ebf01fe022c6f283f10e161d6c3a28d83020e07a476283b70b1e1246186915909021e5a173c15f009e06a475f80ff011637941f8870b0eb607a43a28d8305ce3b142488145061a163e00d93531c9e095c766449185ce12442c7863b835a524c755458f9d963b142908ec88923379417384811d8a06a475f87451b06041c31d879685cf057c02781a91d7e03fc0458de507e21c0c38d81e9189e1abc1a084990922125c3a28d831bca041c0f4804f189e436c2378ec909ae163c3b382e70d5a023459184f08d5f12541a046ad9bca3b2c263817087e31d148c58d8283531d146c186ad1bca041c1b58ea702a606a40d68d091d920fc48c686ae8d774bd46a246ad83260daa355c29f074e1e72352c3d1126d1a7e126858c8d3b45dc6a241e383c60dba0cfc19f1bc919ee044823907420dd40fa4677831e360a326d18d261919261f8917b015d191e2638091293519062978ec8895b12b46d9463b876e0ec47598eb706f2462230ec1571d4d0f361e680ab034e06940c780410c3a03f412c8b1307823ffc02784730c7634e47358ddf1cce36a472f808f0212121ca4d842320d6277a31dc033050a08ec6a58ef71e0236f47828deb011e036c1d8814f250e121c38f86ef13bd187672382851d0d186e35d8d2c8c2f14cc77346158a5614a476e460b9a4e33f42948d228bdf13b441f45e589ea0bd430145c1a0ba135a2d3c33110cd16962f68fc08b3b34fc1898d2e8b2b0f249bc84428b1f0b9c83d4585a15e43a44074579a15211aa2a1c8b514f5129602784a48a830d6432a93d28a7f16144f0947a89f3197422b82a489e716d43ba44eb8c8611e20c0cf630302373c1368b8e897b053c8c2449da5c2367a244d2cd1ded0e1e3ac88f513050bae1758387216e41821b9c9ed06e500460088b9289070044355447d8022284a235c01125b1118e00891ce851f0044147428d80220a32224c011134510b600889b0882300442c743e58022182a063c011018d0ed6008949c871300442f7438780224dda1bdc01121790afe00882be86930044962434180224aca199c01109390b9e00891cc85cb004489b406b802201aa166c01108d50ad6008919e854f00443ed42a580221932148c5b5288909fe2b38f6a848f188ca0542338bd24d3a10dc029005e0f8c3f44217908e4ee20c5d20f031508463278a58841b1754a3c8446840f00440798b6483d704d40f542038a1611220fcc5e10665067625783e4831b42bc4a2417f89c62df20b6c64b108d04e622d9118807f022401f409d813a0dea091c5ed0af1047e1488b66823b13947f4902f0c460f6431793d10995045e3cd842c81f307e410840ed81d22d22064c93d167d02d6362847c807f020c01f40638a121e92022c5c10911006e12293de80331e3c1c2401589ea1112008c06300ea01c400880ed0032165400d86a500320052008c5a500c600441c180c90b2a00640388045016a10643e240c98032165434e801580c600540088383082202d4064818f208a03e444d84e3143223b207cc06300a60ed400c804d002232b45aa8cbd165e0ddc52140c98032081a05ac019002a068c1034019808a018c0298051009e14fc00c867122ea3a2445088a5111205b408e94de80330054022806309be18ec2ce85a70c92165405a80190d3e06540d5834109d645d433a9247042e0b344508889115620f442e82ff06a6193c1a382b4816b165400c869f003201142d38649002a06541a0806309d606ac45b80110706491c44788ab107a0d1c4404063816a032400a806301fe0f3c076c6cf08950326064801b002a02d40b3806301fe0f3c2ca86a50c760b4c33a8c830895032600a80630c7602d40b380c906ce0b4a064c0150036150c0d59247041e215c05a806301da19c456f8617019240f427c8b3481db005400d80b502ce018c07f863b0b2a1a7c33a8c830fa102d600a806301fe18ec33b82031e8d018e00a863b008a03e405a88550036165402280150b4e150c07686710d8a018c10381a3054a083a031c01503d216542d382a10972081c28c890d0346018c63c40ed80220e0c20885950d4a00542d380ed0542081c0d18ce11432010440540b58036215c00a80450c7602d407cc71706ce19d205ac0150356169c2ca8543054a083c05a8ab3019300540f480ba816b491c45b8011070630d46038b211102286a031c01119ca2cc44928c14808b005400883830c8e2b0a00dc015003206941034019835a00560228063016a19c400a80510246014c0278b9524c600645b48123172a2f4410d8bc88033014c5b480110072010c02780192071005603180b5008a045c09c806310aa011493180b50ce2032400886c5002a491c07c801b0a3a12e44708b3119ca30544928c7881f3005406481390379))) (q (q (ReplayFast.packedGroup 6 0x114e78b841f1e210e9e029804d0cc20e9c5934437809a004c02980511d2a107c74c443383b251c21cac1e1101909061808e4280c70e5432b85dd07b6010c271908b28c2018c3d387a9096612c43c487c30fde109c3f19109086a10dc120880322c5076636281d907e21b2c28b440383c220621f8c3cb10210fae028804d15f107860f481e0879707a40be9404878b24e446e835710e50e9e288881083c305eca0241d98d8a2acc026804f11260e9c1ed81e1078a14241e58ff30fea4004408920902d607a40ec43cb809a014c02785090c36114427182b7052e1e9c3d487830fde442427a88f90b7e10c4994856109423caa1e2cab3074e07844498053009a0f1449684e3094a0a5c257856109ea23e21e2cab3074e078444986cb200e014c0268a5509c613d414b41e191260784365892883c3252428683db1fe611443fa9001102213440b581e0874f1b2c4498053009a0fc414b8893009a014c02783eb1272238448f861b1fe6194c3fc87f70f861e4c1d3804d00a6013c30d891f00a2359433686710ac60f1449783cb1fb6122c76d845306264b921f8c04d00a6013c26f83eb09ea24e4470891f11da186c7f984310ff63cac36d84871edd0fae276883102fa20421e5c051009a153469e841f1d2d0f16029804d1e6a35ac20f8f42874f121c2968f2a873f4f642f385eb009a01cc17890e48653430c34c42e78bae3fea15bc4ff209d0a5e35e86be846b14ac11a42738bae0f5c219842a83c716fc2ef867f09ce141c86687ed0fca1e0c3c48f671f0a42c480f86a9052e0adc31685e283a718141d341a989da22e20cfd111032f4de41e480bd234a359c20141558ec21fe42c5413b8a021e9c3fc855b099502c63359051045a3d742f691df04e60e7c426884b0276451a046c0b7094d010608791128027352449e8051009e1674444400f808238240098db3001e3b140a781550162360c0cf8ecb0352078c764808d1bca06440e98d09032e35143268ebe811b010470480131b66003c762814f02aa02c46c1811b0e061c6c0d48481033e3b2c4198519098a05c4061808d0d75078e020863b1c1106a60588d83008238240078ec5002612f46d9419f8162360c0078ec50082382400984ac8163010470480b11d7e068c684818f1bca02440d28eab034e05540078ec5002636cc0cb84230e221c742d38eb0832f010470480ff002636cc24084871d6e0f0c87b8fa9251502c60208e09034e3b24007852d1d89003e753800f1d92010470480131b66069c6c188611cf201440cb80ff079e02c20cbc00f1d92010470481ab1a1206546f28091034e360c75393710e121bc475f92f10351015682c8298801f010470480131b660b9c0208e0902aa3a9c02a80131b6605344198c4f0346063c6848de50122003c26384e11d96439c240812d0e222bec4ef80af1a8a0f94596400f808238240d18d09031e3794048815502ce05c439084730de23acc1f992f126163afc6a2800f0f2901560208e09002636cc0a683cf07960f4c1e28ebf1d663b3475b83ed049a1b4c6c181a300aa3422062c93d102502c60208e0902ce022c11c80131b660524753807d85521ac2020c0410e763b2403e8de50336360c0208ebf106614ac76584d30b1e1462020c07d1bca0314020819b1b0602c468480e30f720ca439240c5906601f46f280c5013e3512062c0b11a1201f46f281e31d8a20cc30e808f018a36cc0e8810f22523b2c75b84250b2d03160588d09011e078c762807d1bca01040cd8d8309be10bc0718c4d189211bc8cb928d12fa3acc38185c307d641dc06291730a063f543d9404183c63b141e780b11a12038c03e8de5106618746278ec90a4a3b2c0e883e51b66351402080b11a12023c071861d032e3ee405741979d9202c468481e31d8a0fcc1f840b1906645dc0cf8ec9016201f46f281971b06078c76281d11b66351406e861d25ad067e0cf807d906612440f18ec50d3a3b2439d83cf03c63b14320816b0d3a11cc759846d1d9201f46a280971066149439d8ecb0d5a4dfc6d990e701861c8428c86f11efa4b2490f8d088d5b1a7476485251d96078c762864108e63acc03e8d45012e18742408495092636cc75b8109025a1c7c1bb83ad0e22138486e469d83c63b14238864080fb19040f18ec508e201f40f18ec51066313c33bc3cf07c9190657e8d828b1f078c7628481092a4a346d941e383c6163c0d986408b1f360c2978ec90342379495d858f1a12038c30e92d08b1f06d4320449181c6037434e8d0887ff438c94f43f188e63aca1e6c71d259d0f1e2408a7e874b052c8b34341878e0ffc2ab83a485cf360c5a792e0835311bc75940b18a4a3b2a03ec73b1d91010696b8d82801f003c684823903461a1c6c1400f8472004c6d980ab21b6003c6f281950326063c7648d830d621c2416786f10e620c4c73c824f1c9e010414f8fa31392139c058400f81fe003c86d81a9002636cc0a682e71b06462c381870f00fa3ac2173c4730cf906a60558239010a02240098db304ae24dc7278e79062606a46f280910036360c23a81a5079a3b2414f919109ce2722007ceb305ce07a47598ecd0772004c6d9814d0682003c7644341811203fc00a400f84720224627800f01b61ab2173c0ab0472021404480ff002636cc12b89371c9e39e418981a91bca024400d8d83034e) (ReplayFast.packedGroup 6 0x1040e8818f093e0c347808d8b1dee012c1d881911a22113c0ca8d4b01b62d2c07f806f0472093402883d11e111036768824509a6395a1ddc6ef0ee212b21bcc1b10a5e3c12077c3bb06f2462477d40eb829a3b4204cc09901de034c8cc80eb2436110a075c0ef27f9036607480dd1d56352c20680dd1a9602640748eab01d63bec06c8c7f07fa102c24144d39da208fc1268e8724663c22268c04b099b43dc77b44cb98fe039c06d8efb1a9612fe0e683e4897b069c782437987620edc77b83791de512c6389918a895b0ddc1d68384894f09ec90a44a583662bda241c2bf01a50e6e94f91b9090e0e6a18dc2590151022e128808a83870c6418d80c68083070c02044078a32136c2d08e550a3d081e2418443218a101c10344a18bbe141c2154411882218dc266449184c61d1a1c9c50709ce010c31190f4865b16dc2878653003a3fcc3fc87770522092c1eb85d70f1210ac06f84270726012c3c183f70fea1b6427380430c121cac259832c848f1fb43fc8247205d11f67158fc1095109f61eb85d70b6e1e0c3c487770f3e0fe4858827d05cd11762b4854e88a7159c2c043998122039c324400d808e09144d991970de61c240068398831706240c5404f809e356c2988d3288a3117418482a4889b138c347443f8cbe1b3c84090ad0af247b482685f8887b1ddc09d419f8be6067a21bd399037910a6127831c8047008c7068e0b0a4e383a0c6c6c7240d046608c908d263e10dc0c6837104a210a433e9339016a184c1169192831b197c07f818c886f10dc08c910f02be423498f834d03e24c6c1b5891d124d10de8878119060210dc5cb84b905a219f221bd015067a0d842cd443385f60852214c161048110462f0916885cb196c2be407380e60b92058c1592291004e00980b0880b004c2c24403802617ba1f8c01311190fb600985e48303004c0c042178026085a1f5c013108d086e009821a8317004c0c543cb80262e321e2c01315610ebe00984be874f004c4d5439f8026101204dc01301350e56009843e8713004c3014315802611f20b6c01302d90bd600988bc822f004c08b42ad80260ab2170c01316450b4e00988c085a3004c445426580261042120c0130f1908ee0098716846b004c1694215802615ea0fec01310a10786009884883b3004c42240c58026136205ac013105902a60098ffe814f004c410408f80260bd2045c013102d01d6009880880e7004c403407180262012029c0130fd100c6009803080a3004c045404f8a5e14b4698404d92423ae201bc9211d79008e30a86171dc1007e70382351c0100762ea8b32803322bc0a5858d0e51004e365801f07e200dc559801d00260064414401d87e2227200cc1e9003e0fc436586a70a2e4e22009c07308a2007c3298019085e138c028910109661e043d78537003a13d400f817f09c60064011842f009a113436780130b2e2a9404787d3274e176c478401d89c60064217801f08a2194c88087af0a6e014425984af02fe008c029804d009e007436780710f462a946ab84871a5501ce1f88ab30032008c365801f0d4e013402789231252247c40d904709c607a43d1816b289101c62828ac51191018e2d9944e80a3271429a40439f0e1aa201bc5050a02247a011c07100a601d429c844a80433a1c1898ed0803f22c400c807100ea4254225401d80a6013c0534019803200dc00f801d0042008c4118043294100de01b81d9009a004c0298437074e010c22983150189010e0ec83a7086e0134009805303d234dc2fe814b03ca1c8c83b870f08a60c5416892b6806f076401b804d0026013c48d88190baa07840f488d9280a05ac021893d1175010e1aa87dd1b86387c132814b0b2d00de00c81d900a217ac01b804300c61ae495c890910d622ec10a8e8e80c7243c01b80630152014c027881911fa07a45cc8da480c7145440c404383b2006401b8053009a114c0094037808600dc32c824103c217ac40f88191026085421b4043806e0e540fe8905071100de7c985eb009e01cc01b88e310f60d4c05a88cc806f00dc7c98043101a1964435912f09f617ac43b93c9262a21bc0318872808700dc11d8353018a3e4c01b823b04c60d4c2ec85b5279217ac02780730cb24c5417083af078a14f41cf80b500850f162f5804f00e602d446343af8bd6013c03980b511850e7e33f84e313a50b862f5804f00e602d445f423b8bd6115489784fb11b2205428993c911ba018c46d4037806e2acc47340379f2617ac02780730d8221f41a980b511a100660ec82e1003200dc849866508060e7c021c8bb10d60d4c46c4037923600dc1f5886a806f0d5c40c81e111b100660ec8f1705c217cc0298f11075e013400980e100a23a3c0278dc30086008c03a8e891cb600dc11d80191e160e3c1f487910852053c6c784731e3900660288e8f0476014c78883af009a004c070804f1b860ddc1e28d8f0796006421e43cb87da0fbc79081b11a290f161d780e108510b860ec8437009a004c029845305720b841f5843310f90e9e026801300a6013c1d342e183b20b821d3c5911b910b8621b804d0026014c22982b90cc213ec1d383eb10de20341e581e903c221cc9f9940510ca0f6c228883702d613443d587a90fe21fbc17043a7a65610dc026801300a6114c15c83eb074e0f2c0f481e127e60f14442900d106d)) (q (ReplayFast.packedGroup 6 0x1940d381a31e0a34441f98423247e152203bc06b1de6019423884b71e0a01dc2498ef7031e068c6f58d1101220fcc26583bb259101de032806d1e0e11c4782806b1de6120403280151b7a068c68883f30122042426392a680d711cc03280e7002a01ac7838f01090201946de818f1bd6191c25e406b80ce3444780848100ca01ac03683c900ca00546de814f18fe042404884230e221c5457d86fd00ee069c1f28f051a96277ca25407780ca058c0e68d4b1de2036c8b992b705663a1c75580fd04a2237c1e083c91dee4ad477d406f831e0192036c18f1bd501ae03281a71695019e0d1806580ce019470b806b1e0211cc2388ef31e0a14c477d80fb00da0ee41d68f090cde3bda036c06b1e0205940338e1708e23c142988efb01f60f3c028823908e63bcc01c806501b200546de814b008e01b43b5806f07d212b41c28ef706ea4b02037c06b1e02385c2388f050a623bec1e7921f00cd00d601a8ef680d7019c1bc8e1680cf00546de8e1702963444071806b08e211d47808ef3076e42e40378deb02120264033807707fe3bda03bc00f26be01dc125823d1e12155c7434077802a01dc6de4067813201ac23890b91e0211d477983b71c2e344407180151b7a052c023810100ce121c77b83c321760e842228f0906ea3b441f4824d03e9019e688806f1bd6019c70b40999a2201bc6f58e17002a36f4071814b078d01be0cd806b9c2e3c14035852f1e0101ae03284731de6385c78285311df634441f981bd1c2e038c00a8dbd02964d545178d4a80cf038c00a8b531b7901960378e16806b0c3400a8dbd08e63bcc1dc8f091f5e008200ac0151c2e0194783852b0a523bec78080350cbe03747684035802a385c0328f070a4a3c142948f010a563bec1e7806702c211c46c5815108de00d406c8c7f14ca050c2318deb005a01ac95d92bf1e123b44384869f1ded019e00a8e1700ce3c0403285291e0d019e00a8e1700ca3c1c033852b1df5019e00a8e17017e026403340bf802a385c0328f0702a2362c23880ee80cf03dc24b8ef70096120405f80151c2e019478385251e0a11c42378d8b1de600d4097877b0ef2019c36b40f7892e3bdc00a8e1700ca3c1c1d68ef308de03be2928f0481b3038c06c8d1081bb0c340b080151c2e08d4076800e817f02fc07780151c2e019478385250a523c14780846901ba4ae432f89cd02fa085a05fc0ef017e005470b80651e0e14ac29285291df63c1478083cf166e4ab40db40ef802a385c0328f0701de14a478040ef81de01947838c7f092e3bdc20e84251df619dc6a540ef827a037605f8d8b002a385c0328f070a5614942948efb1e0a3c041e78b3701de34446a581cf16de1d5c6f5409998fe03a407180dd1d5634446a58099220e0ff420582be817f005470b806500df3c1c29285291e0a11c4780401580ca3c1c0378f01002a149c77d401580de3c040328f0701ee069c03280ff017e01bc4e780151e023c1c07bc5211e09039e0d18d10817f07a48ac8b9700ca3c1c95c943d121901be0af806f092e126405f80e7079e03fc4208ef106d63bdc11d892724263b447848e87061e2502073c0bf008237ac03784971dee12040328f071df6039c0e48d4b0e023bcc291810281cf01940378497017e010483d81111e0e3bdc77d841d1de2198c19e8971132a0d544bd40bf80de0194783813d017e064495c81ab02ea2a8205fc0bf1b160c3407b8deb01ce3bec1e788411da2006c72b825506d5039e07b8deb1a22024403784971dee12040328f07083a039c779812f0dea4bc2073c0e7020711bc78240f781ce065478240e79a2202fc03780651e0e137c0df80e70aca485c2918efa81cf137c037813d092e3bdc0328f07089e148c6a58efb084a45f41e783e9133e1a8c99b40bf80de04f424b8ef709020194783818f034e4ae4a1e902108e63c14310899f254a3bca037c15f00ca3c1c5cb806f0282050c0e492b91a9602fc6c58473034e3bcc78280e71a224c0c96f84251df6273477b83cf0b81039e0378065172e057c0a08143039202fc0d18d8a817f352c6f58107017e4ae46f589cd04364b3477b80f7012e3c1c9e380e70f8a1c8477d86fd260902fe6f581071a96025c95c8f071a22079c83e89cd02e24f1c10d87210f8a4b3437e866125b501be0328f07004a042c6c5806f03d24bd4688802d1a9602fc96d8425091102fe37d80bf1da103be0328f07084a461c77b406f8226019478381e900dd039e0b884c703563c1205fc707020649ba037cb97223a4ae40d584d7121901961b681cb00ca125494c86b3005604443dd851e80cb01bc1b6815f0396126c63f80ef00ca344406d80e701ca352c77d8eab216e0b0c10384db143e1472032c36d03963b4403780ef0356068c6f58d8b020e019475580bf130a395a032cd8b00ae01944858d4b038e4bd2077cf0106da0f4468881a300de37ac6c581071da2056c0778ef700960ec43728249048a3aac05f8e5681df01bc6f5810706da03dc768815b02be4bfc077830b0dca08e412687ff1e110f467688f0102b601bc6f5836d02be072c1e88ef7093e03bc98984f7005a040c6c591891df612c41f78ef309a2103437243d19da23c040ad83b10066012c2068fc30e1201bc6f5836d0396462c6c5937f09023c041d8804b00663b440ad914880df3b441b6815f172e) (ReplayFast.packedGroup 6 0x258c00b9110808309ec4b680db1dae3c846f781a70356363c68a937127be1c24378805e8077057c1b3836100de003404582e905e60bdc04780fd02be01045cb8fb3032203840ca818f01ce00ec0ca818f005e09a40fb8aab1d5216544bf84b71652365c7718b05059d039e0af819503223ecc5cb80e703ee2aac9ce845f0b2a13540e880db0701039e07e81950322063c01dc231073a12dc7de847f00760c6c2ae40e1832a063c18f864b115103764b680db92b60d5c4a6408b86ce0d8400a807d017601be0af836101fa483c0f4806f27c64c6c9658301172e3ecc18f8251124e4f742ba823080ef37ec6cf8eed003639b2033c457096e0e7450b406592763c8a006c077001a0c341b0836703d2063c8938067241e4094117806480cf0d9c86d836703d20d8400a806b061a07a41b38361002a00348938065011609440d1818f034e058c06c8b7723ba019c790408b85ee02ea03bc00d06c20d9c82c81e9034e063c350914f00ed019e9ce806725d213c203bc30d001a449c1b08367002a01947ca806b85d202ea032c1870ad900360f48077061a0d841b3806500d6483c03780151dae1ad46e1856d057a08bc160808b067e355472d81911a2a1ef406d800c80df0104037406b86ce0d8400a806b05d2026655980ba80fb0d9c86d406b80ca0d9c76b807702a60194186836700d647741178e5b00560914889807d1b8501ae0a9830d1d1e01ac11f80411bde0aa49b84065861a0d8407e836700ca026406e801501c2010488980250222033c19e8e811bd2352419882b913f103861b3836100ca026406e80e081871964061887881c32b946dc40d9861a036206ec30d045e3e54907905901b32d641c3409986c20d9c00a80650131030e11d867481330ba41b0836701321a9c061894b241e40949b181911ca60a14686409986ce0d84174896d06761b0405d406586c20d9c188809905d2019406c80dd241e40949b18191129636a41428cf481bb0d9c04c806505d2436c05d40d9861a01048ac90252192030e4ad835512d902661878311061a0d841b38099241e240c117896d229a01046d7409992b60d4c4a6407780ee02641b3830f1b0d01de03b83671afd01de1b380771b1d02fe08881fe80ef0d9c1b08015061a01dc0208d7706620af419f81e912b502661b38d8e81174774174921480ef0d9c6c783671ae60d9c5b04039897600e2035c06b1b8501be19e8309222501b6321864b0c7a115c224832080d70c4c747406586c20d9c00a401789ea02f40328017065e01ac17987a10302022403080250fb210da00bc06b065e13d405e806500ce17340cb80170f42023c05a8241071a172c20c83e1086e0d9c3a04017817a173427a85ad04da0a2c20c8437002e0e22035c32f09ea02f403280670b9a448456382f70882074c1ca80d50b5606041c48257049e04940c681bf0a3a2a8418a800b0852240447a894e80cf02f414f882527860f240474065824e07bc9ac4061817a0fb202ac2c11fb900e674584bb1b7e0c4c769403587a624da010c109062205349718176802b00546de80211b1604140a4811b0e061c3c76881771de10086032806d002a36f40848039006a0084779403580d600546de84731e024a7c266402180ca068c68880910066069c7828039002a36f408480551df603fc0358163008e0fcc01086ef0dd61c6c0b884c71e0e018478083cf00a2132c07582390e5a04ac01a86e280c3015477d8065034634440d38f0507e603fc0358163002a36f4023814f253e0edc77b83c300a2132c33d402187e6015477d806b00ca00546de92c9261601840728d4b025604b475580211e02121494f81cd05263bda010c0551df6019400a8dbd079e022c010403980aa3bec032871115f61c7401c8f01079e11cc2388ef31e0a068c688809100ee4b2201cc065097a1c4438e80151b7a053c0338d4b00de3bcc1db87190ede015477d803907863bdc24384b480731c4438e80151b7a053c0338d4b00de3bcc1db80390e2a019402a8efb01fe058c0238051013208e47e140998e3a01940738077802a36f40848091099605c42638f0680df00546de810900aa3bec0328c7f0792068c688809100de3c140b884c7097e3c1a037c0551df60f2403280ff2335019e032806701b6039a033c097002a36f40a787150dfa1c44084806500aa3bec07f8163008e4a0c15580671d5602d478491511cae095402883c907863bcc77b803906ee0e6c58f86d10a963a1c0f9823080cf00546de814f0dfa019402a8efb01fe058c9a18e870d4a3c241df824b064a039a02ac065034e02646a580e100de37ac00a8dbd1e0a015478384c70842070202acf050132352c070806f1bd6025c03b80151b7a11cc779805500ce344496491790185015603280991a96131402a91e301cd015603b80991a9601ac20f851700aa3bda04cc077002a36f40378deb021210bc03281a71e0a02640e681a308e63444779841301224bc4375871b02e2131435084f081333c1400a8dbd00de37ac08480651e0e131c0d183991a2101de03281a7085e2d2a035c065031e01dc780806b1e0e019429084bc80d700546de8deb021201dc0358ef30902019404c8ef7017e068c68880911e0a3c0400a8dbd08461c445a58afb0786132c96440bf834e019204ccdeb002a01dc0358ef306ee36f40848f010902)))) (q (q (q (ReplayFast.packedGroup 6 0x519c15b4285850a254207cc3b901f10a3601380a3051a082a148c567052106ee2ac90cc831718cc3178f6881cf062c014920f031205ec07381bb067e4e4c5548473073d003e1b2800e85eb0d340c542f389ea019a175c63304f90aa60538370801f003400741858c9e2932062c18508be031426a80e3044e09bc2d084aa825f05f409742778a02138c19c41a78a72196c25c8a9f259904460a08145022226e41108838834b0c1c812833f067a168c13b83090602199a0d1c1f1034503f607e833e8347069c0f4818f03461b14897846d080d068e0d2806d0346069c23986cf0552104c579844a855319c436781e90346063c0d381a5001a4aa4236840709ae24341548ee91ea23cfc7818df91a4a3b1c2fa85c482c727ac271816285a7147ca1e42d18a26144404d428b851617ea161c9bb03a605d40b487cd02e5044e559811281172acc04542bf9566150a016cab300590af655985ce85732acc5b842b3956627da070cab301c10ac655987ea85372acc14d42af95662bd2156cab3160d0aa655984f0852f2acc4c9429595665322149cab3144d0a2e5598ad6850f2acc57f4279956642aa13acab3104d095e5598912849b2acc4a142499566244211ecab3152508ee5598a9c846b2acc54d4231956628aa10dcab31461085e5598a02842b2acc4cc420795662ab20ffcab314d107f6559895483ef2acc4bb41f595662ad20f9cab3157507be5598a8883db2acc54c41e7956626a20f0cab31441074e55989f483a32acc57441cd956629020e5cab315190706559896a83632acc538419b956629ea0cbcab3139106365598ad0830f2acc4c541799566297a0bbcab3136d05d655989e682e72acc4f141719566275a0b4cab313e1058e55989f282bf2acc560415b81ca421a0a9c68b08ca2a7a0a8c49d1bad053e271940b0fda1ddc3c485b509fe10d47e68f890c661cca0a5cd2716c635b2026cab3135900de270843c803f007c01b85290099011e0258047091d04260b0810881ef3a0c07b8d4f084a3c320a3c4310bbe0e4a097c4ed076a0c1418182f4825b05f4975412b827a246208dc35526d63dd43da40fb8b6e03ea084d11d0cbe11aa046c179019a0232083c50d023503fe2da86930fde1b6c3f68777086a140c17394510ba214dc075c24b077e12cca1640e38c960c0c08a81e080cf02f41a781bd037e00340928066815f023c9c9409782f24e7a00bc0ff002d00e607585510072281a048cf15012e024471881af1a36038c0d98df5066e04ac6e68acb1dc1024604b8e311e2a37d46608ef906622acc0838d1b01c602444538dcd224e04ac18693e31e7626040ac8fb70e461c9438d86e915f605cc1ad835d050e499c05783d9157227ba083cdf51c623be478a8331012e06c419b812b1b9a04240a58ee115960c4459d860f055649a204bcdf51e2a04b477c83311b2a06dc083812f0e3605bc04b91771abd04be6fa8e311b2a0544381918a825b37d47188d9502a204b40da8d1b01c60c8a096cdf51c6236540dd8f4506c62cf457e412b998e042c893937f225250f422b847108e61d9c79f8ab309e2104c05b82e0824304240bb4037806e381a08dc6830ff2411a08bc59f2821044e55d84ff155904160768ee8820738ac04d40ff932234f41578d4281ab03542828a2481fb16b413b82750559037e10a861e816316d41ed85d709fe2d1c21a82e728c210ac21385350a6e092c06f83b3016103ee1ec84e108720fd409d40f98a8a15c207bc421083a3532077c30327d503ae1d1829681cf05ec0de40e195aa2c2456e40db814e0da206aca2d09fa28a2052c1370061013e02780a4818716f45bd404186aa0bfc32a853e80431b3c01080410bd20a5400893f905a203e430f867d03da52c43ca4021804210fa020d08124360a5416982ea80431b3c0088832802f3a3475782b11aa5005632789648023425400682fb05ee0bc43678ab3002a005c010801107d2010428f806d01aa06d40d984ef0116243470e8d531b1a1efc68940418022171c0108017001a1b3c17890810082068427780c30cfa180428b837b03b9030e178800d0022010401081a109de005c17d80150a2e18e2008c6cf05f60be40088433007619f205dc04b00923a52045c06d069a03644658387005a253c4ee896e805b27945194011810e022c00b800d0d9e0bec00a82f905ee0bc4840803b12ae19f44ed8169071e4b0c014802d005e004413c9385028d022e36782fb05f200ec33e8127086501f634287ca80cf02f4033407787ba4762037c68d08a101b61b5800d06d901ae275840e80cf13d41c4405f8d16045a020c0170082145c276802080831b3c00682fb05f20bc417b803b06e6090a010c2fb05f2008401dc4c109860142010c6cf05f619f410a9327024e11e200bc6cf21590056367865f0809003600683670185003600b8041024207a407e81ef00a201b4006818f032a22a2006c1e9008201b41b390db002e048407e81ef00a20d8401d831d002a003402f8fbd017600845718fab0f8e019c27681fc80cf146c48684f100ee069c7a940218cd2019c190851f07d624346eb8eed1cda37ec79182450041017e1b390db06c2005c0208121007607a40358014808307a400689588077483c98d8b50802f07a404582e900760d9c03e806f001a01041b0806f12b625ac27384e312ba) (ReplayFast.packedGroup 6 0xac0078033069a0bc417b88f31e46022c06c803502c200e201acdd7007e1272019c19903422bdc95688f30779003e015800b11e600cc015800b001e0d8c006804d255a00d2026c36326fe367c776830d1bf6006c1a78e6d242a047c41c40338056002c0078363001a44740a2810d0485003e015800b06c6003416a8345001e23cc03281f712ea25e44b980330b6a194c5af801c806707dc4bc888712e5003e1b1800d0056002c00788f31c81003e1b19279001a0d8c007800d06c600ac019803f11ee0c74128830d00160d3c0da82a3154e0794391870f009a040495482fd07d24d9c155890d029501364c78619074a14ac6eb403f863a09442528165036601ba019c199061a0d8c006802b001600d40d086c3006624340a84033820213a4954402b801a00ac01982f1279900ce019800d0056076c0ef8363034226fc3614033801a00ac0ed8363006900ae0058363001a00ac019803583422bda019ca6500660684361403382c202d43e0402b80160d8c00681dd00560584121810d05e21814306907f06f500ae00681dd001600d40a1802b004a1d9400681dd00160d8c01f8089075601bc0da80531d420124019403f81e60d8c0068094806b00340ee804d01e6002c1b18035005e009c181803f0546032418f80710c7a137404780958552034a047c00d03ba002c01f82a306c602241d5806f036a0ea447080bb006500fe174803f011d01c62d68303004e00bc0ee82a3019208047ad8255017623ec03783ab036a00cc029d43d11c100ce7768e411d42349c0ab823f006500d600681dd009a0d8c02985990b521684216803480a700340ee80f306c6014c493803480a700340ee800b06c602241d5803f0582033402988e11dda3904750806f02ae012411f81b51a4e00ce0199442809b03cc00582f101a600940a18039a87a0bdc005908305f20d8c006830d00720134122806f036623841678d9e80df2bdc12086c2809b2384736403991c23bb201ac8390cbe0c241a84017826a076a007d22f0d85002e1b190ac800307a40a9800103260b4c0d1851f03d224341b2800f1b3e1b74776400182a607a428f81670982002c03686cf03e24aa427a80510472054c0f481a3001a2c444868017021200046c48ecf1b760c1456d91c3232d00060f48153034613040b381f100a2002c36792a909ea2c4448683e9047200340008d851b1a36046b8814906220cac3a987550e1e2bec01a8cf1032204846ba400183d2054c0d184c102ce07c4028800b0d9e4aa427a8b11121a0fa43388239001a1a1c76a8db71d463bac8cb87030e121c6c3788773006a342c0c892251bce3b642d383b9000100d607280b2802f31145c186dd18cd002e0f8816702a607a40d1800d01be002c0ca81ad035613b427a8519121a061a005c167001a07c426080df00a2054c0f481a303fa2c44486804d00161d34164801706ca0d340a0401783e2059c2608051009a003400582c9049e00d40d181230c221d340f491590f3603dc0a981fd1622243406f823900da509c038866d12ea0c1404c806f2092060c0c882e1002d002e02680f703d2054c0d184c102ce07c402881fd1622243400680df0472002c01a824f00720d94038809501e2042204ac1e902a6068c260816703e20144588890d0472003404a819108c2079c14f8162812b02543438d8d1b02254c69440959daa351c751869b1bcd01c650e8687167100e63e0814c802f11840f3829f0579002e02680f703d2054c0d184c102ce07c402881fd162224340068017012a002c336867106ca096c078803900e206fc0f381150566018410740718982054c0fe81e90346059c0f88051162224340268095001619b4338800d01ee005c0788039082e43dc2b180df0be2096c04e828f03f500e618e82a5059a116c03883a10ac600e415980b70825025608491590c8a20e2005c31d001501360f48153034613040b381f100a207f4588890d0222013406781c524d2071c0dc834f08ce022c791404d83d213040f8816700a204440a981a303fa2c44486800d01be1ff4a3e9177209206e4791804d0129050601a86cd043903de0f4802725ea00340f881e902a613040b3805101be07f40d18b1100560504200890d042a00d410f861101ee01b4366834d043b025479140f786ca03da10ac1f102ce1304028800d043a07a40158141080200bc0a981a303fa2c44486800b06ca0e8407bd20f01ed002e0f4800d00da0d3c045800a81ef257c02680f683fb07a40a9851e83cf349478f8ec71dd237446cd8acd1e05061e2ff85ae82a71a240f481a322621b1432c89330a320d2403689870806064c153815309da3d8c8f28416829b1f7c11b40df8d9e037a07bc6610d9e025407b4149829a05246c240ff85ce257a026c95f0be6147c21a804d042a266c33f85b511ca402c4cb84e914aa110c2738cc104fa091a026c95f01fe1894313818709d201344b68435065a2572026c503086a175c0264187838203fc4af864f030e3fcc4d341878b6a1fd417d899c81ff257c07f81c109e6258a07fc95f0a0610d42eb85f309d2110c6628cc101fe01360268187158a16dc1eb841b0ff21e7c0f387890eee3e2421385f703fa0e444f440ff89d20c2c193882f105603fa185c4e712b90c264ed83d313190c166dd8ecf06223bba180c4e705590bee27190010db2)) (q (ReplayFast.packedGroup 6 0xbe171874f01f100a670387ff078238fc5a08e2305c61d243d6856f01f2152c7cb8dfc8037002c065800f05820aac00381c900ae0164025830d026604f4110822d0036389c7038e0f0ffe4d7c5a090788037001c007800b058208b4110813d0266032c155801b0ffe4d7c186805700b2016c0f287290e9600a45788ea28053015c02d82e3005e287200dc01b000e003c00582c1044e04dc18682c70556073c0258cb11be23c3c75a809d00e648540328089035e245200dc00f00160b04155805900b6012c00d8d191d6a0b7c013c27b0502485472e401b800e073c005830d001e006c116813d055643dc9af80291bce009c6854029861a015c02d8af0804f000c02b80590092012c7db87230e4a1c6c3748afb0dda0d7c2bf80ad0aa6170c5a18907200a093200dc05700b600a2005c0070036073c8838027001e020443191dd0006015c02c81e50e4a2bec0058cf71bda3774056805305020c1c3b28de28017015c02c81e50e4a2bec391871b000a000c0b7832f00a6344c72c828511463bbc0058eae8037009c8838007039e003c02c804b027a006c94a8895250a37c468c8e5d1d6a3edc55188a280532bc476a401b861a009c883805900b6012c00d8edb1a3240dc7db401b800e04f400780270036020c1d0837f000e0c64186805700b646745788c668037001c0e4800f00520da41a7822502660c340e7885300a20f0c19b92150366006a017c30d01d900a609e8341044a03cc4298fc6804f441c00381c9039e003c02b804b1c4e376467d802f04a203cc44f80d310a638fc7078029004e38dc3b2830d026604f49a983c125f21d547118e3115f60fbc977402f800e003c0e4804b1c4e38748838cfb039e381c01786f723ba218c6fe805305023e0c41a885906b226ea017c0070392003c0258e271c3a441c67d8bf300ae016402e805b027a0da470790f7252a0d3c711822510c608ac1a6802f13f221b44348883106a3fcc2ef87f907ce128a017ce07005e2164140820b1bf900be703835710860a0490a8dfc801f001c007802f0392455a045c1cf21c100be0248dff001e012c7498007005e43143e48e97092e022a017c049001e441c682804b1d26001c02b8059039e3784746806503ca0cbc3928afb0afe0fa4017813d00a6218c44b8fc11d2e1c34748402f8092003c8838d0500963a4c00190f71d224bc474b826b2679003e02580491d26025487b8007011e3a340e48dff039e378403283311d0a002c73a802f001e461c3348298805f0124155808f000e073c6f08e8d039237fc03283311d0a015c02c81e50e521d2c73e8095069e1c94382804b1d26016c16f82e3013e4bdc01780a129123912050c28126e234140d78d7c813f3a7c2fa8e9728364d7a04ac007011e04d40e4809f014e025204fc049000e012c74984971d3637fc1e1809e812b023c0038049039e3784155805b1cea0254165826f04ce028468294e90502083c72240a18092012c749808f000e125c74d8e8d039237fc0e78de100ca14bc1988e9d036a3a1204ac0491cea001c047804b1d26125c74d81c91bfe073c6f080cb055617a42d28e91012a341404e852f1d3a102404fc5331d2d027602c805b233209ec16f409580960124749800300b23edc3928afb0afe4bc41f48fb11d2d023e02580491d2645dc682808f25ea00a405080a3001a164c73a82cb205a47242d2855526463a4420a8e9f1d2e17d414e408f811e01246ff8e8d22ee3414002805700b202546f0806504ea079419887230e4a3a1438d8afb0dda15fc2728e9d25a606cc6be4095809245dc68282ab000e000c02d90d70ce6436403f8e75208645143a380c505060684742408f809237fc0258e93000e0cbc0328de1021e027c8948e97011714cc74d401b800a015c00d8d75283e376200dc0230116006c7328dfd0a66398a045c05700b62bc46bc40899be23b6c6c9801b1cb901e6024804b105e154c40e4071800e03c4199406580ae01641e68fb480a7217c02988b306ae234a029c85f06b20d4c474404d80ae016402e8cfb1c0e1cbc6fe403980960ec481c8536806b07a4367801106dd00ce36a869280570044019802b001613ec1b182d5006a00e42ea834f009a014c25c867d13b6159c7f28b2b00f21f547b386a90caa0732029c363001600ac019803500720d3c026834d068a13ec16a851715220abc029856700ca0074037c439086a0632032c6310caa194c14381f503f20a4a029c5d500f21f547b386a90ca606c2026c4fb05aa0d142da90ad009a522c311902f003a1fe43fa8777200201e42b3898900a6443454b4053a14e13ec2268a74809b16d42ea84fb05aa1fb43f287771ece01e42fd8abf0ace2624026843914a901368868516807307bc1b18033006a013408c800b09f60d141a78a4f138e277450082ef00722a1432885db1ef204bc15c404d869a002c27d8345069e28fc527803f8236271a01cc65f23420d0c85483c4806b00fc01581cb005600e416a80350fae0b9c535403f80562a2a01cc5b50b720d3c0e940358db200ac1a290a7150500ce0e080330b6a16ec4d2403383820b541a280150d2a1fb44af877705ce25a2015c01106c60d3c82c90c1123a4104499400f8c7a52d423d400b86c644bc1b1800d001600ac019800f15ee06cc0da860b11e639046fd8b571b3d003e00683630016) (ReplayFast.packedGroup 6 0x12c0e5835903990026907800700e200a40068f83067a004c201804b067e168c31f868d00ee0b54117805d00b6002499c8b1304b2039c0eb81dd001e118c0db849f08ea005a004c55f00120d6451d864f147201a451e40098bb22a0c3278a7d00122a1a03bc02906d101ce231805d06d101c69b2801280d3194413b4067824e02a202bc42f22222baa02ac4350bae1e243bb90fe809b16d427182fb09fe10d4a29402983d2004a006c17b002500060008007005100061a784f5017a00341c5806704d209b40004029869e13d405e893f024e049401784c1071a040a011c1db0025006e37c89fa8027001c009896c802b12e413f40138036004c20189628027006c00a894d0bc2004c1a281c10d4e138c280802316ea4c7c80c894b02d6133a011c1c109c601a43fa86d928e6259200dc015129a0704353895b0562037400d896309c614043b484110046257200dc1c10026005435380dd0562256c4a683450052006c273895d0302067c02b402984c617840e0867f0c46189c3158691279e1fe43fa879f0ebe0f540d490108037006c01081c128161f947b3942f12bd006e0e089590dfe442c4ae805100a9005600981c10036256c04c83472242257400a81e312bd005600a81c08037004c1a281c1204a05ac825896309c6140435b801a8027070402689650b76193c85387ed0fca1ddc7b3802912b61d744ac80210baa2b144b0801312ce0d2c4af4029809a01c401481c080e3412c4b1404d929a01344b281c10b6a00f44ad864f214e15043f689590eee4c7c4a582d701fd01360e0802112b2404c3fa86d9214e259200dc04d003500d601a801a8023004400d406d834e006a035c23300350086010801a80cb17cc13840618be60f7a02ec5f3119d016e2f9891c80b317cc4984057958e006a02ac84f0035014e2b9801a80a31b3c00d4001832a063c3738001079501361a686cf00d9012e025834d0069012e7fc834d0806001c00d804d140a05ec19f825d034a006c7c1804b02ee08c410d85b9020e0782025c9ff0036012c13b89fc80971954328804a809b03544fe8a05042e27fc2718339064e1954504404b9ff205ec0d28a0c809313fc17d9022807f038c0b6403b863202fa018c45b00ed008e0b582f2803725a400d946d0045006e011801b097238ac01d84df006100ee01d81ee8037008c0f7801b007716ec540401b89723dac2b38383003607bc01d84e30a8e2c2a01dc4b91ed6159c1c1801b03de138c805854715d900c600d81ef15164014533402f869e0182014c7e112bd008e0038a8b003607bc27180231eda29ba011c1ef0c9e2a0200dc01b080629e200dc96914f205f400d8007005250f427d8a4f151600fc011402983d229e41a7802782fa4f2c276943d25d60b44a1d81bd012e16642d683e30986130409280b9015e0a8401882090075006e53c81ef068a006c0f4800702fa4f2c0be81ef15162974276943d14ce0b4425781468047008c53c4025869a0992011c969025e28fa00fc4fb2355006e5278347138d001e3628006802f05ec0c480fc801f17cc3bf400b83d20012004c4e322d9001e856887902a60016036802b06e1000e00780070012000c06b90c522ae022c04883190f920014025853300e2389a001c003001e4e5c116800900f1000e0048007224e003c00280570006444c09f8087010a01fc9ae80d100a2002c00b83e500a62e0a00bc5330121002e00782c70556002402a917717ee0a3402640038012001c00782ab000a12bc02a91770006009408780d125ea03d4048801f0a66008c67d804d094e1e1a002c009001e001c0258017061a0c64005801b000a125c14c87390f9100160258d931db6001402d91c48037042c0e191291961002e003800f002e0c64004804b1e5e006c005937e8037005c773830d000a016c8e28d98802f003c004805522ee001c001805b0096035c1558017230e3b0c690801b29ba399200dc0070096016c001800f001245dc02a80d70556005c8c38ec31a42485413d8746802f3ad468c80270e8d002e24b8cd50665002602480070036005c02b805903ca002400591871b325154773400b8096364ca2a8eda8013012400780070036005c0e7804b021600246588df11e5e019492780c7065e02fa004c00702ba003c00582ab00b2005c014805b00360b7c13d921500ae079439287350092032c004805d230e00bc7328f2705020e1469083e901390126003801b002e015c02c805d00922c7424081e50e4e1e6425a4049800e01246c681cf1aea12bc014800f0016005c16382c50556016402d82df00ca09ec19892151b122d1404e81b500d50126024801680a72bf45e1405185820da2024c00500ae0164969402f9f82088c1e04029801e001c0e4800b0582006c00b81cf00ae012c75a8de3230e3b0c1b4802903660672014cafd1b01005e00381c90036012c713800f00160b0470382ab039e015c02e805b0052021c04280171f3e3ebc2a58e3f040a006c00381c9005202140258e27001e021c0e780171f3e002c1628bf707420df47d68faf05820b1c15585f316820e5c15a85cd242a0132014c0070392006c0258e27001e002c1608e0701960aac02b805d00b600a435283c31c7e014412782191bfa388c01785f315a500be02b805b005d00a670382ab0052088c129824f1f8238fc5a08dfd1c46))) (q (q (ReplayFast.packedGroup 6 0x75400e91cb00a5007604680be8033004c0f4800d002e023425c84f502720144303833723964c8a00ac03b09f10036007800d000e139c00282470a0e298a006c777002a4782003c013005a009c00c8007003a00b420181f50baa003411a806928050036006802c803b004ca12802c8033001c009802d00421a040ba8f7b27ae4fb428889bb09be005c97e81730caa141c8178cc104fa1fe2003c013005a05f40108007003216c42c185b9055e05dc0ec81730bda18d40b44019800e2b143fc87890f0600b400984030a0a194c010801d05aa00c454884ed025a005c97e83d50b4200dc00c83f7049100de0be820700aa09cc060805e803314143298021003a0b742ea8ac50ff21ddc2fb824b0fee1e4c00981e90d020984a19818b17ca32ec297848d0032122a018c013005a05cc56287f90a0a0084548812d002e16841728042800f2b143fc8505090200b4009803105ae2a44096812f002e16840b982e5000d00c656287f90eee00842ea8b2b0bf500b6002819a8043001421a81d1003710e403c8016800b004c00d85b5098a402c28084e3023a005c00284f503d20c3401280230002025414b80c51e0600ac76340058036140408e801709ea138c2da900b000a07a4262802100aa28dc1ac820d1e3e322c1a2809509f2291ca0a84b900e900862da832f00020a5c020803d140d001600d8071000a0084016850109c6047400b9121052e010451b402d803600840388a46804316d48054005803607a40028501023a005c32f80ef011a029427a80bf006201fc25c829880370084012801b0046081c21a83db03d213140fa809500ba080c3c4816b1efe128200dc1e90baa006c57782d50002005c037828b07b200da011c65f0045006e010801b0cbe06c4011c13d09720194254401b803607fc1ed8ac50fee1e4c3fc87890902131404a850b0ca607a42ea90ef0406137c0b581dd004603048838129037a40d41a2852d018e12840f0401b890200842ea801b21de138400b808d0042120400d865f01de142c32981e9098a2b1410187f702d61e4c05c8129206a12bc05f401b8cbe03bc0f484c50036005c04684f5017e0294002807f053200c2010c4c5005a09e4036805b09022b143fc802100ae0f6c0ff4057958a1fdc3c984c509020254329827903d21754877820309be05ac05c8129206a12bc46b83550399008603884c5040e05c41ed85b900ae196c010405b805a01b4262827900e2175402d823d03ea081c0b8901b097210d42dc87f90eee09fc2fb406d869e4484174801700de1aac2db83d909c202aca2d87830275016e2628279005a175402d89bb02e605d432a835520360bfc1ed84350972115c3c5807b0ff21fdc06087b70eee1d4421383910d9204a418b82131ed6114c164405b83fe131413c81cd04c216e42ea84350caa47a400e834505aa5172021c169083605ca016c217005a13142ea8681008618bc316865503da016c1ed94750ff21fd414d87890eee4004a118f89002e1e7c0008b2a808700b42ea8fe70ff61b6c3fa90010ff21ddc3c184c50d0201b413d8001002e16dc1ec827900de138407d88c5288e47841fd80430a6e0fe401f83b90c660b640ac809304ae056a036c02d0baa3f9c3fc8777165601b417381fe80e702540118c8f00e500b6004802c814b02942e4405d8a0213142ea87f900ba138c12340c78baa0d5c19a81550b0e1324a198196818b041471d40a98002005a04bc0a913f240a404b40bf89ea0142003c007058500b6003802c8137001c04d40bd800e038205dc0070ba502e60038946816f001c47040b5800e0a52059c0070ec502be0038934815b001c45640a9800e2762053c0071105028e003887e8143001c55b409f800e2b9a04ec00714e502660038a22812f001c5574095800e145a048c0071579023e0038a7c8117001c0e54089800e29aa043c007150d02160038a508107001c4e54081800e2a0a008c2d505ce004203fc3f1234219c482d40799522004a03bc013004f0d3c0f4802680db085c16b819680d710ec0f24069836227041a38a4880b7016c11d405d83e642840fa405180a20e7a02dc50d03d9015e10381f508aa044c21a865708ba057a02ac04b13f1014e27a847c80a304941e5403f88720adc27f82ea806b0f5c2eb85b50cfe50cc39b8093092100862f6805480370f5c1ec81d0802f001c00b8a60801701440058012802f004c00d8017069a00d200dc0210036004c0bc8211002e00247c094690fea1b6418080328043100c00b401b8a0250fa00bc017148a00fc009835702f2006c0298a55027a12e422b86c900ca0082029c017002604bc156801702f2221c010401b948a006c5c4403f82f2291400b8053007e295401085d50b6a51a402287f90fea1ddc36c8211137a1a4c15684b900ae0a447b5405389f600fc52a80170256004a01fca53002e197c24081790d4e05fc52b84ed054e04bc28f803e802f29140bc8a35002e295c1aa8a530bbe50bc4e887f9137a1164276801316fe50941ea85a114aa016c0298a5b0c6a21d43e6842f0ace01ac4fd405388b21a2c32d805300da19e202dc7770a0e05e42da82e71342296c32d8054802f005c2868a52802f28d452290570fea1b640bc947314b1003ea128012801b04bc009400980263fe41a6802900120044028836e8013002400380710026) (ReplayFast.packedGroup 5 0x400280b50b6a020c056808f0112138c2eb843500920f6c17d804d09fe2d6c07487850f62056416d8039084d000e00780050026000c271800989ce005c548808e800701c40008005016a16d434c87e50fe60024001816b013a48c40474003802607a400480b70002001404a81dd0182000c0418011001201c40008005016a16d434c87ef0db61fb439f82610512003421a87e70b6a1a643f687770f1200142eb8435168e0b9c215832904960efc1ed8159015e40e2008c071000a0212004c4ed002605f4004806125d1002600991ab002605f40f48009005601c40008005016a0aac2da84fb003637cc75d8e2f1e260ca4074815929c612bc0278edf03aa2b3a004c0710002001405a80290b6a002400b84e70d321fb43bb8369002200360028088801300240148369074e13d404d400995b2004c006942500e2000400280b50052159ca2e80db05aa0bbc1768577003202f405d8b5c80030004004400d824e07aa000c0a9001a44243f68783069e16d421c80010b120fe405580b301760ba409191cb27c1005600280868003005432785b50376159c000800515b2027a00ac00d22121fb43bb944705aa193c2da81bb0ad61f943f987830a76004c7c08001069e19fc002803f1f0a02ac01a8b0d01423fd40484001801a00542da86930fca1fcc03b80050002005c868808e802b193c004c0050101001e04780058baa001400380150012003400f8653158a141419387f90fee1fec31487770f261b6c02380011132005c21c869723c2511c0758534801b139c0544009802a0034002801303d2007400f850500422754012807100120d340bd93850c7e01ca010c01f158a1fe43a18005002a001c00e80130b6a292c012807100120d340bd938500960cfc51c863f04be1f3c16b85a3057629da00fc015001a0014536401d802a0cbc00282bf001a001c2ea892b14da270c32980c314e9005603c8017000e139c2ea801303d200541b482d5288e1ddc00f8246802b004c21c800709ce0d14443948f0fda1fbc3c187770db6478400f85370a6a05641df84b5160601aa006c00f001a004c0028023002a00245058a8f06b2015200ac00f0026008c0028015285e481454a4015801e005400b8007000a1fd436c860914e90056006800f0972115c27a915d08ee04e40938125071a00bc009802305ea001c00285d5057e016400a8a0b008900560038005151e01540c28870801b003400b801505da0bbc00cc3af08ae13d48ae8e2b00ce2b6200ac4b9003213ec0098071001a005c002808d001e00741648117002a29dc11480be802b084c32e855307220054254401d8032004c00680170cba)) (q (ReplayFast.packedGroup 2 0x1fbc3c487770fe61b6c0588098800f001c0098a9100121fb43bb8013000e005c21c80050b6a100c00184e70102018c29d87ef0db61f9434581e9000200548d5812d08b213b432d8a1101664bf404b84fb07aa38bc730828b28de01f429a8159026100260008005000e004c20180b50012111a001c00300e2) (ReplayFast.packedGroup 1 0xb000200140454001800e00140018001029e0222001c64f010100060028001000627fc05380a3000e138c01987ed0fca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27494 : (runProg 6 (evenMask 217) (s27494,get4 s27494 0) p27494).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3931 := (m.poolC true [38] [1, 2] 1 0 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4123 := (m.poolC true [21, 22] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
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
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6663 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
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
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h26 h48 h64 h78 h90 h92 h95 h96 h103 h106 h114 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s27494 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3931 u103 103),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z859,(R (R Z5204 u26 26) u90 90),Z859,Z859⟩,⟨Z1961,Z6350,Z1961,Z1961⟩,⟨Z2892,Z7428,Z2892,Z2892⟩⟩,⟨⟨(R u68 Z169 68),Z4250,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1088,(R (R (R Z5404 u26 26) u90 90) u114 114),Z1088,Z1088⟩,⟨Z2189,(R Z6570 u95 95),Z2189,Z2189⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7587 u64 64) u92 92),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4522 u103 103),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1274 121),Z5810,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u48 Z2404 48),(R Z6805 u64 64),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3390,(R Z7762 u64 64),Z3390,Z3390⟩⟩,⟨⟨(R u78 Z632 78),(R Z4977 u15 15),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1706,Z6158,Z1706,Z1706⟩,⟨(R u53 Z2721 53),Z7115,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4107 u15 15),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z948,(R Z5266 u103 103),Z948,Z948⟩,⟨Z1986,(R Z6414 u95 95),Z1986,Z1986⟩,⟨Z2911,Z7461,Z2911,Z2911⟩⟩,⟨⟨(R u65 Z213 65),(R (R (R Z4292 u26 26) u90 90) u114 114),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1124,Z5501,Z1124,Z1124⟩,⟨Z2235,Z6620,Z2235,Z2235⟩,⟨(R Z3207 u122 122),(R Z7631 u64 64),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R u78 Z467 78),Z4602,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R (R Z1390 u92 92) u95 95),Z5990,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R u48 Z2455 48),Z6875,(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3446,(R (R Z7793 u64 64) u95 95),Z3446,Z3446⟩⟩,⟨⟨(R u78 Z688 78),(R Z5035 u15 15),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R Z1813 u103 103),Z6218,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2744 117),Z7198,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4134,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z980 4),(R (R Z5325 u26 26) u90 90),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2072,Z6478,Z2072,Z2072⟩,⟨(R u121 Z2939 121),(R Z7487 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z281,Z4338,Z281,Z281⟩,⟨Z1161,(R Z5575 u114 114),Z1161,Z1161⟩,⟨(R u124 (R u106 Z2282 106) 124),Z6661,(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,⟨(R u96 Z3294 96),Z7678,(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨Z541,Z4695,Z541,Z541⟩,⟨Z1498,Z6046,Z1498,Z1498⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6978,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3539,(R Z7839 u64 64),Z3539,Z3539⟩⟩,⟨⟨(R u78 Z704 78),(R (R Z5079 u26 26) u90 90),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u68 Z1848 68),Z6282,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2762 53),(R Z7262 u95 95),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4196,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u53 Z1032 53),(R (R Z5362 u26 26) u90 90),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u121 Z2123 121),(R Z6516 u92 92),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3036 121),Z7553,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4407,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1205,(R (R Z5719 u103 103) u114 114),Z1205,Z1205⟩,⟨(R u48 Z2350 48),(R Z6698 u64 64),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3352,(R Z7720 u92 92),Z3352,Z3352⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4943 u15 15) u26 26) u90 90),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1646 96),Z6106,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2662,(R Z7026 u64 64),Z2662,Z2662⟩,Z3594⟩,⟨⟨(R Z757 u95 95),(R Z5143 u103 103),(R Z757 u95 95),(R Z757 u95 95)⟩,⟨(R u117 Z1907 117),Z6322,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2821 53),Z7329,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4050 u15 15),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z891,Z5213,Z891,Z891⟩,⟨Z1965,(R Z6366 u95 95),Z1965,Z1965⟩,⟨Z2898,(R Z7433 u64 64),Z2898,Z2898⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z4256 u26 26) u90 90),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1100,(R (R Z5413 u26 26) u90 90),Z1100,Z1100⟩,⟨Z2207,(R Z6586 u95 95),Z2207,Z2207⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7597 u95 95),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4536 u103 103),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),Z5837,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2412,(R Z6828 u64 64),Z2412,Z2412⟩,⟨Z3417,(R Z7768 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z637,(R Z4998 u15 15),Z637,Z637⟩,⟨(R Z1738 u42 42),Z6170,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2728 53),Z7134,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4116 u15 15),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z956,Z5284,Z956,Z956⟩,⟨Z1999,Z6434,Z1999,Z1999⟩,⟨(R u57 Z2917 57),Z7472,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z225,(R (R Z4306 u26 26) u90 90),Z225,Z225⟩,⟨Z1128,(R (R Z5536 u103 103) u114 114),Z1128,Z1128⟩,⟨Z2239,Z6632,Z2239,Z2239⟩,⟨(R Z3232 u64 64),Z7649,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z493,Z4616,Z493,Z493⟩,⟨(R (R Z1415 u26 26) u32 32),Z6006,(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨(R u48 Z2461 48),Z6898,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3472,Z7819,Z3472,Z3472⟩⟩,⟨⟨(R u78 Z692 78),(R Z5049 u15 15),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R Z1817 u103 103),(R Z6230 u64 64),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2749 117),(R Z7214 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3739⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4154,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z987 4),(R (R Z5331 u26 26) u90 90),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R (R Z2080 u103 103) u112 112),(R Z6489 u64 64),(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨(R u121 Z2943 121),(R Z7501 u92 92),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z310,Z4354,Z310,Z310⟩,⟨(R Z1176 u95 95),Z5586,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2304,Z6666,Z2304,Z2304⟩,⟨(R u124 Z3301 124),(R Z7684 u64 64),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R u4 Z548 4),Z4732,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R (R Z1521 u14 14) u26 26) u32 32),Z6062,(R (R (R Z1521 u14 14) u26 26) u32 32),(R (R (R Z1521 u14 14) u26 26) u32 32)⟩,⟨Z2582,(R (R Z6991 u64 64) u92 92),Z2582,Z2582⟩,⟨Z3547,Z7843,Z3547,Z3547⟩⟩,⟨⟨Z736,(R (R Z5086 u26 26) u90 90),Z736,Z736⟩,⟨(R u68 Z1857 68),Z6294,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2783 117),(R Z7277 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3800⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4211 u103 103),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1056 117),(R (R (R Z5371 u26 26) u90 90) u103 103),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u106 Z2163 106),(R Z6526 u92 92),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z3040 121),Z7561,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4419,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 Z1210 96),(R Z5730 u103 103),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u106 Z2379 106),(R Z6706 u64 64),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3359,(R Z7727 u92 92),Z3359,Z3359⟩⟩,⟨⟨(R Z595 u92 92),(R (R (R Z4948 u15 15) u26 26) u90 90),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u96 (R (R Z1653 u92 92) u95 95) 96),Z6118,(R u96 (R (R Z1653 u92 92) u95 95) 96),(R u96 (R (R Z1653 u92 92) u95 95) 96)⟩,⟨Z2667,Z7031,Z2667,Z2667⟩,Z3611⟩,⟨⟨(R u96 (R u78 Z787 78) 96),Z5164,(R u96 (R u78 Z787 78) 96),(R u96 (R u78 Z787 78) 96)⟩,⟨Z1924,Z6328,Z1924,Z1924⟩,⟨(R u117 Z2836 117),(R (R Z7352 u64 64) u92 92),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4060 u15 15) u26 26) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z916 u90 90) u114 114),Z5221,(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,⟨Z1971,Z6382,Z1971,Z1971⟩,⟨Z2903,Z7448,Z2903,Z2903⟩⟩,⟨⟨(R u1 Z180 1),(R (R (R Z4270 u26 26) u90 90) u103 103),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1113,Z5426,Z1113,Z1113⟩,⟨Z2219,(R Z6594 u95 95),Z2219,Z2219⟩,⟨Z3176,Z7609,Z3176,Z3176⟩⟩,⟨⟨(R u65 Z427 65),(R Z4545 u103 103),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1347,Z5962,Z1347,Z1347⟩,⟨Z2440,(R Z6847 u64 64),Z2440,Z2440⟩,⟨Z3424,(R (R Z7781 u64 64) u95 95),Z3424,Z3424⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z5008 u15 15) u103 103),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1765,Z6182,Z1765,Z1765⟩,⟨(R u53 Z2736 53),(R Z7151 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4120 u15 15),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z966,Z5305,Z966,Z966⟩,⟨(R u48 Z2032 48),(R Z6446 u64 64),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u57 Z2922 57),Z7476,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z253 u14 14),(R (R Z4312 u26 26) u90 90),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1135,Z5551,Z1135,Z1135⟩,⟨(R u48 Z2247 48),Z6644,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3237,(R (R Z7659 u64 64) u95 95),Z3237,Z3237⟩⟩,⟨⟨(R Z518 u15 15),Z4642,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1450,Z6018,Z1450,Z1450⟩,⟨(R u48 Z2469 48),Z6940,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3493,Z7827,Z3493,Z3493⟩⟩,⟨⟨(R u78 Z696 78),Z5059,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u4 Z1827 4),Z6242,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2753,Z7235,Z2753,Z2753⟩,Z3759⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4171,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1002 68),(R (R Z5339 u26 26) u90 90),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u57 Z2095 57),(R Z6494 u92 92),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3010 57),(R Z7520 u92 92),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z329 u103 103),Z4364,(R Z329 u103 103),(R Z329 u103 103)⟩,⟨(R Z1180 u95 95),(R Z5661 u103 103),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2321,Z6674,Z2321,Z2321⟩,⟨Z3319,(R (R Z7696 u64 64) u92 92),Z3319,Z3319⟩⟩,⟨⟨(R u4 Z557 4),(R Z4923 u15 15),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 (R u78 Z1542 78) 96),Z6080,(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨Z2635,(R Z7005 u95 95),Z2635,Z2635⟩,⟨Z3575,Z7849,Z3575,Z3575⟩⟩,⟨⟨Z744,Z5101,Z744,Z744⟩,⟨(R u68 Z1863 68),(R Z6306 u92 92),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2806,Z7287,Z2806,Z2806⟩,Z3808⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4222,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1064 117),(R (R Z5388 u26 26) u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u106 Z2175 106),Z6542,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u124 Z3095 124),(R Z7567 u92 92),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u68 Z365 68),Z4496,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 Z1217 96),(R Z5745 u103 103),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u78 Z2384 78),Z6745,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3376,(R (R Z7740 u64 64) u95 95),Z3376,Z3376⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4955 u15 15) u103 103),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u96 (R (R Z1657 u92 92) u95 95) 96),(R Z6136 u95 95),(R u96 (R (R Z1657 u92 92) u95 95) 96),(R u96 (R (R Z1657 u92 92) u95 95) 96)⟩,⟨(R Z2692 u60 60),Z7050,(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3635⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z5185,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1939,Z6336,Z1939,Z1939⟩,⟨(R Z2857 u103 103),Z7380,(R Z2857 u103 103),(R Z2857 u103 103)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4080 u15 15) u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z940,Z5250,Z940,Z940⟩,⟨Z1975,(R Z6398 u64 64),Z1975,Z1975⟩,⟨Z2907,(R Z7456 u95 95),Z2907,Z2907⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4281 u26 26) u90 90),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1120,(R Z5462 u103 103),Z1120,Z1120⟩,⟨Z2225,Z6608,Z2225,Z2225⟩,⟨(R Z3182 u64 64),(R Z7622 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z440,(R Z4550 u103 103),Z440,Z440⟩,⟨Z1381,Z5974,Z1381,Z1381⟩,⟨(R (R Z2449 u103 103) u112 112),Z6866,(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,⟨Z3430,(R Z7787 u95 95),Z3430,Z3430⟩⟩,⟨⟨(R u78 Z684 78),(R Z5027 u15 15),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1788,Z6206,Z1788,Z1788⟩,⟨(R u117 Z2740 117),Z7164,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3727⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4126 u26 26) u90 90),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z970,(R (R Z5319 u26 26) u90 90),Z970,Z970⟩,⟨(R u48 Z2044 48),Z6462,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u121 Z2935 121),(R Z7482 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z268 78),(R Z4327 u103 103),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1146,Z5561,Z1146,Z1146⟩,⟨(R u124 (R u106 Z2271 106) 124),Z6656,(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨(R Z3261 u95 95),Z7673,(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩,⟨⟨Z532,Z4648,Z532,Z532⟩,⟨Z1473,Z6030,Z1473,Z1473⟩,⟨(R (R u48 Z2479 48) u64 64),(R Z6958 u64 64),(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,⟨Z3501,Z7833,Z3501,Z3501⟩⟩,⟨⟨(R u78 Z700 78),Z5072,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u4 Z1834 4),Z6270,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2757 53),(R (R Z7247 u64 64) u92 92),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3776⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4187,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u68 Z1015 68),(R (R (R Z5357 u26 26) u90 90) u114 114),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6508 u92 92),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7536 u95 95),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨Z334,(R Z4380 u103 103),Z334,Z334⟩,⟨Z1189,Z5701,Z1189,Z1189⟩,⟨Z2345,(R Z6686 u64 64),Z2345,Z2345⟩,⟨Z3331,(R Z7709 u92 92),Z3331,Z3331⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4937 u15 15) u26 26) u90 90),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1571,Z6092,Z1571,Z1571⟩,⟨Z2658,(R Z7021 u64 64),Z2658,Z2658⟩,Z3585⟩,⟨⟨Z753,Z5114,Z753,Z753⟩,⟨(R u53 Z1879 53),(R Z6314 u95 95),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2810 53),Z7304,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3829⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4239,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1070,(R (R Z5393 u26 26) u90 90),Z1070,Z1070⟩,⟨(R (R u106 Z2185 106) u122 122),Z6558,(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨(R u124 (R (R Z3102 u92 92) u122 122) 124),(R Z7577 u64 64),(R u124 (R (R Z3102 u92 92) u122 122) 124),(R u124 (R (R Z3102 u92 92) u122 122) 124)⟩⟩,⟨⟨(R u68 Z372 68),Z4512,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1226 96),(R Z5752 u103 103),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u78 Z2394 78),Z6789,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3384,Z7756,Z3384,Z3384⟩⟩,⟨⟨(R u78 Z627 78),(R Z4965 u15 15),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u65 Z1689 65),Z6146,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u124 Z2701 124),Z7079,(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3642⟩,⟨⟨(R u65 Z843 65),(R (R Z5194 u26 26) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1948,Z6342,Z1948,Z1948⟩,⟨(R Z2881 u64 64),Z7392,(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3958,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z864,(R (R Z5206 u26 26) u90 90),Z864,Z864⟩,⟨Z1962,Z6354,Z1962,Z1962⟩,⟨Z2893,Z7429,Z2893,Z2893⟩⟩,⟨⟨(R u68 Z170 68),Z4251,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1090,(R (R (R Z5407 u26 26) u90 90) u114 114),Z1090,Z1090⟩,⟨Z2194,(R Z6574 u95 95),Z2194,Z2194⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7588 u95 95),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z387,(R Z4524 u103 103),Z387,Z387⟩,⟨(R u121 Z1276 121),Z5816,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u48 Z2406 48),(R Z6809 u95 95),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3412,Z7763,Z3412,Z3412⟩⟩,⟨⟨(R u78 Z633 78),(R Z4978 u15 15),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1712,Z6160,Z1712,Z1712⟩,⟨(R u53 Z2724 53),(R Z7117 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4108 u15 15),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z950,(R Z5267 u103 103),Z950,Z950⟩,⟨Z1990,Z6418,Z1990,Z1990⟩,⟨(R u57 Z2914 57),Z7465,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4294 u26 26) u90 90),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1125,Z5508,Z1125,Z1125⟩,⟨Z2236,Z6622,Z2236,Z2236⟩,⟨Z3208,(R Z7640 u92 92),Z3208,Z3208⟩⟩,⟨⟨(R u106 Z470 106),Z4604,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R Z1391 u92 92),(R Z5994 u95 95),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u48 Z2456 48),(R Z6877 u64 64),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3469,(R (R Z7795 u64 64) u95 95),Z3469,Z3469⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z5042 u15 15) u114 114),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1814 u103 103),Z6222,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2745 117),Z7199,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3735⟩⟩,⟨⟨⟨Z88,Z4135,Z88,Z88⟩,⟨(R u4 Z982 4),(R (R Z5326 u26 26) u90 90),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R (R Z2077 u103 103) u112 112),Z6482,(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨(R u121 Z2940 121),(R Z7492 u95 95),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z302 u15 15),Z4340,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1165,Z5577,Z1165,Z1165⟩,⟨(R u124 (R u106 Z2284 106) 124),Z6662,(R u124 (R u106 Z2284 106) 124),(R u124 (R u106 Z2284 106) 124)⟩,⟨(R u124 Z3295 124),Z7679,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z543,Z4703,Z543,Z543⟩,⟨(R Z1499 u95 95),Z6050,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6979,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3540,Z7840,Z3540,Z3540⟩⟩,⟨⟨Z732,(R (R Z5080 u26 26) u90 90),Z732,Z732⟩,⟨(R u68 Z1851 68),Z6284,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2763 53),(R (R Z7264 u64 64) u95 95),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4199,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u53 Z1038 53),(R (R (R Z5365 u26 26) u90 90) u103 103),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u121 Z2125 121),(R Z6518 u92 92),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3037 121),Z7554,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z345 4),Z4408,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1207 u32 32),(R Z5721 u103 103),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u48 Z2351 48),(R Z6700 u64 64),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3353,(R (R Z7722 u64 64) u92 92),Z3353,Z3353⟩⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4944 u15 15) u26 26) u90 90),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1647 96),Z6110,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2663,Z7027,Z2663,Z2663⟩,Z3596⟩,⟨⟨Z758,(R Z5146 u103 103),Z758,Z758⟩,⟨(R u117 Z1914 117),Z6324,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2822 53),Z7340,(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4052 u15 15),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z911 u90 90),Z5214,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1966,Z6370,Z1966,Z1966⟩,⟨Z2899,(R Z7438 u92 92),Z2899,Z2899⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4258 u26 26) u90 90),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1103,(R (R Z5414 u26 26) u90 90),Z1103,Z1103⟩,⟨Z2210,(R Z6588 u95 95),Z2210,Z2210⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7601 u95 95),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4538 u103 103),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1282 u90 90),(R Z5859 u114 114),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2413,(R Z6836 u92 92),Z2413,Z2413⟩,⟨Z3418,(R (R Z7775 u64 64) u95 95),Z3418,Z3418⟩⟩,⟨⟨Z639,(R Z5000 u15 15),Z639,Z639⟩,⟨(R u106 Z1743 106),Z6174,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2729 53),(R Z7136 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4117 u15 15),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z958,Z5290,Z958,Z958⟩,⟨Z2001,Z6438,Z2001,Z2001⟩,⟨(R u57 Z2918 57),(R Z7473 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z228,(R (R Z4308 u26 26) u90 90),Z228,Z228⟩,⟨Z1129,(R Z5537 u103 103),Z1129,Z1129⟩,⟨Z2240,Z6634,Z2240,Z2240⟩,⟨(R Z3233 u64 64),(R Z7651 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z514 u15 15),Z4618,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R (R Z1419 u32 32) u60 60),Z6008,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R u48 Z2463 48),Z6913,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3488,Z7820,Z3488,Z3488⟩⟩,⟨⟨(R u78 Z693 78),(R Z5053 u15 15),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1818,Z6234,Z1818,Z1818⟩,⟨(R u117 Z2750 117),Z7223,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3741⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4166 u114 114),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z989 4),(R (R Z5332 u26 26) u90 90),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R (R Z2081 u103 103) u112 112),(R Z6490 u64 64),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u121 Z2944 121),Z7509,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z315,Z4355,Z315,Z315⟩,⟨(R Z1177 u95 95),(R Z5655 u103 103),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2316,Z6668,Z2316,Z2316⟩,⟨(R u124 (R u96 Z3303 96) 124),(R Z7686 u64 64),(R u124 (R u96 Z3303 96) 124),(R u124 (R u96 Z3303 96) 124)⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4905 u15 15) u26 26) u90 90),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1528 96),Z6070,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2613,(R Z7000 u64 64),Z2613,Z2613⟩,⟨Z3548,(R Z7845 u64 64),Z3548,Z3548⟩⟩,⟨⟨Z738,(R (R Z5087 u26 26) u90 90),Z738,Z738⟩,⟨(R u68 Z1859 68),Z6298,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2787 117),Z7279,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3801⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4212 u103 103),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1058 117),(R (R (R Z5372 u26 26) u90 90) u103 103),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u106 Z2164 106),(R (R Z6530 u64 64) u92 92),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z3041 121),(R Z7563 u64 64),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u4 Z352 4),Z4420,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1212,(R Z5731 u103 103),Z1212,Z1212⟩,⟨(R u106 Z2380 106),(R Z6708 u64 64),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3372,(R Z7730 u92 92),Z3372,Z3372⟩⟩,⟨⟨Z599,(R (R (R Z4950 u15 15) u26 26) u90 90),Z599,Z599⟩,⟨(R u96 (R (R Z1654 u92 92) u95 95) 96),Z6122,(R u96 (R (R Z1654 u92 92) u95 95) 96),(R u96 (R (R Z1654 u92 92) u95 95) 96)⟩,⟨Z2679,Z7034,Z2679,Z2679⟩,Z3613⟩,⟨⟨(R u96 Z790 96),Z5168,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1931,Z6330,Z1931,Z1931⟩,⟨(R u117 Z2843 117),(R Z7361 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4064 u15 15),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z917,Z5230,Z917,Z917⟩,⟨Z1972,Z6386,Z1972,Z1972⟩,⟨Z2904,Z7449,Z2904,Z2904⟩⟩,⟨⟨(R u1 Z181 1),(R (R (R Z4272 u26 26) u90 90) u103 103),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1114,Z5429,Z1114,Z1114⟩,⟨Z2220,(R (R Z6598 u64 64) u95 95),Z2220,Z2220⟩,⟨(R Z3179 u64 64),Z7615,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4547 u103 103),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1349,Z5966,Z1349,Z1349⟩,⟨Z2443,(R Z6853 u95 95),Z2443,Z2443⟩,⟨Z3425,(R Z7783 u95 95),Z3425,Z3425⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z5010 u15 15) u103 103),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1770,Z6186,Z1770,Z1770⟩,⟨(R u117 Z2737 117),Z7155,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3719⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4122,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z967,Z5312,Z967,Z967⟩,⟨Z2033,(R Z6450 u92 92),Z2033,Z2033⟩,⟨(R u57 Z2926 57),(R Z7478 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z254 u14 14),Z4315,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1137,Z5554,Z1137,Z1137⟩,⟨(R u48 Z2249 48),Z6646,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3258,(R Z7666 u64 64),Z3258,Z3258⟩⟩,⟨⟨Z525,Z4644,Z525,Z525⟩,⟨Z1469,Z6020,Z1469,Z1469⟩,⟨(R u48 Z2472 48),Z6941,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3495,(R Z7829 u64 64),Z3495,Z3495⟩⟩,⟨⟨(R u78 Z697 78),Z5065,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u4 Z1828 4),Z6254,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2754 53),(R Z7237 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3761⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4174,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1006 68),(R (R (R Z5352 u26 26) u90 90) u103 103),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u57 Z2099 57),(R (R Z6498 u92 92) u95 95),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3011 57),(R (R Z7521 u64 64) u92 92),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z330 u103 103),Z4367,(R Z330 u103 103),(R Z330 u103 103)⟩,⟨(R Z1181 u95 95),(R Z5662 u103 103),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2325,Z6678,Z2325,Z2325⟩,⟨Z3323,(R (R Z7701 u92 92) u95 95),Z3323,Z3323⟩⟩,⟨⟨(R u4 Z560 4),(R Z4933 u15 15),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1564,Z6082,Z1564,Z1564⟩,⟨Z2639,(R Z7006 u95 95),Z2639,Z2639⟩,⟨Z3581,(R Z7850 u64 64),Z3581,Z3581⟩⟩,⟨⟨Z746,Z5106,Z746,Z746⟩,⟨(R u68 Z1864 68),(R Z6308 u92 92),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2807 53),(R Z7289 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4224,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1065 117),(R (R Z5389 u26 26) u90 90),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u106 Z2177 106),Z6546,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u124 (R Z3099 u122 122) 124),Z7574,(R u124 (R Z3099 u122 122) 124),(R u124 (R Z3099 u122 122) 124)⟩⟩,⟨⟨(R u68 Z366 68),Z4499,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 Z1219 96),(R Z5746 u103 103),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u106 Z2391 106),Z6761,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3378,(R Z7747 u64 64),Z3378,Z3378⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z4957 u15 15),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u96 (R Z1658 u92 92) 96),Z6138,(R u96 (R Z1658 u92 92) 96),(R u96 (R Z1658 u92 92) 96)⟩,⟨(R u124 Z2697 124),(R Z7052 u64 64),(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3637⟩,⟨⟨Z811,Z5188,Z811,Z811⟩,⟨Z1942,Z6337,Z1942,Z1942⟩,⟨Z2859,Z7384,Z2859,Z2859⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4088 u15 15),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z941,Z5256,Z941,Z941⟩,⟨Z1976,Z6402,Z1976,Z1976⟩,⟨Z2908,(R Z7457 u95 95),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4282 u26 26) u90 90),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1121,Z5479,Z1121,Z1121⟩,⟨Z2228,Z6610,Z2228,Z2228⟩,⟨Z3183,Z7624,Z3183,Z3183⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4552 u103 103),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1387,Z5978,Z1387,Z1387⟩,⟨(R Z2450 u112 112),Z6871,(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3441,(R Z7788 u95 95),Z3441,Z3441⟩⟩,⟨⟨(R u78 Z685 78),(R Z5028 u15 15),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1789,Z6210,Z1789,Z1789⟩,⟨(R u117 Z2741 117),Z7167,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4127 u26 26) u90 90),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z973 4),(R (R (R Z5321 u26 26) u90 90) u114 114),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2046,Z6470,Z2046,Z2046⟩,⟨(R u121 Z2936 121),Z7483,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4328 u103 103),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1151,Z5564,Z1151,Z1151⟩,⟨(R u106 Z2272 106),Z6657,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3263 u95 95),Z7674,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨Z535,(R Z4674 u114 114),Z535,Z535⟩,⟨(R Z1495 u95 95),Z6034,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6967,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3503,Z7834,Z3503,Z3503⟩⟩,⟨⟨(R u78 Z701 78),(R (R Z5073 u26 26) u90 90),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u4 Z1836 4),Z6274,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2758 53),Z7254,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z4190 u26 26) u90 90),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R Z1018 u92 92),(R (R Z5358 u26 26) u90 90),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6510 u92 92),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R (R Z7538 u64 64) u95 95),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u4 Z335 4),Z4388,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1195,Z5704,Z1195,Z1195⟩,⟨Z2346,Z6690,Z2346,Z2346⟩,⟨Z3337,(R Z7715 u92 92),Z3337,Z3337⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4938 u15 15) u26 26) u90 90),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1574 u15 15) u32 32),Z6094,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2659,Z7022,Z2659,Z2659⟩,Z3586⟩,⟨⟨(R Z754 u95 95),Z5130,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u53 Z1885 53),(R Z6316 u95 95),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2817 53),(R Z7306 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4240,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1076,(R (R Z5395 u26 26) u90 90),Z1076,Z1076⟩,⟨(R (R u106 Z2186 106) u122 122),Z6560,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u124 (R Z3103 u92 92) 124),(R Z7584 u92 92),(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4518 u103 103),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1228 96),Z5794,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2401,Z6790,Z2401,Z2401⟩,⟨Z3385,(R Z7758 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u78 Z628 78),(R (R Z4968 u15 15) u103 103),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u65 Z1692 65),Z6148,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u124 Z2709 124),Z7092,(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3644⟩,⟨⟨(R u65 Z845 65),(R (R Z5196 u26 26) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1950,Z6344,Z1950,Z1950⟩,⟨(R Z2883 u64 64),(R Z7396 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3959,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z885 u26 26),(R (R Z5207 u26 26) u90 90),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1963,(R Z6358 u92 92),Z1963,Z1963⟩,⟨Z2895,Z7430,Z2895,Z2895⟩⟩,⟨⟨(R u68 Z171 68),Z4252,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1093,(R (R Z5408 u26 26) u90 90),Z1093,Z1093⟩,⟨Z2196,(R Z6578 u95 95),Z2196,Z2196⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7594,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4534 u103 103),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),(R Z5823 u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u48 Z2407 48),Z6815,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3413,(R Z7765 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4991 u15 15) u103 103),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1734 u42 42),Z6162,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2725 53),(R Z7125 u92 92),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4114 u15 15),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z952,Z5277,Z952,Z952⟩,⟨Z1995,Z6422,Z1995,Z1995⟩,⟨(R u57 Z2915 57),Z7466,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4296 u26 26) u90 90),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1126,Z5527,Z1126,Z1126⟩,⟨Z2237,(R Z6626 u64 64),Z2237,Z2237⟩,⟨(R Z3209 u122 122),(R Z7641 u92 92),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4606,(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R (R Z1392 u92 92) u95 95),Z5998,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R u48 Z2458 48),Z6878,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3470,Z7805,Z3470,Z3470⟩⟩,⟨⟨(R u78 Z690 78),(R (R Z5043 u15 15) u114 114),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1815,Z6224,Z1815,Z1815⟩,⟨(R u117 Z2747 117),(R Z7201 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3737⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4143,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z984 4),(R (R Z5328 u26 26) u90 90),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R (R Z2078 u103 103) u112 112),Z6484,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u121 Z2941 121),Z7498,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z303 u15 15),Z4350,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1167,Z5579,Z1167,Z1167⟩,⟨Z2295,Z6663,Z2295,Z2295⟩,⟨(R u124 (R u96 Z3297 96) 124),(R Z7681 u64 64),(R u124 (R u96 Z3297 96) 124),(R u124 (R u96 Z3297 96) 124)⟩⟩,⟨⟨Z544,Z4704,Z544,Z544⟩,⟨Z1500,Z6054,Z1500,Z1500⟩,⟨Z2576,(R Z6981 u64 64),Z2576,Z2576⟩,⟨Z3545,(R Z7841 u64 64),Z3545,Z3545⟩⟩,⟨⟨Z733,(R (R (R Z5082 u26 26) u90 90) u114 114),Z733,Z733⟩,⟨(R u68 Z1853 68),Z6286,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2781 117),Z7269,(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3795⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4200,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u53 Z1043 53),(R (R (R Z5368 u26 26) u90 90) u103 103),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u121 Z2126 121),(R Z6522 u92 92),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3038 121),Z7558,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4414,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1208 u32 32),(R Z5723 u103 103),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2356,Z6702,Z2356,Z2356⟩,⟨Z3355,(R Z7723 u92 92),Z3355,Z3355⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R (R Z4946 u15 15) u26 26) u90 90) u114 114),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1648 96),Z6112,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2665,Z7028,Z2665,Z2665⟩,Z3603⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z5157,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u117 Z1917 117),Z6325,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2833 117),(R Z7342 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4056 u15 15),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z914 u90 90) u114 114),Z5217,(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨Z1968,Z6374,Z1968,Z1968⟩,⟨Z2901,(R Z7439 u92 92),Z2901,Z2901⟩⟩,⟨⟨Z175,(R (R Z4266 u26 26) u90 90),Z175,Z175⟩,⟨Z1107,(R (R Z5417 u26 26) u90 90),Z1107,Z1107⟩,⟨Z2212,(R Z6590 u95 95),Z2212,Z2212⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7602 u95 95),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4539 u103 103),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1341,Z5954,Z1341,Z1341⟩,⟨Z2415,(R (R Z6838 u64 64) u92 92),Z2415,Z2415⟩,⟨Z3420,(R Z7776 u95 95),Z3420,Z3420⟩⟩,⟨⟨Z651,(R (R Z5003 u15 15) u103 103),Z651,Z651⟩,⟨(R u106 Z1749 106),Z6176,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2732 53),(R Z7142 u95 95),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4118 u15 15),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z961,Z5291,Z961,Z961⟩,⟨Z2003,Z6440,Z2003,Z2003⟩,⟨(R u57 Z2920 57),Z7474,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z4309 u26 26) u90 90),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1132,(R Z5540 u103 103),Z1132,Z1132⟩,⟨Z2241,Z6638,Z2241,Z2241⟩,⟨(R Z3234 u64 64),(R Z7656 u95 95),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z515 u15 15),Z4620,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R (R (R Z1420 u26 26) u32 32) u60 60),Z6010,(R (R (R Z1420 u26 26) u32 32) u60 60),(R (R (R Z1420 u26 26) u32 32) u60 60)⟩,⟨(R u48 Z2465 48),Z6914,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3489,(R Z7822 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R u78 Z694 78),(R Z5056 u15 15),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u4 Z1822 4),Z6236,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2751 117),Z7224,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4167 u114 114),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z990 4),(R (R (R Z5334 u26 26) u90 90) u114 114),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z2082 u112 112),(R Z6491 u64 64),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R (R u121 Z2945 121) u122 122),Z7510,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨Z321,Z4356,Z321,Z321⟩,⟨Z1178,(R (R Z5657 u103 103) u114 114),Z1178,Z1178⟩,⟨Z2318,(R Z6670 u64 64),Z2318,Z2318⟩,⟨(R u96 Z3305 96),(R Z7687 u64 64),(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4921 u15 15) u26 26) u90 90),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 (R u78 Z1529 78) 96),Z6074,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨Z2623,(R Z7002 u95 95),Z2623,Z2623⟩,⟨Z3550,Z7846,Z3550,Z3550⟩⟩,⟨⟨Z740,Z5088,Z740,Z740⟩,⟨(R u68 Z1860 68),Z6302,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2789 117),Z7280,(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3803⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4219,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1059 117),(R (R Z5382 u26 26) u90 90),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u106 Z2166 106),(R Z6534 u95 95),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u124 Z3084 124),(R Z7565 u64 64),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u4 Z353 4),Z4484,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1213 96),(R (R Z5739 u103 103) u114 114),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u106 (R u78 Z2381 78) 106),(R Z6710 u64 64),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨Z3373,(R (R Z7731 u64 64) u92 92),Z3373,Z3373⟩⟩,⟨⟨Z619,(R (R (R Z4951 u15 15) u26 26) u90 90),Z619,Z619⟩,⟨(R u96 (R (R Z1655 u92 92) u95 95) 96),(R Z6126 u92 92),(R u96 (R (R Z1655 u92 92) u95 95) 96),(R u96 (R (R Z1655 u92 92) u95 95) 96)⟩,⟨(R Z2690 u60 60),(R Z7035 u64 64),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3620⟩,⟨⟨(R u96 Z792 96),Z5170,(R u96 Z792 96),(R u96 Z792 96)⟩,⟨Z1935,Z6332,Z1935,Z1935⟩,⟨(R u117 Z2845 117),(R Z7367 u95 95),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4068 u15 15),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z935,Z5233,Z935,Z935⟩,⟨Z1973,Z6390,Z1973,Z1973⟩,⟨Z2905,Z7450,Z2905,Z2905⟩⟩,⟨⟨(R u1 Z182 1),(R (R Z4278 u26 26) u90 90),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1115,(R Z5456 u103 103),Z1115,Z1115⟩,⟨Z2222,Z6602,Z2222,Z2222⟩,⟨(R Z3180 u64 64),(R Z7617 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4548 u103 103),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,Z5970,Z1358,Z1358⟩,⟨Z2446,(R (R Z6855 u64 64) u95 95),Z2446,Z2446⟩,⟨Z3427,(R Z7784 u95 95),Z3427,Z3427⟩⟩,⟨⟨(R u78 Z682 78),(R (R Z5011 u15 15) u103 103),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1782,(R Z6190 u92 92),Z1782,Z1782⟩,⟨(R u117 Z2738 117),Z7160,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3721⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4123,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z968,(R (R Z5315 u26 26) u90 90),Z968,Z968⟩,⟨(R u48 Z2038 48),Z6454,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u57 Z2927 57),Z7479,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z262 78),Z4322,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1141,Z5557,Z1141,Z1141⟩,⟨(R (R Z2266 u42 42) u60 60),(R Z6650 u64 64),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨(R Z3259 u95 95),Z7670,(R Z3259 u95 95),(R Z3259 u95 95)⟩⟩,⟨⟨Z526,Z4645,Z526,Z526⟩,⟨Z1471,Z6022,Z1471,Z1471⟩,⟨(R (R u48 Z2475 48) u64 64),Z6942,(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,⟨Z3498,Z7830,Z3498,Z3498⟩⟩,⟨⟨(R u78 Z698 78),Z5069,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u4 Z1831 4),Z6262,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2755 53),(R Z7244 u92 92),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3762⟩⟩,⟨⟨⟨(R u4 Z143 4),Z4175,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨(R u68 Z1008 68),(R (R Z5354 u26 26) u90 90),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u57 Z2100 57),(R (R Z6500 u92 92) u95 95),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3012 57),Z7528,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z332 u103 103),Z4376,(R Z332 u103 103),(R Z332 u103 103)⟩,⟨Z1182,Z5686,Z1182,Z1182⟩,⟨Z2342,Z6680,Z2342,Z2342⟩,⟨Z3325,(R (R Z7702 u92 92) u95 95),Z3325,Z3325⟩⟩,⟨⟨(R u4 Z561 4),(R Z4935 u15 15),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1566,Z6086,Z1566,Z1566⟩,⟨Z2645,(R (R Z7008 u64 64) u95 95),Z2645,Z2645⟩,⟨Z3582,(R Z7852 u64 64),Z3582,Z3582⟩⟩,⟨⟨Z749,Z5107,Z749,Z749⟩,⟨Z1871,Z6310,Z1871,Z1871⟩,⟨(R u53 Z2808 53),Z7290,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3826⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4230 u114 114),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1067 117),(R (R (R Z5391 u26 26) u90 90) u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u106 Z2180 106),Z6550,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u124 (R (R Z3100 u92 92) u122 122) 124),Z7575,(R u124 (R (R Z3100 u92 92) u122 122) 124),(R u124 (R (R Z3100 u92 92) u122 122) 124)⟩⟩,⟨⟨(R u68 Z367 68),Z4506,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 Z1222 96),(R Z5748 u103 103),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u106 (R u78 Z2392 78) 106),(R Z6763 u64 64),(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨Z3380,Z7751,Z3380,Z3380⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z4962 u15 15),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1659,Z6142,Z1659,Z1659⟩,⟨Z2698,Z7065,Z2698,Z2698⟩,Z3639⟩,⟨⟨(R u1 Z814 1),Z5192,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1945,Z6338,Z1945,Z1945⟩,⟨Z2878,Z7385,Z2878,Z2878⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4103 u15 15),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z944,(R (R Z5262 u103 103) u114 114),Z944,Z944⟩,⟨Z1982,(R Z6406 u92 92),Z1982,Z1982⟩,⟨Z2909,(R Z7458 u95 95),Z2909,Z2909⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4284 u26 26) u90 90),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1122,Z5486,Z1122,Z1122⟩,⟨Z2230,Z6614,Z2230,Z2230⟩,⟨(R Z3205 u122 122),Z7627,(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨(R (R (R Z465 u14 14) u26 26) u42 42),Z4590,(R (R (R Z465 u14 14) u26 26) u42 42),(R (R (R Z465 u14 14) u26 26) u42 42)⟩,⟨(R (R Z1388 u92 92) u95 95),Z5982,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R (R Z2451 u103 103) u112 112),(R Z6873 u64 64),(R (R Z2451 u103 103) u112 112),(R (R Z2451 u103 103) u112 112)⟩,⟨Z3443,(R (R Z7790 u64 64) u95 95),Z3443,Z3443⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z5030 u15 15) u114 114),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1799,Z6212,Z1799,Z1799⟩,⟨(R u117 Z2742 117),Z7170,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3730⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4128 u26 26) u90 90),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z976 4),(R (R Z5322 u26 26) u90 90),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2053,Z6472,Z2053,Z2053⟩,⟨(R u121 Z2937 121),(R Z7485 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z274 78),Z4334,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1156,Z5565,Z1156,Z1156⟩,⟨(R u124 Z2276 124),Z6658,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3291 124),Z7675,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z538,(R Z4679 u114 114),Z538,Z538⟩,⟨(R Z1496 u95 95),Z6042,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6968,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3505,(R Z7836 u64 64),Z3505,Z3505⟩⟩,⟨⟨(R u78 Z702 78),(R (R Z5076 u26 26) u90 90),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u4 Z1837 4),Z6276,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2760 53),(R Z7256 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4192 u26 26) u90 90),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1023,(R (R Z5359 u26 26) u90 90),Z1023,Z1023⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6512 u92 92),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7549,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u4 Z339 4),Z4392,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1198,Z5707,Z1198,Z1198⟩,⟨Z2347,Z6692,Z2347,Z2347⟩,⟨Z3341,(R Z7718 u92 92),Z3341,Z3341⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4940 u15 15) u26 26) u90 90),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1576 u15 15) u32 32),(R Z6098 u64 64),(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨Z2660,Z7023,Z2660,Z2660⟩,Z3589⟩,⟨⟨(R Z755 u95 95),Z5136,(R Z755 u95 95),(R Z755 u95 95)⟩,⟨(R u117 Z1903 117),Z6318,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2818 53),Z7317,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4248,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1079,(R (R Z5396 u26 26) u90 90),Z1079,Z1079⟩,⟨(R (R u106 Z2187 106) u122 122),Z6562,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R u124 (R (R Z3104 u92 92) u122 122) 124),(R Z7585 u92 92),(R u124 (R (R Z3104 u92 92) u122 122) 124),(R u124 (R (R Z3104 u92 92) u122 122) 124)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4520 u103 103),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1231,Z5795,Z1231,Z1231⟩,⟨(R u48 Z2402 48),(R Z6792 u64 64),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3386,Z7759,Z3386,Z3386⟩⟩,⟨⟨(R u78 Z629 78),(R Z4974 u15 15),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u65 Z1698 65),Z6152,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u124 Z2710 124),Z7104,(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3647⟩,⟨⟨(R u65 Z849 65),(R (R Z5200 u26 26) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1954,(R Z6346 u64 64),Z1954,Z1954⟩,⟨(R Z2884 u64 64),Z7408,(R Z2884 u64 64),(R Z2884 u64 64)⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3971,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z888 u26 26),(R Z5211 u103 103),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1964,Z6362,Z1964,Z1964⟩,⟨Z2897,Z7431,Z2897,Z2897⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z4254 u26 26) u90 90),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1096,(R (R Z5411 u26 26) u90 90),Z1096,Z1096⟩,⟨Z2198,(R Z6582 u95 95),Z2198,Z2198⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7596 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4535 u103 103),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),Z5831,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u48 Z2409 48),Z6826,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3415,(R Z7767 u64 64),Z3415,Z3415⟩⟩,⟨⟨(R u78 Z635 78),(R Z4994 u15 15),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1736 u42 42),(R Z6166 u64 64),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2726 53),(R (R Z7127 u64 64) u92 92),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4115 u15 15),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z954,Z5283,Z954,Z954⟩,⟨Z1998,Z6426,Z1998,Z1998⟩,⟨(R u57 Z2916 57),Z7471,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4298 u26 26) u90 90),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1127,(R Z5534 u103 103),Z1127,Z1127⟩,⟨Z2238,Z6630,Z2238,Z2238⟩,⟨Z3211,(R (R Z7642 u64 64) u92 92),Z3211,Z3211⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4614,(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R Z1393 u95 95),Z6002,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u48 Z2459 48),(R Z6882 u64 64),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3471,Z7809,Z3471,Z3471⟩⟩,⟨⟨(R u78 Z691 78),(R (R Z5046 u15 15) u114 114),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R Z1816 u103 103),Z6226,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2748 117),Z7212,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3738⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4146 u103 103),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z986 4),(R (R (R Z5329 u26 26) u90 90) u103 103),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z2079 u103 103),Z6486,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u121 Z2942 121),(R Z7500 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z304,Z4352,Z304,Z304⟩,⟨Z1174,Z5580,Z1174,Z1174⟩,⟨Z2299,Z6664,Z2299,Z2299⟩,⟨(R u96 Z3299 96),Z7682,(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨Z545,Z4719,Z545,Z545⟩,⟨Z1509,(R Z6058 u92 92),Z1509,Z1509⟩,⟨Z2581,(R Z6989 u92 92),Z2581,Z2581⟩,⟨Z3546,(R Z7842 u64 64),Z3546,Z3546⟩⟩,⟨⟨Z735,(R (R Z5084 u26 26) u90 90),Z735,Z735⟩,⟨(R u68 Z1854 68),(R Z6290 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2782 117),Z7275,(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3799⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4210 u103 103),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1053 117),(R (R (R Z5369 u26 26) u90 90) u103 103),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u121 Z2128 121),(R Z6524 u92 92),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3039 121),(R Z7560 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4416,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1209,(R Z5724 u103 103),Z1209,Z1209⟩,⟨(R u48 Z2362 48),Z6704,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3357,(R Z7724 u92 92),Z3357,Z3357⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4947 u15 15) u26 26) u90 90),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1652 96),Z6114,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2666,(R Z7030 u64 64),Z2666,Z2666⟩,Z3606⟩,⟨⟨(R u78 Z786 78),Z5163,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R Z1919 u103 103),Z6326,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u117 Z2834 117),(R Z7350 u92 92),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4058 u15 15) u26 26) u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z915 u90 90) u114 114),Z5220,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1969,Z6378,Z1969,Z1969⟩,⟨Z2902,(R Z7441 u92 92),Z2902,Z2902⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4268 u26 26) u90 90),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1108,Z5423,Z1108,Z1108⟩,⟨Z2215,(R Z6592 u95 95),Z2215,Z2215⟩,⟨Z3175,(R (R Z7604 u64 64) u95 95),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z424 65),(R Z4540 u103 103),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1346,Z5958,Z1346,Z1346⟩,⟨Z2418,Z6845,Z2418,Z2418⟩,⟨Z3422,(R Z7779 u95 95),Z3422,Z3422⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z5004 u15 15) u103 103),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1761 u114 114),Z6178,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u53 Z2735 53),(R (R Z7144 u64 64) u95 95),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4119 u15 15),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z964,(R Z5298 u114 114),Z964,Z964⟩,⟨Z2030,Z6442,Z2030,Z2030⟩,⟨(R u57 Z2921 57),Z7475,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4310 u26 26) u90 90),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1134,(R Z5541 u103 103),Z1134,Z1134⟩,⟨Z2242,Z6642,Z2242,Z2242⟩,⟨(R Z3235 u64 64),(R Z7657 u95 95),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z517,Z4632,Z517,Z517⟩,⟨Z1447,Z6014,Z1447,Z1447⟩,⟨(R u48 Z2467 48),(R Z6916 u64 64),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3491,Z7824,Z3491,Z3491⟩⟩,⟨⟨(R u78 Z695 78),Z5058,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u4 Z1825 4),Z6238,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2752 117),(R Z7226 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3758⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4170,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z999 68),(R (R Z5336 u26 26) u90 90),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2083,(R Z6492 u64 64),Z2083,Z2083⟩,⟨(R u57 Z2951 57),(R Z7511 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z328,Z4362,Z328,Z328⟩,⟨(R Z1179 u95 95),(R Z5658 u103 103),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2319,(R Z6672 u64 64),Z2319,Z2319⟩,⟨(R u124 (R u96 Z3308 96) 124),(R Z7694 u92 92),(R u124 (R u96 Z3308 96) 124),(R u124 (R u96 Z3308 96) 124)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4922 u15 15),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 (R u78 Z1540 78) 96),Z6078,(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨Z2634,(R Z7003 u95 95),Z2634,Z2634⟩,⟨Z3551,(R Z7847 u64 64),Z3551,Z3551⟩⟩,⟨⟨Z742,Z5094,Z742,Z742⟩,⟨(R u68 Z1862 68),Z6304,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2805 u114 114),(R Z7282 u64 64),(R Z2805 u114 114),(R Z2805 u114 114)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4220,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u117 Z1062 117),(R (R Z5386 u26 26) u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u106 Z2173 106),Z6538,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u124 Z3086 124),(R Z7566 u64 64),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4491 u114 114),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1216 96),(R (R Z5741 u103 103) u114 114),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u78 Z2383 78),(R Z6730 u64 64),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3375,(R Z7738 u95 95),Z3375,Z3375⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4952 u15 15),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u96 (R Z1656 u95 95) 96),Z6130,(R u96 (R Z1656 u95 95) 96),(R u96 (R Z1656 u95 95) 96)⟩,⟨(R Z2691 u60 60),Z7043,(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3633⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z5171,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1937,Z6334,Z1937,Z1937⟩,⟨(R u117 Z2847 117),(R (R Z7369 u64 64) u95 95),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4078 u15 15) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z938,Z5234,Z938,Z938⟩,⟨Z1974,Z6394,Z1974,Z1974⟩,⟨Z2906,(R Z7452 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4280 u26 26) u90 90),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1118,(R Z5460 u103 103),Z1118,Z1118⟩,⟨Z2224,Z6606,Z2224,Z2224⟩,⟨(R Z3181 u64 64),Z7620,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z436,(R Z4549 u103 103),Z436,Z436⟩,⟨Z1367,Z5972,Z1367,Z1367⟩,⟨(R (R Z2448 u103 103) u112 112),Z6860,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3428,(R (R Z7786 u64 64) u95 95),Z3428,Z3428⟩⟩,⟨⟨(R u78 Z683 78),(R Z5021 u15 15),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1787,Z6202,Z1787,Z1787⟩,⟨(R u117 Z2739 117),(R Z7162 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3726⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4124,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z969,(R (R (R Z5316 u26 26) u90 90) u103 103),Z969,Z969⟩,⟨(R u48 Z2039 48),(R Z6458 u95 95),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u57 Z2928 57),Z7480,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4326 u103 103),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1143,Z5558,Z1143,Z1143⟩,⟨(R u106 Z2270 106),Z6654,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3260 u95 95),(R Z7672 u64 64),(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨Z531,Z4646,Z531,Z531⟩,⟨Z1472,(R Z6026 u64 64),Z1472,Z1472⟩,⟨(R (R u48 Z2478 48) u64 64),(R Z6945 u64 64),(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,⟨Z3500,(R Z7831 u64 64),Z3500,Z3500⟩⟩,⟨⟨(R u78 Z699 78),Z5071,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u4 Z1833 4),Z6266,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2756 53),(R Z7245 u92 92),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3763⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4186,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u68 Z1012 68),(R (R Z5355 u26 26) u90 90),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6502 u92 92),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z3013 57),(R Z7530 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z333 u103 103),(R Z4379 u103 103),(R Z333 u103 103),(R Z333 u103 103)⟩,⟨Z1186,(R Z5696 u114 114),Z1186,Z1186⟩,⟨Z2344,Z6682,Z2344,Z2344⟩,⟨Z3327,(R (R (R Z7704 u64 64) u92 92) u95 95),Z3327,Z3327⟩⟩,⟨⟨(R u4 Z563 4),(R Z4936 u15 15),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1568,Z6090,Z1568,Z1568⟩,⟨Z2649,Z7018,Z2649,Z2649⟩,Z3583⟩,⟨⟨(R Z752 u95 95),Z5113,(R Z752 u95 95),(R Z752 u95 95)⟩,⟨(R u53 Z1874 53),Z6312,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2809 53),(R Z7291 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3827⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4236,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1069 117),(R (R Z5392 u26 26) u90 90),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R u106 Z2183 106) u122 122),Z6554,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u124 (R (R Z3101 u92 92) u122 122) 124),Z7576,(R u124 (R (R Z3101 u92 92) u122 122) 124),(R u124 (R (R Z3101 u92 92) u122 122) 124)⟩⟩,⟨⟨(R u68 Z371 68),Z4508,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 Z1223 96),(R Z5749 u103 103),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u106 (R u78 Z2393 78) 106),Z6776,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨Z3382,(R Z7753 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R u78 Z626 78),(R Z4964 u15 15),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u1 Z1663 1),Z6144,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u124 Z2700 124),(R Z7067 u64 64),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3641⟩,⟨⟨(R u65 Z840 65),(R (R Z5193 u26 26) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1947,Z6340,Z1947,Z1947⟩,⟨(R Z2880 u64 64),(R Z7387 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4104 u15 15),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z947,(R Z5264 u103 103),Z947,Z947⟩,⟨Z1984,Z6410,Z1984,Z1984⟩,⟨Z2910,(R (R Z7460 u64 64) u95 95),Z2910,Z2910⟩⟩,⟨⟨(R u65 Z212 65),(R (R (R Z4290 u26 26) u90 90) u114 114),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1123,(R Z5494 u114 114),Z1123,Z1123⟩,⟨Z2233,Z6618,Z2233,Z2233⟩,⟨(R Z3206 u122 122),Z7630,(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R (R (R Z466 u14 14) u26 26) u42 42),Z4592,(R (R (R Z466 u14 14) u26 26) u42 42),(R (R (R Z466 u14 14) u26 26) u42 42)⟩,⟨(R (R Z1389 u92 92) u95 95),(R Z5986 u92 92),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R (R Z2452 u103 103) u112 112),Z6874,(R (R Z2452 u103 103) u112 112),(R (R Z2452 u103 103) u112 112)⟩,⟨Z3445,(R Z7791 u95 95),Z3445,Z3445⟩⟩,⟨⟨(R u78 Z687 78),(R Z5034 u15 15),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1805,Z6214,Z1805,Z1805⟩,⟨(R u117 Z2743 117),(R Z7171 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4130,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z978 4),(R (R Z5323 u26 26) u90 90),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2068,Z6474,Z2068,Z2068⟩,⟨(R u121 Z2938 121),Z7486,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z277,Z4336,Z277,Z277⟩,⟨Z1158,(R Z5572 u114 114),Z1158,Z1158⟩,⟨(R u124 Z2278 124),Z6660,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3292,(R Z7677 u64 64),Z3292,Z3292⟩⟩,⟨⟨Z540,Z4694,Z540,Z540⟩,⟨(R Z1497 u95 95),Z6044,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6970 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3531,Z7837,Z3531,Z3531⟩⟩,⟨⟨(R u78 Z703 78),(R (R (R Z5077 u26 26) u90 90) u103 103),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u4 Z1838 4),Z6278,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2761 53),(R Z7261 u95 95),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3786⟩⟩,⟨⟨⟨(R u4 Z150 4),Z4195,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u53 Z1027 53),(R (R Z5361 u26 26) u90 90),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u121 Z2121 121),(R Z6514 u92 92),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u124 (R u121 Z3029 121) 124),(R Z7551 u64 64),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4400 u114 114),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1203 u32 32),(R Z5717 u103 103),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2348,Z6694,Z2348,Z2348⟩,⟨Z3351,(R Z7719 u92 92),Z3351,Z3351⟩⟩,⟨⟨(R u68 Z577 68),(R (R (R (R Z4941 u15 15) u26 26) u90 90) u103 103),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1578 u15 15) u32 32),(R Z6100 u64 64),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2661,Z7024,Z2661,Z2661⟩,Z3591⟩,⟨⟨(R Z756 u95 95),(R (R Z5142 u103 103) u114 114),(R Z756 u95 95),(R Z756 u95 95)⟩,⟨(R u117 Z1905 117),Z6320,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2820 53),(R Z7319 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4249,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1087,(R (R (R Z5403 u26 26) u90 90) u114 114),Z1087,Z1087⟩,⟨(R (R u106 Z2188 106) u122 122),(R Z6568 u64 64),(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7586 u92 92),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4521 u103 103),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u57 Z1248 57),Z5809,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u48 Z2403 48),Z6803,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3388,Z7760,Z3388,Z3388⟩⟩,⟨⟨(R u78 Z631 78),(R Z4975 u15 15),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u65 Z1700 65),Z6154,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2715 u114 114),(R Z7106 u64 64),(R Z2715 u114 114),(R Z2715 u114 114)⟩,Z3651⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5202 u26 26) u90 90) u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1957,(R Z6348 u64 64),Z1957,Z1957⟩,⟨(R Z2885 u64 64),Z7420,(R Z2885 u64 64),(R Z2885 u64 64)⟩,Z3915⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27494 ok27494)
