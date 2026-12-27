import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s35763 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3178809) (lf 8117423167627042734118) (lf 548869)) (node (lf 8412490009117514285188) (lf 9371972909123995729972) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14430036163) (lf 1022424878559035428) (lf 14430036163) (lf 14430036163)) (node (lf 134705812644005) (lf 693635710502256660) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 10403029131) (lf 3359079) (lf 8191237178713918963774) (lf 10403029131)) (node (lf 130303739076749) (lf 8855464088253328293964) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966907023) (lf 1044959921408114758) (lf 14966907023) (lf 14966907023)) (node (lf 2056431) (lf 8560262109091584475156) (lf 2056431) (lf 2056431))) (node (node (lf 810731505810817156) (lf 12483338298) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1098979476296319140) (lf 9372026978707803340900) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9076798002144061571222) (lf 8117288045344570212364) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023635) (lf 8560280124589605617686) (lf 2023635) (lf 2023635))) (node (node (lf 4093911053) (lf 112161729380396) (lf 4093911053) (lf 4093911053)) (node (lf 9224227823600260169882) (lf 1022405086409916438) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825498701911) (lf 8559964868217642598414) (lf 69825498701911) (lf 69825498701911)) (node (lf 8121098337) (lf 7969741125347505913888) (lf 8121098337) (lf 8121098337)))) (node (node (node (lf 1597603) (lf 3178821) (lf 8191210149419573297200) (lf 1597603)) (node (lf 8486322021408760414342) (lf 112162400469046) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13490512069) (lf 96763667513392) (lf 13490512069) (lf 13490512069)) (node (lf 128108608413863) (lf 8117288049742616723476) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 112709673787531) (lf 3359091) (lf 8560289168072744091736) (lf 112709673787531)) (node (lf 1450033) (lf 1035951066443415636) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 639588116927201292) (lf 6107603027) (lf 6107603027)) (node (lf 16175177957) (lf 720658407778156566) (lf 16175177957) (lf 16175177957))) (node (node (lf 963870385950048390) (lf 1080981565829988359) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 101717107957911) (lf 1022401787203895308) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709622509721) (lf 828739301277106188) (lf 123709622509721) (lf 123709622509721)) (node (lf 16443547829) (lf 6494001596149522546714) (lf 16443547829) (lf 16443547829))) (node (node (lf 6375612439) (lf 98961684070446) (lf 6375612439) (lf 6375612439)) (node (lf 8523341871) (lf 1022439171270885398) (lf 8523341871) (lf 8523341871)) (node (lf 17114587351) (lf 7010483402019495477262) (lf 17114587351) (lf 17114587351)) (node (lf 3244301) (lf 972865486348320800) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1368199) (lf 3244369) (lf 8117423177522647384120) (lf 1368199)) (node (lf 12416524455) (lf 131953610063926) (lf 12416524455) (lf 12416524455)) (node (lf 1663171) (lf 138001460478012) (lf 1663171) (lf 1663171)) (node (lf 66527500738601) (lf 7010555462912068419604) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 2214731789) (lf 3408255) (lf 2214731789) (lf 2214731789)) (node (lf 3691421747) (lf 17046683732) (lf 3691421747) (lf 3691421747)) (node (lf 102762089264516544363790356) (lf 8191020978444014092300) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114718439) (lf 8191102048734865047574) (lf 17114718439) (lf 17114718439))) (node (node (lf 10805780629) (lf 15301927012) (lf 10805780629) (lf 10805780629)) (node (lf 9076626847213796245654) (lf 1022401787338113038) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610379350171) (lf 882782498147827724) (lf 122610379350171) (lf 122610379350171)) (node (lf 16577781943) (lf 8117396139432208695322) (lf 16577781943) (lf 16577781943))) (node (node (lf 10551960982613441822734) (lf 14362001454) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 4765294659) (lf 972862188551864346) (lf 4765294659) (lf 4765294659)) (node (lf 6510288977) (lf 7010591488410552565774) (lf 6510288977) (lf 6510288977)) (node (lf 3178789) (lf 747687702123823140) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1187973) (lf 3277145) (lf 1044939574134423612) (lf 1187973)) (node (lf 12550758539) (lf 123157785346106) (lf 12550758539) (lf 12550758539)) (node (lf 121509793849541) (lf 124807321092158) (lf 121509793849541) (lf 121509793849541)) (node (lf 909421) (lf 972858889278554132) (lf 909421) (lf 909421))) (node (node (lf 10134659219) (lf 9060384814) (lf 10134659219) (lf 10134659219)) (node (lf 33538930286629) (lf 126458467762266) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311441748119) (lf 6789095450437302304780) (lf 119311441748119) (lf 119311441748119)) (node (lf 132506990739632) (lf 972859988790181910) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 119859250946194) (lf 17046683653) (lf 119859250946194) (lf 119859250946194)) (node (lf 12416622761) (lf 792714904921833492) (lf 12416622761) (lf 12416622761)) (node (lf 6241869901) (lf 7231790287708884205582) (lf 6241869901) (lf 6241869901)) (node (lf 2056379) (lf 8191237158922709663770) (lf 2056379) (lf 2056379))) (node (node (lf 55528894308389) (lf 100067638165556) (lf 55528894308389) (lf 55528894308389)) (node (lf 125907840311491) (lf 1130507970812559392) (lf 125907840311491) (lf 125907840311491)) (node (lf 811075) (lf 8191327224318187470862) (lf 811075) (lf 811075)) (node (lf 3440943) (lf 8117423166527531106340) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1138821) (lf 3309881) (lf 8191345251910836518950) (lf 1138821)) (node (lf 1368103) (lf 9371981916323250487348) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 1022413883576811558) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074085041039229092) (lf 8117261028144852451348) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 11476787339) (lf 3539303) (lf 8191345265104976052286) (lf 11476787339)) (node (lf 1062946280693907596) (lf 126457528238156) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 122059348295822) (lf 127558583386192) (lf 122059348295822) (lf 122059348295822)) (node (lf 1859755) (lf 6051225692985136201750) (lf 1859755) (lf 1859755))) (node (node (lf 3691192343) (lf 13691297868) (lf 3691192343) (lf 3691192343)) (node (lf 1098979476296204436) (lf 131956831289446) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1777753) (lf 7010501415318493364236) (lf 1777753) (lf 1777753)) (node (lf 2056371) (lf 6789122479731647971354) (lf 2056371) (lf 2056371))) (node (node (lf 6241296397) (lf 117659287601196) (lf 6241296397) (lf 6241296397)) (node (lf 4094074925) (lf 82470016352278) (lf 4094074925) (lf 4094074925)) (node (lf 6376087639) (lf 6789095451536813932558) (lf 6376087639) (lf 6376087639)) (node (lf 3416479) (lf 792721500716531744) (lf 3416479) (lf 3416479)))) (node (node (node (lf 303109) (lf 3293509) (lf 8560262124484747264048) (lf 303109)) (node (lf 2751782949) (lf 1144014369366638646) (lf 2751782949) (lf 2751782949)) (node (lf 15638012101) (lf 124806381568048) (lf 15638012101) (lf 15638012101)) (node (lf 9076870068535266394278) (lf 7010501419716539875348) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 918813498284261508) (lf 3506547) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11216124826914795126800) (lf 1080989262411497556) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14698602707) (lf 8190993956846249820172) (lf 14698602707) (lf 14698602707)) (node (lf 15906676909) (lf 8191075027137100775446) (lf 15906676909) (lf 15906676909))) (node (node (lf 3825410071) (lf 14362001413) (lf 3825410071) (lf 3825410071)) (node (lf 101717107859607) (lf 1022413881831981068) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311374549144) (lf 8117396131735627300876) (lf 119311374549144) (lf 119311374549144)) (node (lf 8121147495) (lf 8191102050933888303130) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812127759) (lf 963870381587218478) (lf 1812127759) (lf 1812127759)) (node (lf 140200551866551) (lf 1130491477735243802) (lf 140200551866551) (lf 140200551866551)) (node (lf 53332690018385) (lf 8560009904213916385294) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326229) (lf 7969849211738563002400) (lf 3326229) (lf 3326229)))) (node (node (node (lf 204817) (lf 3375445) (lf 8117450199120411656248) (lf 204817)) (node (lf 15637749925) (lf 139650191573046) (lf 15637749925) (lf 15637749925)) (node (lf 14698504331) (lf 6644432956) (lf 14698504331) (lf 14698504331)) (node (lf 132506789404901) (lf 8191147083631627206676) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 5436088337) (lf 3539327) (lf 5436088337) (lf 5436088337)) (node (lf 3959840803) (lf 8486511197877514797142) (lf 3959840803) (lf 3959840803)) (node (lf 102762974726248130400518164) (lf 6124994649384040972300) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7584161873) (lf 792716003158392854) (lf 7584161873) (lf 7584161873))) (node (node (lf 14563942553) (lf 15436144742) (lf 14563942553) (lf 14563942553)) (node (lf 31339772813353) (lf 1022413881966198798) (lf 31339772813353) (lf 31339772813353)) (node (lf 122610245001371) (lf 990868890010124300) (lf 122610245001371) (lf 122610245001371)) (node (lf 8121147449) (lf 882790193923850266) (lf 8121147449) (lf 8121147449))) (node (node (lf 794657) (lf 15301640238) (lf 794657) (lf 794657)) (node (lf 14161600707) (lf 1022438072027676698) (lf 14161600707) (lf 14161600707)) (node (lf 123710025212121) (lf 78070694772750) (lf 123710025212121) (lf 123710025212121)) (node (lf 3309861) (lf 8191147092427720228900) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1253521) (lf 3391835) (lf 999907975236206652) (lf 1253521)) (node (lf 26941055082509) (lf 126456320278586) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793800333) (lf 1130525565012131902) (lf 121509793800333) (lf 121509793800333)) (node (lf 909387) (lf 7231979442191768993812) (lf 909387) (lf 909387))) (node (node (lf 10403111059) (lf 1105966) (lf 10403111059) (lf 10403111059)) (node (lf 93091568025198314593337364) (lf 139652607492186) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804250415303) (lf 7969687071156861091852) (lf 135804250415303) (lf 135804250415303)) (node (lf 974931) (lf 7969849206241004863510) (lf 974931) (lf 974931))) (node (node (lf 2214813709) (lf 1080958476085477420) (lf 2214813709) (lf 2214813709)) (node (lf 34638710399003) (lf 81370504724500) (lf 34638710399003) (lf 34638710399003)) (node (lf 6241820749) (lf 8191020979543525720078) (lf 6241820749) (lf 6241820749)) (node (lf 115457101795695841518534718) (lf 999883785980477466) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 88255274414891845003001860) (lf 112162266251316) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026930679425286276) (lf 1022435873407041568) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1859779) (lf 5903633724897170210836) (lf 1859779) (lf 1859779)) (node (lf 3244337) (lf 8560081975002093977638) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1138823) (lf 3440955) (lf 855780690384879664) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 12080578612) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973286983) (lf 1022421580158320678) (lf 5973286983) (lf 5973286983)) (node (lf 1892455) (lf 6125039689778361270292) (lf 1892455) (lf 1892455))) (node (node (lf 7453250302387237781643) (lf 3342697) (lf 990910671452045392) (lf 7453250302387237781643)) (node (lf 26941189316623) (lf 139651667968076) (lf 26941189316623) (lf 26941189316623)) (node (lf 1071978770662473870) (lf 1044959922616074328) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 9224444023323630321834) (lf 7010456384819777716246) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 100615582834835) (lf 123151745449991) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339772698647) (lf 139653412798566) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287332425) (lf 7010510422517748121612) (lf 53332287332425) (lf 53332287332425)) (node (lf 9224480056518695862450) (lf 7305631313796454940698) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10478164998020239933452) (lf 126455380754476) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 4228341815) (lf 1022425977131155478) (lf 4228341815) (lf 4228341815)) (node (lf 15101321435) (lf 7969687072256372719630) (lf 15101321435) (lf 15101321435)) (node (lf 3383707) (lf 828750296393383968) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1351813) (lf 3227975) (lf 855785088431390776) (lf 1351813)) (node (lf 3288670245) (lf 9371909859828724056118) (lf 3288670245) (lf 3288670245)) (node (lf 5167996995) (lf 124806918275128) (lf 5167996995) (lf 5167996995)) (node (lf 1908841) (lf 8560027921910960783380) (lf 1908841) (lf 1908841))) (node (node (lf 1171471) (lf 3424633) (lf 1171471) (lf 1171471)) (node (lf 132503030833321) (lf 126451891093588) (lf 132503030833321) (lf 132503030833321)) (node (lf 14698569875) (lf 6493920523659648335884) (lf 14698569875) (lf 14698569875)) (node (lf 8523751535) (lf 8117306065240637866006) (lf 8523751535) (lf 8523751535))) (node (node (lf 5972893717) (lf 14630838362) (lf 5972893717) (lf 5972893717)) (node (lf 100617327796375) (lf 1022424876948422668) (lf 100617327796375) (lf 100617327796375)) (node (lf 52233044189211) (lf 76971183144972) (lf 52233044189211) (lf 52233044189211)) (node (lf 8523800663) (lf 7010555466210603302938) (lf 8523800663) (lf 8523800663))) (node (node (lf 6375563279) (lf 1080966172666970158) (lf 6375563279) (lf 6375563279)) (node (lf 12819243169) (lf 1130504671874973722) (lf 12819243169) (lf 12819243169)) (node (lf 53332689952801) (lf 747675607495917582) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326231) (lf 990879885126402080) (lf 3326231) (lf 3326231)))) (node (node (node (lf 598041) (lf 3490133) (lf 8191345261806441168952) (lf 598041)) (node (lf 1400875) (lf 12482936890) (lf 1400875) (lf 1400875)) (node (lf 51132727140421) (lf 120952923586620) (lf 51132727140421) (lf 51132727140421)) (node (lf 132506789388489) (lf 7231952420594004721684) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11879456911) (lf 3342721) (lf 11879456911) (lf 11879456911)) (node (lf 12148170915) (lf 126458199326806) (lf 12148170915) (lf 12148170915)) (node (lf 48934106488855) (lf 7010438364923710062604) (lf 48934106488855) (lf 48934106488855)) (node (lf 111225344864161882050265136) (lf 828744798835245078) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 745499) (lf 16107044871) (lf 745499) (lf 745499)) (node (lf 94300641405253634983526424) (lf 1022435872199081998) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 9224362949183415074970) (lf 8191345237617185357836) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 8120901689) (lf 990876586591354906) (lf 8120901689) (lf 8120901689))) (node (node (lf 2617548835) (lf 16107044910) (lf 2617548835) (lf 2617548835)) (node (lf 55531042021443) (lf 1044959918455324698) (lf 55531042021443) (lf 55531042021443)) (node (lf 123709958095064) (lf 1044913185855340558) (lf 123709958095064) (lf 123709958095064)) (node (lf 3309863) (lf 7969822192339821985828) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1646745) (lf 3539291) (lf 990910671452045372) (lf 1646745)) (node (lf 90673421238059478307651596) (lf 1144016568390189114) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 990904631520952460) (lf 1022435875822960708) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 614443) (lf 8560145015501272629268) (lf 614443) (lf 614443))) (node (node (lf 14161240211) (lf 12080701492) (lf 14161240211) (lf 14161240211)) (node (lf 101716973740197) (lf 8855473106447699329120) (lf 101716973740197) (lf 101716973740197)) (node (lf 122609976631447) (lf 6125039685380314759180) (lf 122609976631447) (lf 122609976631447)) (node (lf 111830139851395718072385586) (lf 8191237156723686408214) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 4093861909) (lf 98967589650476) (lf 4093861909) (lf 4093861909)) (node (lf 94905178115550791936065562) (lf 1022425976996937748) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15034196186) (lf 6493929531958414721038) (lf 15034196186) (lf 15034196186)) (node (lf 1148555360443678942) (lf 8560262112390119358490) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 99517413499043) (lf 963869284357554228) (lf 99517413499043) (lf 99517413499043)) (node (lf 12027664485213765386246) (lf 1130525562998865952) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 107598678076773038304280644) (lf 675621311992741908) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3391797) (lf 8117396146029278461990) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335435) (lf 3244349) (lf 972874282441343024) (lf 1335435)) (node (lf 127005875314855) (lf 837769594302578742) (lf 127005875314855) (lf 127005875314855)) (node (lf 7047028805) (lf 1022435873809694758) (lf 7047028805) (lf 7047028805)) (node (lf 131407277777095) (lf 7010483405318030360596) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 3020038157) (lf 3457387) (lf 1044956066809086032) (lf 3020038157)) (node (lf 91277957880799342247591950) (lf 117655797940308) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 12396716473473078722576) (lf 5534662810227242549260) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 7584194605) (lf 8191048005539336503318) (lf 7584194605) (lf 7584194605))) (node (node (lf 819738705199775878) (lf 1106004) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 93696104730989123407757334) (lf 16845135932) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103972048106303450790821912) (lf 792710505600253964) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8121131061) (lf 8191075029336124031002) (lf 8121131061) (lf 8121131061))) (node (node (lf 4228128795) (lf 11543707692) (lf 4228128795) (lf 4228128795)) (node (lf 8523341883) (lf 990874388038123542) (lf 8523341883) (lf 8523341883)) (node (lf 17114603743) (lf 6125039686479826386958) (lf 17114603743) (lf 17114603743)) (node (lf 3260681) (lf 855771894291857440) (lf 3260681) (lf 3260681)))) (node (node (node (lf 319495) (lf 3440973) (lf 990893079265771576) (lf 319495)) (node (lf 7046832169) (lf 1026920778652483638) (lf 7046832169) (lf 7046832169)) (node (lf 1679563) (lf 1022435875017654328) (lf 1679563) (lf 1679563)) (node (lf 57731273498665) (lf 7231871355800711905300) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1140973581) (lf 3219847) (lf 1140973581) (lf 1140973581)) (node (lf 16174686377) (lf 16107044948) (lf 16174686377) (lf 16174686377)) (node (lf 51133264076821) (lf 7231790286609372577804) (lf 51133264076821) (lf 51133264076821)) (node (lf 8523735087) (lf 7010510428015306260502) (lf 8523735087) (lf 8523735087))) (node (node (lf 10268893333) (lf 15033491552) (lf 10268893333) (lf 10268893333)) (node (lf 135801968320663) (lf 1022438071088152588) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584816600607743361050) (lf 1044912086343712780) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 17114783975) (lf 8560081968405024210970) (lf 17114783975) (lf 17114783975))) (node (node (lf 6375858199) (lf 13690830894) (lf 6375858199) (lf 6375858199)) (node (lf 12752191648) (lf 855768598240018458) (lf 12752191648) (lf 12752191648)) (node (lf 53332555800609) (lf 8117360104038119899150) (lf 53332555800609) (lf 53332555800609)) (node (lf 3522845) (lf 8191327234213792120864) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1187975) (lf 3490135) (lf 104458973855804) (lf 1187975)) (node (lf 11611234467) (lf 8855419042361449857082) (lf 11611234467) (lf 11611234467)) (node (lf 100344827939109294114947140) (lf 124809468690492) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8855486620552901755048) (lf 8560117993903508357140) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1204243) (lf 11543085061) (lf 1204243) (lf 1204243)) (node (lf 12282388627) (lf 139652339056726) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215052822) (lf 8191029985643268849676) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1085498367919587504) (lf 8191183113528157863958) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 120409073868947) (lf 1089656) (lf 120409073868947) (lf 120409073868947)) (node (lf 101717107974313) (lf 1022401787740766228) (lf 101717107974313) (lf 101717107974313)) (node (lf 53332555817037) (lf 5903624714399380570126) (lf 53332555817037) (lf 53332555817037)) (node (lf 1007707) (lf 7969849208440028119066) (lf 1007707) (lf 1007707))) (node (node (lf 12013854883) (lf 17046683694) (lf 12013854883) (lf 12013854883)) (node (lf 97926681079912863791333380) (lf 1022418281220735008) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709958062240) (lf 8191210130727875624974) (lf 123709958062240) (lf 123709958062240)) (node (lf 3457325) (lf 972867685371576356) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1006739467) (lf 3391845) (lf 1044956066809086012) (lf 1006739467)) (node (lf 95119232770189) (lf 117661435084876) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062970472097415308) (lf 124807857963078) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2056429) (lf 999880487445594132) (lf 2056429) (lf 2056429))) (node (node (lf 5704687637) (lf 12214902838) (lf 5704687637) (lf 5704687637)) (node (lf 134702591025317) (lf 139653010145376) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804653068439) (lf 7010483400919983849484) (lf 135804653068439) (lf 135804653068439)) (node (lf 2007251) (lf 1044917583902015510) (lf 2007251) (lf 2007251))) (node (node (lf 6241624091) (lf 8855274919476792344620) (lf 6241624091) (lf 6241624091)) (node (lf 1126004372998078634) (lf 1022439171136667668) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1826911) (lf 675618014800035854) (lf 1826911) (lf 1826911)) (node (lf 9408965512754617893054) (lf 6789140497428692369440) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 125905692598437) (lf 9371954894725486215220) (lf 125905692598437) (lf 125905692598437)) (node (lf 12027736550504384708614) (lf 1022418281489170468) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 134706081112293) (lf 8191029990041315360788) (lf 134706081112293) (lf 134706081112293)) (node (lf 3408183) (lf 999890383050080294) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 548875) (lf 3211577) (lf 8560145025396877279270) (lf 548875)) (node (lf 8412526037914533249156) (lf 8855473082258443518004) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15503777987) (lf 1022435873675477028) (lf 15503777987) (lf 15503777987)) (node (lf 128108474179749) (lf 7010456383720266088468) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 11476770955) (lf 3408231) (lf 8117540274411494113342) (lf 11476770955)) (node (lf 792728653582860428) (lf 1026932873280389196) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040648847) (lf 124809065988176) (lf 16040648847) (lf 16040648847)) (node (lf 1958091) (lf 8191345242015231868948) (lf 1958091) (lf 1958091))) (node (node (lf 98966046916740) (lf 12483354682) (lf 98966046916740) (lf 98966046916740)) (node (lf 1098979476296319124) (lf 15301804132) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9076770979996205891734) (lf 8191075021639542636556) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023603) (lf 8560289131788860375062) (lf 2023603) (lf 2023603))) (node (node (lf 6241394701) (lf 94566053740588) (lf 6241394701) (lf 6241394701)) (node (lf 33539064504365) (lf 1022407285433204758) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510338135) (lf 5903651735997144842254) (lf 6510338135) (lf 6510338135)) (node (lf 211114689167456) (lf 8560036935707285307424) (lf 211114689167456) (lf 211114689167456)))) (node (node (node (lf 7158066364012550996100) (lf 3195205) (lf 7969876242132420296752) (lf 7158066364012550996100)) (node (lf 1035927981128999046) (lf 963870381587464246) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 14564270279) (lf 124806381404208) (lf 14564270279) (lf 14564270279)) (node (lf 131407143297191) (lf 8191075026037589147668) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112711552835723) (lf 3391859) (lf 8560289170271767347292) (lf 112711552835723)) (node (lf 26941189365801) (lf 1080987063388209236) (lf 26941189365801) (lf 26941189365801)) (node (lf 5704933443) (lf 7010402336126691033100) (lf 5704933443) (lf 5704933443)) (node (lf 16175177933) (lf 7010483406417541988374) (lf 16175177933) (lf 16175177933))) (node (node (lf 1253401) (lf 1080981567373705302) (lf 1253401) (lf 1253401)) (node (lf 105015777091751) (lf 1022405085738827788) (lf 105015777091751) (lf 105015777091751)) (node (lf 123159866687688) (lf 7231952416195958210572) (lf 123159866687688) (lf 123159866687688)) (node (lf 16443539636) (lf 6789149501329412243482) (lf 16443539636) (lf 16443539636))) (node (node (lf 4228128783) (lf 1080962874132037678) (lf 4228128783) (lf 4228128783)) (node (lf 12819325111) (lf 1130525562327777302) (lf 12819325111) (lf 12819325111)) (node (lf 1144037465621479638) (lf 720654011073822734) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3178773) (lf 990879885126238240) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1630343) (lf 3260753) (lf 8191210153817619808312) (lf 1630343)) (node (lf 15637749927) (lf 9372026953419035902006) (lf 15637749927) (lf 15637749927)) (node (lf 1794251) (lf 107758783856700) (lf 1794251) (lf 1794251)) (node (lf 108807456308923179341512744) (lf 792714903646765076) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 3288473613) (lf 3441023) (lf 3288473613) (lf 3288473613)) (node (lf 3959857203) (lf 8855419057754612645974) (lf 3959857203) (lf 3959857203)) (node (lf 102762974726248130400632852) (lf 8559955859918876213260) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1958119) (lf 8560036930209727168534) (lf 1958119) (lf 1958119))) (node (node (lf 12416393365) (lf 1080990363466727526) (lf 12416393365) (lf 12416393365)) (node (lf 9076653869361651826838) (lf 1130488178395004942) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733439131) (lf 8191237151226128269324) (lf 121510733439131) (lf 121510733439131)) (node (lf 16577650871) (lf 8191183115727181119514) (lf 16577650871) (lf 16577650871))) (node (node (lf 1318945) (lf 14630469678) (lf 1318945) (lf 1318945)) (node (lf 13356277955) (lf 1022435873004388378) (lf 13356277955) (lf 13356277955)) (node (lf 53332287299617) (lf 8117396132835138928654) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195173) (lf 792723698397610020) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1253509) (lf 3293529) (lf 972885277557686332) (lf 1253509)) (node (lf 837764100167843978) (lf 9371954898024021098554) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 112713566560397) (lf 972881979761164350) (lf 112713566560397) (lf 112713566560397)) (node (lf 893003) (lf 990873288056471572) (lf 893003) (lf 893003))) (node (node (lf 10403094675) (lf 131948911902727) (lf 10403094675) (lf 10403094675)) (node (lf 33538930286613) (lf 131956025983066) (lf 33538930286613) (lf 33538930286613)) (node (lf 122610110881991) (lf 693631312455745548) (lf 122610110881991) (lf 122610110881991)) (node (lf 958547) (lf 990874387568099350) (lf 958547) (lf 958547))) (node (node (lf 119859250946186) (lf 17046741118) (lf 119859250946186) (lf 119859250946186)) (node (lf 12416622745) (lf 1022413882368851988) (lf 12416622745) (lf 12416622745)) (node (lf 53332555767885) (lf 666610815545278478) (lf 53332555767885) (lf 53332555767885)) (node (lf 2089087) (lf 8191246166121964421146) (lf 2089087) (lf 2089087))) (node (node (lf 55528894341157) (lf 8264979113515059462196) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907840344261) (lf 1022424878290599968) (lf 125907840344261) (lf 125907840344261)) (node (lf 811043) (lf 8191345238716696985614) (lf 811043) (lf 811043)) (node (lf 3457327) (lf 8191210142822503530532) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204357) (lf 3326265) (lf 828759092486406192) (lf 1204357)) (node (lf 56628003266595) (lf 1080962874669400116) (lf 56628003266595) (lf 56628003266595)) (node (lf 1646665) (lf 1022418281623388198) (lf 1646665) (lf 1646665)) (node (lf 8707908163813707907236) (lf 8191048004439824875540) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 13624270987) (lf 3178857) (lf 1044942872669454404) (lf 13624270987)) (node (lf 1062944631225090188) (lf 1080976068808933452) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130855441318030) (lf 990910671921840216) (lf 130855441318030) (lf 130855441318030)) (node (lf 2056395) (lf 6493947550754970746902) (lf 2056395) (lf 2056395))) (node (node (lf 5838675991) (lf 13691314252) (lf 5838675991) (lf 5838675991)) (node (lf 1499191) (lf 9372026979807314968678) (lf 1499191) (lf 1499191)) (node (lf 53332287348821) (lf 738667310071709708) (lf 53332287348821) (lf 53332287348821)) (node (lf 1859795) (lf 720660606801412122) (lf 1859795) (lf 1859795))) (node (node (lf 6241624085) (lf 119858310889516) (lf 6241624085) (lf 6241624085)) (node (lf 1423171021246464044) (lf 124804636573718) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 8523604059) (lf 693632411967373326) (lf 8523604059) (lf 8523604059)) (node (lf 3449251) (lf 8117360113933724549152) (lf 3449251) (lf 3449251)))) (node (node (node (lf 565253) (lf 3342661) (lf 8191345257408394657840) (lf 565253)) (node (lf 3288670247) (lf 8265105215404137693238) (lf 3288670247) (lf 3288670247)) (node (lf 15638143177) (lf 1022435874480783408) (lf 15638143177) (lf 15638143177)) (node (lf 8781695141208057757862) (lf 738671708118220820) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 7527046280383705464964) (lf 3539315) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11216124826914795094032) (lf 125352379449428) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14430134467) (lf 5534689831825006821388) (lf 14430134467) (lf 14430134467)) (node (lf 15906480301) (lf 8560009908611962896406) (lf 15906480301) (lf 15906480301))) (node (node (lf 5972893719) (lf 14362386518) (lf 5972893719) (lf 5972893719)) (node (lf 135802102669479) (lf 1022418279878557708) (lf 135802102669479) (lf 135802102669479)) (node (lf 1008925627905540248) (lf 8560117989505461846028) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8121147479) (lf 8560036932408750424090) (lf 8121147479) (lf 8121147479))) (node (node (lf 4228079639) (lf 1008906378532012078) (lf 4228079639) (lf 4228079639)) (node (lf 139650796044470) (lf 1022407285701640218) (lf 139650796044470) (lf 139650796044470)) (node (lf 6510338137) (lf 738668408241160206) (lf 6510338137) (lf 6510338137)) (node (lf 3162391) (lf 8117423164328507850784) (lf 3162391) (lf 3162391)))) (node (node (node (lf 335889) (lf 3391829) (lf 990893079265935416) (lf 335889)) (node (lf 12416589993) (lf 918836586618650682) (lf 12416589993) (lf 12416589993)) (node (lf 1679437) (lf 15234367548) (lf 1679437) (lf 1679437)) (node (lf 128108608659657) (lf 8560081965106489327636) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 5436219409) (lf 3178881) (lf 5436219409) (lf 5436219409)) (node (lf 3959840787) (lf 8855446079352376918102) (lf 3959840787) (lf 3959840787)) (node (lf 1761367) (lf 6493929530858903093260) (lf 1761367) (lf 1761367)) (node (lf 7584161841) (lf 8117360108436166410262) (lf 7584161841) (lf 7584161841))) (node (node (lf 14564139161) (lf 1144040758250029158) (lf 14564139161) (lf 14564139161)) (node (lf 66524279136309) (lf 78071969841166) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956933029675210) (lf 1044912086343876620) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 66528440164409) (lf 891797393312808986) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 15100813465) (lf 1080990361923141678) (lf 15100813465) (lf 15100813465)) (node (lf 14161633475) (lf 1130524463084568602) (lf 14161633475) (lf 14161633475)) (node (lf 123710025212065) (lf 972855590743670798) (lf 123710025212065) (lf 123710025212065)) (node (lf 3326245) (lf 828752495416639524) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1384593) (lf 3440987) (lf 118753162035260) (lf 1384593)) (node (lf 33538393350157) (lf 131953878499386) (lf 33538393350157) (lf 33538393350157)) (node (lf 130305886822541) (lf 1044959920871243838) (lf 130305886822541) (lf 130305886822541)) (node (lf 909355) (lf 7969849205141493235732) (lf 909355) (lf 909355))) (node (node (lf 12013723795) (lf 139647037456430) (lf 12013723795) (lf 12013723795)) (node (lf 93091568007182266614972436) (lf 8486529217773582450784) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 119311441649815) (lf 8117261023746805940236) (lf 119311441649815) (lf 119311441649815)) (node (lf 974899) (lf 8117423158830949711894) (lf 974899) (lf 974899))) (node (node (lf 4093911067) (lf 11543101484) (lf 4093911067) (lf 4093911067)) (node (lf 94905178124558541550665770) (lf 124804502355988) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123709890977997) (lf 5682272792713718054926) (lf 123709890977997) (lf 123709890977997)) (node (lf 140204310388927) (lf 1044919782925271066) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 88255274414894044227608580) (lf 1008905279020630068) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1026932878448541828) (lf 1022438072430329888) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1859747) (lf 6051207677487115059220) (lf 1859747) (lf 1859747)) (node (lf 3260721) (lf 828753594928267302) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 1204359) (lf 3473723) (lf 882802288551755824) (lf 1204359)) (node (lf 88859811120685952419553286) (lf 1144013269855305780) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7047028807) (lf 1022424878693253158) (lf 7047028807) (lf 7047028807)) (node (lf 57731273252903) (lf 6493974571253223391252) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1155085) (lf 3359083) (lf 999917870841004112) (lf 1155085)) (node (lf 34637904994319) (lf 1026938369496236116) (lf 34637904994319) (lf 34637904994319)) (node (lf 62127843418185) (lf 1044959922884509788) (lf 62127843418185) (lf 62127843418185)) (node (lf 1941613) (lf 693636811356061718) (lf 1941613) (lf 1941613))) (node (node (lf 118207768879251) (lf 123154362794068) (lf 118207768879251) (lf 118207768879251)) (node (lf 34638307581975) (lf 16107110512) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769429) (lf 8191102043237306908684) (lf 66526963769429) (lf 66526963769429)) (node (lf 2007157) (lf 720660608143589402) (lf 2007157) (lf 2007157))) (node (node (lf 10478164998019837231116) (lf 9371981911925203976236) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 69823216705591) (lf 124804636737558) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202833862875) (lf 8117261024846317568014) (lf 140202833862875) (lf 140202833862875)) (node (lf 3178761) (lf 7969822190140798730272) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1613957) (lf 3260743) (lf 882806686598266936) (lf 1613957)) (node (lf 3825541157) (lf 119858981978166) (lf 3825541157) (lf 3825541157)) (node (lf 6107537483) (lf 1022421581366280248) (lf 6107537483) (lf 6107537483)) (node (lf 62129454243941) (lf 6789149498030877360148) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 3154255887) (lf 3449251) (lf 3154255887) (lf 3154255887)) (node (lf 11879686289) (lf 15435874388) (lf 11879686289) (lf 11879686289)) (node (lf 981902380672499858) (lf 6789068428839538032652) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7584210991) (lf 8191093041535610290198) (lf 7584210991) (lf 7584210991))) (node (node (lf 3825475609) (lf 1026943869403299936) (lf 3825475609) (lf 3825475609)) (node (lf 105015642742935) (lf 1022425976460066828) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584825608357357961290) (lf 972854491232043020) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8523800631) (lf 792718202181648410) (lf 8523800631) (lf 8523800631))) (node (node (lf 6375858203) (lf 102262634922030) (lf 6375858203) (lf 6375858203)) (node (lf 12416589985) (lf 84669039607834) (lf 12416589985) (lf 12416589985)) (node (lf 6510338081) (lf 792711603769704462) (lf 6510338081) (lf 6510338081)) (node (lf 3375389) (lf 999887084515360800) (lf 3375389) (lf 3375389)))) (node (node (node (lf 598057) (lf 3359063) (lf 8560289150480558047288) (lf 598057)) (node (lf 3154485291) (lf 963872582892437562) (lf 3154485291) (lf 3154485291)) (node (lf 44535388872717) (lf 124809334456380) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789388457) (lf 828743700665794580) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10805715085) (lf 918828887084204039) (lf 10805715085) (lf 10805715085)) (node (lf 12148170899) (lf 131955757547606) (lf 12148170899) (lf 12148170899)) (node (lf 52232641372183) (lf 675616915288408076) (lf 52232641372183) (lf 52232641372183)) (node (lf 132507192074417) (lf 7010591492808599076886) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3959644171) (lf 16107233392) (lf 3959644171) (lf 3959644171)) (node (lf 11511308765289750265880) (lf 1022438071222370318) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9224371956382669815962) (lf 8560280119092047478796) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 66527500640313) (lf 999883785980313626) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 11208532131) (lf 1144046255204073518) (lf 11208532131) (lf 11208532131)) (node (lf 46734412161093) (lf 1130531060154433562) (lf 46734412161093) (lf 46734412161093)) (node (lf 1013431976714764448) (lf 855761999895183374) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3326247) (lf 8117396144929766834212) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1646761) (lf 3318163) (lf 999917870841004092) (lf 1646761)) (node (lf 90673421238057828838834188) (lf 139650460008506) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1062962225558880396) (lf 1022438074846249028) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 109412288176133264657432618) (lf 882786896194338836) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 7748434236364146507923) (lf 100064484294710) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740181) (lf 126458870415456) (lf 101716973740181) (lf 101716973740181)) (node (lf 118211661586583) (lf 6493974566855176880140) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023669) (lf 8191246163922941165590) (lf 2023669) (lf 2023669))) (node (node (lf 6241345557) (lf 9371756731943835041836) (lf 6241345557) (lf 6241345557)) (node (lf 94905178124557991190806554) (lf 124804502519828) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123160135155916) (lf 6789077437138304417806) (lf 123160135155916) (lf 123160135155916)) (node (lf 1148555360443678910) (lf 8191345245313766752282) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 125905692565667) (lf 117659824472116) (lf 125905692565667) (lf 125905692565667)) (node (lf 12027736542807803314182) (lf 1044959918857977888) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 107598678076773038304280612) (lf 7010438369321756573716) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3424565) (lf 855775192826740774) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597579) (lf 3326269) (lf 990888681219260464) (lf 1597579)) (node (lf 127005875298467) (lf 102266795671606) (lf 127005875298467) (lf 127005875298467)) (node (lf 5973352521) (lf 1022438072832983078) (lf 5973352521) (lf 5973352521)) (node (lf 131407277777063) (lf 7231844334202947633172) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 5167521805) (lf 3285391) (lf 1044957166320730192) (lf 5167521805)) (node (lf 91277957943850287122169870) (lf 14362001492) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 101553901350691461164236816) (lf 5682236762817187397644) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7315693645) (lf 8559982887014198624278) (lf 7315693645) (lf 7315693645))) (node (node (lf 963853893275631750) (lf 1008923973335646294) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 93696104730988573316399126) (lf 1022395190134030348) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103972048137830297584074776) (lf 8117360102938608271372) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 7852564565) (lf 8560009910810986151962) (lf 7852564565) (lf 7852564565))) (node (node (lf 6375612443) (lf 1144008871808794668) (lf 6375612443) (lf 6375612443)) (node (lf 4228309039) (lf 1022438071759241238) (lf 4228309039) (lf 4228309039)) (node (lf 14967070935) (lf 6493974567954688507918) (lf 14967070935) (lf 14967070935)) (node (lf 3293449) (lf 882793492458733600) (lf 3293449) (lf 3293449)))) (node (node (node (lf 581639) (lf 3457357) (lf 999900278654730296) (lf 581639)) (node (lf 7046897705) (lf 125356540198966) (lf 7046897705) (lf 7046897705)) (node (lf 13758980291) (lf 1044959920468590648) (lf 13758980291) (lf 13758980291)) (node (lf 66528037642343) (lf 7969741118750436147220) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 2214731791) (lf 3416479) (lf 2214731791) (lf 2214731791)) (node (lf 16174686353) (lf 1144046255204073556) (lf 16174686353) (lf 16174686353)) (node (lf 48933972254741) (lf 666609716033650700) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175194343) (lf 747680006884605974) (lf 16175194343) (lf 16175194343))) (node (node (lf 10805780631) (lf 1080989262411497479) (lf 10805780631) (lf 10805780631)) (node (lf 7010591510958326464662) (lf 1022439170599796748) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825607806998102042) (lf 7969849200743446724620) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17114783959) (lf 828746997858500634) (lf 17114783959) (lf 17114783959))) (node (node (lf 6375858191) (lf 688174) (lf 6375858191) (lf 6375858191)) (node (lf 12752126112) (lf 1130507970409906202) (lf 12752126112) (lf 12752126112)) (node (lf 6510321745) (lf 8191147080333092323342) (lf 6510321745) (lf 6510321745)) (node (lf 3408159) (lf 8191345248612301635616) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1253511) (lf 3539287) (lf 972881979022753852) (lf 1253511)) (node (lf 12550774955) (lf 981886981401952314) (lf 12550774955) (lf 12550774955)) (node (lf 100344827939109294114947084) (lf 127550328954940) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1049465172316979368) (lf 855765297222090772) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1543675923) (lf 11543814188) (lf 1543675923) (lf 1543675923)) (node (lf 12550824099) (lf 123159932829786) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038389123694614) (lf 5903651734897633214476) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1085498367919587504) (lf 855766396733718550) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 120409073868939) (lf 983047) (lf 120409073868939) (lf 120409073868939)) (node (lf 101717107974297) (lf 1022405086275698708) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510321755) (lf 6124985643284297842702) (lf 6510321755) (lf 6510321755)) (node (lf 1007675) (lf 8117423161029972967450) (lf 1007675) (lf 1007675))) (node (node (lf 8338730055520019054755) (lf 819754093865517108) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926681115941660810297348) (lf 87967574491168) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709823844512) (lf 8191237152325639897102) (lf 123709823844512) (lf 123709823844512)) (node (lf 3506477) (lf 990882084149493796) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1812045835) (lf 3424613) (lf 1044957166320730172) (lf 1812045835)) (node (lf 97318390243469) (lf 119860458373196) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966939847) (lf 1022435875957178438) (lf 14966939847) (lf 14966939847)) (node (lf 1941707) (lf 1044916484390387732) (lf 1941707) (lf 1941707))) (node (node (lf 83418980840614172431630340) (lf 12214919222) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702591025301) (lf 126459138850916) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116066455) (lf 7231844329804901122060) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007219) (lf 8117540252421261557782) (lf 2007219) (lf 2007219))) (node (node (lf 2214764557) (lf 837764096744439852) (lf 2214764557) (lf 2214764557)) (node (lf 1126004372998078618) (lf 1044959918052671508) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332690034775) (lf 7969669057857863204878) (lf 53332690034775) (lf 53332690034775)) (node (lf 8523817073) (lf 738678303845810208) (lf 8523817073) (lf 8523817073))) (node (node (lf 125906229469349) (lf 8486529193584326639668) (lf 125906229469349) (lf 125906229469349)) (node (lf 118210990497987) (lf 90166597746724) (lf 118210990497987) (lf 118210990497987)) (node (lf 130307766132933) (lf 5903651739295679725588) (lf 130307766132933) (lf 130307766132933)) (node (lf 3424567) (lf 1044926379994873894) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 548899) (lf 3227961) (lf 1044926379995037734) (lf 548899)) (node (lf 8412526040113556504708) (lf 1035926878395613236) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023044291) (lf 1022439172210409508) (lf 127008023044291) (lf 127008023044291)) (node (lf 134705543946405) (lf 693635711844433940) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 13624254603) (lf 3424615) (lf 8191327250706466537534) (lf 13624254603)) (node (lf 1062946280693907620) (lf 8855473095452583051340) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040845455) (lf 124809334456400) (lf 16040845455) (lf 16040845455)) (node (lf 1958059) (lf 8560280123490093989908) (lf 1958059) (lf 1958059))) (node (node (lf 98966248267908) (lf 1026932871938015239) (lf 98966248267908) (lf 98966248267908)) (node (lf 9002839869819446395028) (lf 1144039658134372452) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061472918) (lf 8560009903114404757516) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056419) (lf 6051252716781923729434) (lf 2056419) (lf 2056419))) (node (node (lf 6241624097) (lf 11543412780) (lf 6241624097) (lf 6241624097)) (node (lf 4094124085) (lf 1022408384944848918) (lf 4094124085) (lf 4094124085)) (node (lf 8523620447) (lf 6125012664882062114830) (lf 8523620447) (lf 8523620447)) (node (lf 3162371) (lf 792721499374354464) (lf 3162371) (lf 3162371)))) (node (node (node (lf 106501) (lf 3227973) (lf 990888681219424304) (lf 106501)) (node (lf 1035927981061849222) (lf 1008906378532257846) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15638012103) (lf 138000520937520) (lf 15638012103) (lf 15638012103)) (node (lf 135805189808295) (lf 8560009907512451268628) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 112711552868493) (lf 3424627) (lf 112711552868493) (lf 112711552868493)) (node (lf 62125695688749) (lf 15033172052) (lf 62125695688749) (lf 62125695688749)) (node (lf 5704933395) (lf 639588118269378572) (lf 5704933395) (lf 5704933395)) (node (lf 16175177901) (lf 720658409120333846) (lf 16175177901) (lf 16175177901))) (node (node (lf 1677910037) (lf 117655797940229) (lf 1677910037) (lf 1677910037)) (node (lf 105015777091735) (lf 1022407284762116108) (lf 105015777091735) (lf 105015777091735)) (node (lf 1008925627905540248) (lf 828739302619283468) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2023543) (lf 747682204565684250) (lf 2023543) (lf 2023543))) (node (node (lf 6375612431) (lf 12080021550) (lf 6375612431) (lf 6375612431)) (node (lf 17114325179) (lf 1044959918186889238) (lf 17114325179) (lf 17114325179)) (node (lf 1843297) (lf 8117288046444081840142) (lf 1843297) (lf 1843297)) (node (lf 3195157) (lf 999887084515196960) (lf 3195157) (lf 3195157)))) (node (node (node (lf 204807) (lf 3293521) (lf 882806687403638840) (lf 204807)) (node (lf 11879653541) (lf 12214796342) (lf 11879653541) (lf 11879653541)) (node (lf 1663115) (lf 124807723647036) (lf 1663115) (lf 1663115)) (node (lf 108807751456828358694338600) (lf 7969786154746709934100) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5435957261) (lf 3473791) (lf 5435957261) (lf 5435957261)) (node (lf 3959873587) (lf 981902374564741206) (lf 3959873587) (lf 3959873587)) (node (lf 102762974708232082422267924) (lf 5682272791614206427148) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2089199) (lf 792716001816215574) (lf 2089199) (lf 2089199))) (node (node (lf 14563877013) (lf 126452897874022) (lf 14563877013) (lf 14563877013)) (node (lf 9076653868811560468630) (lf 1022405085873045518) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733373595) (lf 8560172032700990390284) (lf 121510733373595) (lf 121510733373595)) (node (lf 1144050110474928310) (lf 8560117997202043240474) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 270361) (lf 15033172014) (lf 270361) (lf 270361)) (node (lf 13624713411) (lf 1130522264061280282) (lf 13624713411) (lf 13624713411)) (node (lf 6510288929) (lf 8191183109130111352846) (lf 6510288929) (lf 6510288929)) (node (lf 3227941) (lf 7010555471708161441828) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1384581) (lf 3342681) (lf 990899676335603772) (lf 1384581)) (node (lf 1417261) (lf 1026922977675739194) (lf 1417261) (lf 1417261)) (node (lf 121509793849485) (lf 1022435875420307518) (lf 121509793849485) (lf 121509793849485)) (node (lf 892971) (lf 999880487445430292) (lf 892971) (lf 892971))) (node (node (lf 12013707411) (lf 9060679726) (lf 12013707411) (lf 12013707411)) (node (lf 31339638464533) (lf 9372026973210245202010) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804653084887) (lf 7010456379322219577356) (lf 135804653084887) (lf 135804653084887)) (node (lf 958515) (lf 999881586957058070) (lf 958515) (lf 958515))) (node (node (lf 981886983751221386) (lf 17046683655) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 833265998702641304) (lf 828743701940862996) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6510321749) (lf 7969660050658608447502) (lf 6510321749) (lf 6510321749)) (node (lf 8523735135) (lf 972862187813601306) (lf 8523735135) (lf 8523735135))) (node (node (lf 88253503491431971867082756) (lf 8855274923874838855732) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 918844288368394372) (lf 1022425977802244128) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1876195) (lf 8560289127390813863950) (lf 1876195) (lf 1876195)) (node (lf 3522863) (lf 8191345250811324891172) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 8117396151526836600880) (lf 1335429)) (node (lf 56628540203047) (lf 131953475846196) (lf 56628540203047) (lf 56628540203047)) (node (lf 4899528773) (lf 91266109374502) (lf 4899528773) (lf 4899528773)) (node (lf 9003056068993060733092) (lf 8559982885914686996500) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 11476885643) (lf 3211625) (lf 8117540277710028996676) (lf 11476885643)) (node (lf 1062946280693858444) (lf 131955086458956) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130856783528078) (lf 1022438076188426328) (lf 130856783528078) (lf 130856783528078)) (node (lf 2056363) (lf 6789095455934860443670) (lf 2056363) (lf 2056363))) (node (node (lf 5838921751) (lf 117656670355540) (lf 5838921751) (lf 5838921751)) (node (lf 34638441930791) (lf 15436021862) (lf 34638441930791) (lf 34638441930791)) (node (lf 66526426882133) (lf 8191093036038052151308) (lf 66526426882133) (lf 66526426882133)) (node (lf 1859763) (lf 7010483408616565243930) (lf 1859763) (lf 1859763))) (node (node (lf 6241624077) (lf 123156845821996) (lf 6241624077) (lf 6241624077)) (node (lf 1564735) (lf 1022421579084578838) (lf 1564735) (lf 1564735)) (node (lf 8523604055) (lf 7010456380421731205134) (lf 8523604055) (lf 8523604055)) (node (lf 3514795) (lf 8191147090228696973344) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1155205) (lf 3162439) (lf 8560280138883256778800) (lf 1155205)) (node (lf 3825541159) (lf 963870383869182006) (lf 3825541159) (lf 3825541159)) (node (lf 1044953874296258756) (lf 1044959919931719728) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 9076843046387410583718) (lf 7969732111551181389844) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 918828891447050372) (lf 3252619) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11216124826914660876304) (lf 15301640276) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14430134419) (lf 5682263784414951669772) (lf 14430134419) (lf 14430134419)) (node (lf 1957999) (lf 6789140491931134230550) (lf 1957999) (lf 1957999))) (node (node (lf 2214797333) (lf 14362402902) (lf 2214797333) (lf 2214797333)) (node (lf 135802102669463) (lf 76972458213388) (lf 135802102669463) (lf 135802102669463)) (node (lf 123159866572952) (lf 855760899175579660) (lf 123159866572952) (lf 123159866572952)) (node (lf 8121147447) (lf 6789194537325686030362) (lf 8121147447) (lf 8121147447))) (node (node (lf 6375563287) (lf 100063611633710) (lf 6375563287) (lf 6375563287)) (node (lf 12819308721) (lf 1022408385213284378) (lf 12819308721) (lf 12819308721)) (node (lf 53332690018337) (lf 8191093037137563779086) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211543) (lf 8191210140623480274976) (lf 3211543) (lf 3211543)))) (node (node (node (lf 598033) (lf 3424597) (lf 8117540271112959230008) (lf 598033)) (node (lf 15637815465) (lf 112162668904506) (lf 15637815465) (lf 15637815465)) (node (lf 44535388921925) (lf 118753900298300) (lf 44535388921925) (lf 44535388921925)) (node (lf 132506789404873) (lf 828743699323617300) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9731956877) (lf 3211649) (lf 9731956877) (lf 9731956877)) (node (lf 12282405043) (lf 123159664394326) (lf 12282405043) (lf 12282405043)) (node (lf 52232775721031) (lf 6789077436038792790028) (lf 52232775721031) (lf 52232775721031)) (node (lf 62129454063665) (lf 8191147084731138834454) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1269787) (lf 16107044869) (lf 1269787) (lf 1269787)) (node (lf 66524279119913) (lf 1022424877082640398) (lf 66524279119913) (lf 66524279119913)) (node (lf 9224371956933029675162) (lf 8117540246923703418892) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8121032793) (lf 84667764539418) (lf 8121032793) (lf 8121032793))) (node (node (lf 15100813457) (lf 15435874350) (lf 15100813457) (lf 15100813457)) (node (lf 8338874188302428700867) (lf 1022439171539320858) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025179297) (lf 990869989521588238) (lf 123710025179297) (lf 123710025179297)) (node (lf 3162407) (lf 7010591500505180471332) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1646737) (lf 3473755) (lf 122052099571772) (lf 1646737)) (node (lf 33538124849165) (lf 9372026955618059157562) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306960629901) (lf 1022425980218163268) (lf 130306960629901) (lf 130306960629901)) (node (lf 811083) (lf 8117423157731438084116) (lf 811083) (lf 811083))) (node (node (lf 14161207443) (lf 819754097153851444) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025196665124454420) (lf 8855464099248444571744) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804250415255) (lf 8191048000041778364428) (lf 135804250415255) (lf 135804250415255)) (node (lf 811059) (lf 8191210135125922136086) (lf 811059) (lf 811059))) (node (node (lf 6241394715) (lf 8264952087519248678956) (lf 6241394715) (lf 6241394715)) (node (lf 94905178124558541550665754) (lf 1022421578950361108) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123160135155916) (lf 5903633721598635327502) (lf 123160135155916) (lf 123160135155916)) (node (lf 140204310257855) (lf 8117540254620284813338) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 95119098552483) (lf 12080283700) (lf 95119098552483) (lf 95119098552483)) (node (lf 1026932878649892996) (lf 1130524463487221792) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1876069) (lf 6124994653782087483412) (lf 1876069) (lf 1876069)) (node (lf 3309873) (lf 7010591501604692099110) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1335431) (lf 3506491) (lf 891809487940714544) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 139650057355316) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436416069) (lf 1022425978204897318) (lf 5436416069) (lf 5436416069)) (node (lf 108203214782563847118798918) (lf 6789122476433113088020) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1140957195) (lf 3391851) (lf 1044953867785797712) (lf 1140957195)) (node (lf 34637770711055) (lf 1035945568885194836) (lf 34637770711055) (lf 34637770711055)) (node (lf 12396644407632368042000) (lf 1044959923018727518) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 7584194661) (lf 7969687076654419230742) (lf 7584194661) (lf 7584194661))) (node (node (lf 118209782161559) (lf 126452897726548) (lf 118209782161559) (lf 118209782161559)) (node (lf 93696104730989123407855654) (lf 139654083887216) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526426865689) (lf 792710504258076684) (lf 66526426865689) (lf 66526426865689)) (node (lf 8121131109) (lf 7969714100451206758426) (lf 8121131109) (lf 8121131109))) (node (node (lf 2214813719) (lf 131952938975276) (lf 2214813719) (lf 2214813719)) (node (lf 4228341807) (lf 972859989528608790) (lf 4228341807) (lf 4228341807)) (node (lf 15101321431) (lf 8191048001141289992206) (lf 15101321431) (lf 15101321431)) (node (lf 3211529) (lf 8117396142730743578656) (lf 3211529) (lf 3211529)))) (node (node (node (lf 122887) (lf 3293511) (lf 101160438956088) (lf 122887)) (node (lf 7046766629) (lf 123157516910646) (lf 7046766629) (lf 7046766629)) (node (lf 5167996939) (lf 1022424879901212728) (lf 5167996939) (lf 5167996939)) (node (lf 66527500755045) (lf 747678906030800916) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 79174434898054) (lf 3506553) (lf 79174434898054) (lf 79174434898054)) (node (lf 16174686381) (lf 1144040757645852756) (lf 16174686381) (lf 16174686381)) (node (lf 46734814781461) (lf 666609714691473420) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523735143) (lf 6789149499130388987926) (lf 8523735143) (lf 8523735143))) (node (node (lf 5972959257) (lf 1035951068658057312) (lf 5972959257) (lf 5972959257)) (node (lf 135802505322663) (lf 124803965648908) (lf 135802505322663) (lf 135802505322663)) (node (lf 104576584825608357357961242) (lf 990868890009960460) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 7986798647) (lf 8117360110635189665818) (lf 7986798647) (lf 7986798647))) (node (node (lf 4228046863) (lf 12482723886) (lf 4228046863) (lf 4228046863)) (node (lf 104465954111648) (lf 124804905009178) (lf 104465954111648) (lf 104465954111648)) (node (lf 53332555800657) (lf 7010555459613533536270) (lf 53332555800657) (lf 53332555800657)) (node (lf 3473693) (lf 1044923081460154400) (lf 3473693) (lf 3473693)))) (node (node (node (lf 79791760605869320014184452) (lf 3408215) (lf 882809985133166652) (lf 79791760605869320014184452)) (node (lf 3959791659) (lf 117660227125306) (lf 3959791659) (lf 3959791659)) (node (lf 51132727140365) (lf 138003473989692) (lf 51132727140365) (lf 51132727140365)) (node (lf 1080992019110461640) (lf 7969822183543728963604) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 11879456909) (lf 1080958476085460999) (lf 11879456909) (lf 11879456909)) (node (lf 12550856883) (lf 9372026971011221946454) (lf 12550856883) (lf 12550856883)) (node (lf 103367511432038939215151174) (lf 7969669056758351577100) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507057856689) (lf 828744800177422358) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 6107389979) (lf 1144046255204073479) (lf 6107389979) (lf 6107389979)) (node (lf 11511308765289616048152) (lf 1044959917650018318) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1810525) (lf 5534689832924518449166) (lf 1810525) (lf 1810525)) (node (lf 113643491687329514818043960) (lf 1044919782925107226) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12013838499) (lf 983086) (lf 12013838499) (lf 12013838499)) (node (lf 55531042086981) (lf 1022407286104293408) (lf 55531042086981) (lf 55531042086981)) (node (lf 1013431976714764448) (lf 7969849201842958352398) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3375405) (lf 855774093315112996) (lf 3375405) (lf 3375405)))) (node (node (node (lf 7379454317793767374980) (lf 3514795) (lf 1044953867785797692) (lf 7379454317793767374980)) (node (lf 97318390292645) (lf 112158239785036) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062970472097464460) (lf 1022439174357893188) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1958125) (lf 972858889278717972) (lf 1958125) (lf 1958125))) (node (node (lf 1220629) (lf 963870384741597238) (lf 1220629) (lf 1220629)) (node (lf 99517816152213) (lf 131956428636256) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804653068487) (lf 6789122472035066576908) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056437) (lf 990874387568263190) (lf 2056437) (lf 2056437))) (node (node (lf 4093861901) (lf 100067101294636) (lf 4093861901) (lf 4093861901)) (node (lf 105015911276699) (lf 1022435872601735188) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832845004) (lf 675618013457858574) (lf 14832845004) (lf 14832845004)) (node (lf 1148555360443547838) (lf 8560280126788628873242) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 125906229436579) (lf 119858847760436) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821732469624815622) (lf 1022408385884373028) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 107598678058756990325784612) (lf 675621313334919188) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3506485) (lf 91264834306086) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1335443) (lf 3350935) (lf 999895880608219184) (lf 1335443)) (node (lf 819747502366670982) (lf 8265060179407863906358) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 7047094345) (lf 1044959919260631078) (lf 7047094345) (lf 7047094345)) (node (lf 135805324288199) (lf 720657309608706068) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 5167751181) (lf 3441009) (lf 8191345279398627213400) (lf 5167751181)) (node (lf 91277957943850287122137102) (lf 14630469716) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1728595) (lf 5903597691702104670220) (lf 1728595) (lf 1728595)) (node (lf 7315693613) (lf 6493974572352735019030) (lf 7315693613) (lf 7315693613))) (node (node (lf 7896026202252887867526) (lf 1026938371845161046) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015777091763) (lf 1022398488668962828) (lf 105015777091763) (lf 105015777091763)) (node (lf 103972048137830297449857048) (lf 8191147079233580695564) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 7852564533) (lf 738675005310926874) (lf 7852564533) (lf 7852564533))) (node (node (lf 2214780943) (lf 139649520484396) (lf 2214780943) (lf 2214780943)) (node (lf 69823216672815) (lf 1130524462816133142) (lf 69823216672815) (lf 69823216672815)) (node (lf 140202699612375) (lf 6789122473134578204686) (lf 140202699612375) (lf 140202699612375)) (node (lf 3326217) (lf 891800691847692320) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1171591) (lf 3178833) (lf 1044936275599523896) (lf 1171591)) (node (lf 11342766245) (lf 1035927977907241014) (lf 11342766245) (lf 11342766245)) (node (lf 14698520779) (lf 104460248924220) (lf 14698520779) (lf 14698520779)) (node (lf 66528037642341) (lf 8117315071340380995604) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 3288473615) (lf 3359103) (lf 3288473615) (lf 3288473615)) (node (lf 1080961228892078224) (lf 983124) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 51132995510293) (lf 7969660049559096819724) (lf 51132995510293) (lf 51132995510293)) (node (lf 17114734831) (lf 7969741119849947774998) (lf 17114734831) (lf 17114734831))) (node (node (lf 12416393367) (lf 1080989263955099748) (lf 12416393367) (lf 12416393367)) (node (lf 9076653869361651925158) (lf 1044959917515800588) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610379350227) (lf 8117423153333391573004) (lf 122610379350227) (lf 122610379350227)) (node (lf 17114783927) (lf 828746999200677914) (lf 17114783927) (lf 17114783927))) (node (node (lf 10551960982613844508694) (lf 1008923970718318638) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 104465954111648) (lf 1022424877887946778) (lf 104465954111648) (lf 104465954111648)) (node (lf 53332555735073) (lf 8560081961807954444302) (lf 53332555735073) (lf 53332555735073)) (node (lf 3490079) (lf 8560280130087163756576) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1384583) (lf 3178841) (lf 990896377800671292) (lf 1384583)) (node (lf 11611234443) (lf 119859250413626) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939107644646129676) (lf 127558583386172) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1080992019110232232) (lf 882786895388966932) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1812111379) (lf 11543085063) (lf 1812111379) (lf 1812111379)) (node (lf 12550824083) (lf 9371954915616207143002) (lf 12550824083) (lf 12550824083)) (node (lf 122610110882003) (lf 6125012663782550487052) (lf 122610110882003) (lf 122610110882003)) (node (lf 132507124990128) (lf 891795194289553430) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 102264984453258) (lf 1106040) (lf 102264984453258) (lf 102264984453258)) (node (lf 12416639145) (lf 1022407285298987028) (lf 12416639145) (lf 12416639145)) (node (lf 51133398294605) (lf 666610814203101198) (lf 51133398294605) (lf 51133398294605)) (node (lf 2089211) (lf 8191210137324945391642) (lf 2089211) (lf 2089211))) (node (node (lf 1351717) (lf 8264961099116549947444) (lf 1351717) (lf 1351717)) (node (lf 97926681115943860034904068) (lf 124805307662368) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 827491) (lf 999877188910710798) (lf 827491) (lf 827491)) (node (lf 3359023) (lf 999889283538452516) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1812062219) (lf 3457381) (lf 7969876249829001691198) (lf 1812062219)) (node (lf 130304007577765) (lf 123158993305676) (lf 130304007577765) (lf 130304007577765)) (node (lf 13624729743) (lf 1022438074980466758) (lf 13624729743) (lf 13624729743)) (node (lf 1941675) (lf 8117540251321749930004) (lf 1941675) (lf 1941675))) (node (node (lf 810731505810817156) (lf 1144014369970962486) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702322458773) (lf 9371981942711529554020) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002144061571270) (lf 720652911562194956) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056439) (lf 8191327228716233981974) (lf 2056439) (lf 2056439))) (node (node (lf 4093911061) (lf 102266124582956) (lf 4093911061) (lf 4093911061)) (node (lf 1126004372998013082) (lf 1022401787874983958) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 69825498701915) (lf 8117243010447808053262) (lf 69825498701915) (lf 69825498701915)) (node (lf 8523817057) (lf 7010501426313609642016) (lf 8523817057) (lf 8523817057))) (node (node (lf 125906229502117) (lf 8855464075059188760628) (lf 125906229502117) (lf 125906229502117)) (node (lf 14430052551) (lf 124805576097828) (lf 14430052551) (lf 14430052551)) (node (lf 130307766132901) (lf 6493947549655459119124) (lf 130307766132901) (lf 130307766132901)) (node (lf 3473719) (lf 855775194034716710) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3277113) (lf 8117540261217354580006) (lf 77978150488493595035746308)) (node (lf 8412526040113757855876) (lf 126455917625396) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15503909063) (lf 1044959919126413348) (lf 15503909063) (lf 15503909063)) (node (lf 9003074085041039229124) (lf 7969687075554907602964) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 10403045515) (lf 3457383) (lf 8560262132181328658494) (lf 10403045515)) (node (lf 8707655931444491223180) (lf 1035940072535146572) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130856783528134) (lf 124809468690512) (lf 130856783528134) (lf 130856783528134)) (node (lf 1859787) (lf 5903651740395191353366) (lf 1859787) (lf 1859787))) (node (node (lf 1237015) (lf 1080976068271767559) (lf 1237015) (lf 1237015)) (node (lf 1098977826827436180) (lf 139653278580836) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9076798001593970114710) (lf 738667308729532428) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056403) (lf 6493974574551758274586) (lf 2056403) (lf 2056403))) (node (node (lf 4093812749) (lf 8265105209906579554348) (lf 4093812749) (lf 4093812749)) (node (lf 4094124077) (lf 1022413882503069718) (lf 4094124077) (lf 4094124077)) (node (lf 69825364451415) (lf 6493947546356924235790) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195139) (lf 7010555469509138186272) (lf 3195139) (lf 3195139)))) (node (node (node (lf 172037) (lf 3260741) (lf 999895880608383024) (lf 172037)) (node (lf 1384489) (lf 12214501430) (lf 1384489) (lf 1384489)) (node (lf 14564270277) (lf 1022424879364341808) (lf 14564270277) (lf 14564270277)) (node (lf 9076870068535266394310) (lf 738671706776043540) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 774698310208405636) (lf 3473779) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11215841098488869093392) (lf 1144037459110920276) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6107619411) (lf 8117206980551277395980) (lf 6107619411) (lf 6107619411)) (node (lf 15906676941) (lf 8117288050842128351254) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214797335) (lf 117656804851798) (lf 2214797335) (lf 2214797335)) (node (lf 135802505339063) (lf 1022408384273760268) (lf 135802505339063) (lf 135802505339063)) (node (lf 123159866687640) (lf 7969822179145682452492) (lf 123159866687640) (lf 123159866687640)) (node (lf 8523817079) (lf 7010510430214329516058) (lf 8523817079) (lf 8523817079))) (node (node (lf 6375858209) (lf 837769590141796398) (lf 6375858209) (lf 6375858209)) (node (lf 17114325175) (lf 1022405086678351898) (lf 17114325175) (lf 17114325175)) (node (lf 6510338141) (lf 8191075022739054264334) (lf 6510338141) (lf 6510338141)) (node (lf 3277077) (lf 1044923081459990560) (lf 3277077) (lf 3277077)))) (node (node (node (lf 204805) (lf 3342673) (lf 7969876246530466807864) (lf 204805)) (node (lf 12416524453) (lf 1144014369366933558) (lf 12416524453) (lf 12416524453)) (node (lf 14698504387) (lf 108858295500860) (lf 14698504387) (lf 14698504387)) (node (lf 108807751488355205487591464) (lf 8117360107336654782484) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 3288604689) (lf 3506559) (lf 3288604689) (lf 3288604689)) (node (lf 3691405347) (lf 119861129461846) (lf 3691405347) (lf 3691405347)) (node (lf 102762974726246480931749908) (lf 5903633720499123699724) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1974385) (lf 7010555464011580047382) (lf 1974385) (lf 1974385))) (node (node (lf 12416458905) (lf 15436128358) (lf 12416458905) (lf 12416458905)) (node (lf 1515577) (lf 1022408384407977998) (lf 1515577) (lf 1515577)) (node (lf 122610245066907) (lf 972854491232206860) (lf 122610245066907) (lf 122610245066907)) (node (lf 8121147481) (lf 855768595756974106) (lf 8121147481) (lf 8121147481))) (node (node (lf 270353) (lf 1144037459110920238) (lf 270353) (lf 270353)) (node (lf 14161584323) (lf 990876587061379098) (lf 14161584323) (lf 14161584323)) (node (lf 6510223393) (lf 855761998687207438) (lf 6510223393) (lf 6510223393)) (node (lf 3260709) (lf 8117360116132747804708) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1646725) (lf 3359067) (lf 972886377069330492) (lf 1646725)) (node (lf 33538393350181) (lf 125356808634426) (lf 33538393350181) (lf 33538393350181)) (node (lf 130306960629957) (lf 990896378270679102) (lf 130306960629957) (lf 130306960629957)) (node (lf 909411) (lf 1044916484390223892) (lf 909411) (lf 909411))) (node (node (lf 14161191059) (lf 1089582) (lf 14161191059) (lf 14161191059)) (node (lf 33538661720085) (lf 14630715482) (lf 33538661720085) (lf 33538661720085)) (node (lf 122610110881943) (lf 693631313797922828) (lf 122610110881943) (lf 122610110881943)) (node (lf 974947) (lf 855766397941694486) (lf 974947) (lf 974947))) (node (node (lf 2214813717) (lf 17046757502) (lf 2214813717) (lf 2214813717)) (node (lf 1531963) (lf 1022418280415428628) (lf 1531963) (lf 1531963)) (node (lf 6510321741) (lf 8117234003248553295886) (lf 6510321741) (lf 6510321741)) (node (lf 8523604031) (lf 990876586591518746) (lf 8523604031) (lf 8523604031))) (node (node (lf 88255274378863047984037892) (lf 102266661453876) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412634141899923931268) (lf 124805307826208) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892579) (lf 5682272796012252938260) (lf 1892579) (lf 1892579)) (node (lf 3211569) (lf 792724797909237798) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1597573) (lf 3391803) (lf 8191183127821809025072) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 9372026952319524274228) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436416071) (lf 124805710315558) (lf 5436416071) (lf 5436416071)) (node (lf 9003074083391570215076) (lf 6051252713483388846100) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 13624369291) (lf 3309929) (lf 8191345268403510935620) (lf 13624369291)) (node (lf 34637904994343) (lf 13691191372) (lf 34637904994343) (lf 34637904994343)) (node (lf 130856783495310) (lf 1022439175700070488) (lf 130856783495310) (lf 130856783495310)) (node (lf 1663147) (lf 693636810013884438) (lf 1663147) (lf 1663147))) (node (node (lf 84023517546404981246148614) (lf 123151745449989) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638441930775) (lf 1144040757646000230) (lf 34638441930775) (lf 34638441930775)) (node (lf 66526963769431) (lf 747674507984289804) (lf 66526963769431) (lf 66526963769431)) (node (lf 1728691) (lf 7231844337501482516506) (lf 1728691) (lf 1728691))) (node (node (lf 10478164998020239933460) (lf 125355869110316) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 34638576148527) (lf 1022424877619511318) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025195735) (lf 693632413309550606) (lf 123710025195735) (lf 123710025195735)) (node (lf 3547567) (lf 8560081971703559094304) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1220741) (lf 3211591) (lf 8560289146082511536176) (lf 1220741)) (node (lf 7046766631) (lf 117659958689846) (lf 7046766631) (lf 7046766631)) (node (lf 1663051) (lf 101161714024504) (lf 1663051) (lf 1663051)) (node (lf 9076870067985174806694) (lf 8117306064141126238228) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 918828891648401540) (lf 3408249) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879686313) (lf 1080990361923141716) (lf 11879686313) (lf 11879686313)) (node (lf 14698569923) (lf 5903624713299868942348) (lf 14698569923) (lf 14698569923)) (node (lf 7584211047) (lf 738672806287671318) (lf 7584211047) (lf 7584211047))) (node (node (lf 3825410069) (lf 14630821978) (lf 3825410069) (lf 3825410069)) (node (lf 105015642841239) (lf 124803965485068) (lf 105015642841239) (lf 105015642841239)) (node (lf 1794139) (lf 882782497342455820) (lf 1794139) (lf 1794139)) (node (lf 8523800679) (lf 792718200839471130) (lf 8523800679) (lf 8523800679))) (node (node (lf 4228079631) (lf 12214255662) (lf 4228079631) (lf 4228079631)) (node (lf 12819308705) (lf 1022418280818081818) (lf 12819308705) (lf 12819308705)) (node (lf 6510338129) (lf 6789149494732342476814) (lf 6510338129) (lf 6510338129)) (node (lf 3277079) (lf 972865486348484640) (lf 3277079) (lf 3277079)))) (node (node (node (lf 335897) (lf 3473749) (lf 8191327247407931654200) (lf 335897)) (node (lf 15637881001) (lf 1008908577555513402) (lf 15637881001) (lf 15637881001)) (node (lf 42336231399437) (lf 124809065988156) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789404841) (lf 7010591491709087449108) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10805715087) (lf 3277185) (lf 10805715087) (lf 10805715087)) (node (lf 12550840499) (lf 125358687682646) (lf 12550840499) (lf 12550840499)) (node (lf 52232775720983) (lf 675616913946230796) (lf 52232775720983) (lf 52232775720983)) (node (lf 7583965233) (lf 8560081966206000955414) (lf 7583965233) (lf 7583965233))) (node (node (lf 483355) (lf 16107217008) (lf 483355) (lf 483355)) (node (lf 11511025036863824265240) (lf 124804099866638) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9224371956933029609626) (lf 8191327223218675843084) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8121032761) (lf 972862187813437466) (lf 8121032761) (lf 8121032761))) (node (node (lf 123156108083344) (lf 131949449314350) (lf 123156108083344) (lf 123156108083344)) (node (lf 1613893) (lf 1130525562596212762) (lf 1613893) (lf 1613893)) (node (lf 123709890961569) (lf 999877188910546958) (lf 123709890961569) (lf 123709890961569)) (node (lf 3211559) (lf 828752496758816804) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1384601) (lf 3490139) (lf 127550328799292) (lf 1384601)) (node (lf 90673421238059478307651620) (lf 12483231802) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1062970472097464516) (lf 124807723745348) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 811051) (lf 8191210134026410508308) (lf 811051) (lf 811051))) (node (node (lf 12013756563) (lf 12080685108) (lf 12013756563) (lf 12013756563)) (node (lf 93091568025198314593222676) (lf 125359358771296) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 122609976631495) (lf 8559982881516640485388) (lf 122609976631495) (lf 122609976631495)) (node (lf 679987) (lf 8560145016600784257046) (lf 679987) (lf 679987))) (node (node (lf 1812111373) (lf 8855247897879028072492) (lf 1812111373) (lf 1812111373)) (node (lf 94905178124558541550600218) (lf 1022424877485293588) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123160135155916) (lf 6124994650483552600078) (lf 123160135155916) (lf 123160135155916)) (node (lf 140203773386943) (lf 8191327230915257237530) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 125905424130211) (lf 1144013269855010868) (lf 125905424130211) (lf 125905424130211)) (node (lf 1630279) (lf 1022439171941974048) (lf 1630279) (lf 1630279)) (node (lf 57731139018789) (lf 6789077440436839301140) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375413) (lf 828753596270444582) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204363) (lf 3522875) (lf 96762392444976) (lf 1204363)) (node (lf 100616656707747) (lf 8264979114614571089974) (lf 100616656707747) (lf 100616656707747)) (node (lf 5973286981) (lf 124805710479398) (lf 5973286981) (lf 5973286981)) (node (lf 108203214782563847118798886) (lf 720657308266528788) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5167489035) (lf 3441003) (lf 999920069864292432) (lf 5167489035)) (node (lf 91277957943850287122169894) (lf 1080981565829988436) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12396716465226405969936) (lf 5460875833932270125068) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 7584194637) (lf 8117261029244364079126) (lf 7584194637) (lf 7584194637))) (node (node (lf 118209782145171) (lf 1089620) (lf 118209782145171) (lf 118209782145171)) (node (lf 93696104730989123407855638) (lf 17046683768) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103971162662587912732344344) (lf 7010555458514021908492) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8121131093) (lf 8117288053041151606810) (lf 8121131093) (lf 8121131093))) (node (node (lf 2214813711) (lf 9372026947921477763116) (lf 2214813711) (lf 2214813711)) (node (lf 69823216705583) (lf 1022435872735952918) (lf 69823216705583) (lf 69823216705583)) (node (lf 140202833862871) (lf 8559982882616152113166) (lf 140202833862871) (lf 140202833862871)) (node (lf 3227913) (lf 8191183119025716002848) (lf 3227913) (lf 3227913)))) (node (node (node (lf 188423) (lf 3342663) (lf 972878680487854136) (lf 188423)) (node (lf 3825606697) (lf 9371954895824997842998) (lf 3825606697) (lf 3825606697)) (node (lf 6107521035) (lf 124806918438968) (lf 6107521035) (lf 6107521035)) (node (lf 57731273498697) (lf 7010510426915794632724) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1187857) (lf 3187075) (lf 1187857) (lf 1187857)) (node (lf 132503030833297) (lf 131949449314388) (lf 132503030833297) (lf 132503030833297)) (node (lf 51133264076869) (lf 7010429357724455305228) (lf 51133264076869) (lf 51133264076869)) (node (lf 7449927727) (lf 747680005542428694) (lf 7449927727) (lf 7449927727))) (node (node (lf 5973155865) (lf 15033475168) (lf 5973155865) (lf 5973155865)) (node (lf 135802505322647) (lf 1022435872064864268) (lf 135802505322647) (lf 135802505322647)) (node (lf 104576584825608357357895706) (lf 999876089398919180) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 7986667575) (lf 8191147086930162090010) (lf 7986667575) (lf 7986667575))) (node (node (lf 6375530511) (lf 1144016568389681198) (lf 6375530511) (lf 6375530511)) (node (lf 12752191664) (lf 137999044542490) (lf 12752191664) (lf 12752191664)) (node (lf 6510321753) (lf 792711605111881742) (lf 6510321753) (lf 6510321753)) (node (lf 3490077) (lf 8117540257918819696672) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1106053) (lf 3424599) (lf 891817184522125372) (lf 1106053)) (node (lf 3959808043) (lf 8265123232001670463546) (lf 3959808043) (lf 3959808043)) (node (lf 51132458639373) (lf 122052435230780) (lf 51132458639373) (lf 51132458639373)) (node (lf 1080992019110461608) (lf 8117396136133673811988) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 11879587985) (lf 94566053412871) (lf 11879587985) (lf 11879587985)) (node (lf 12282388643) (lf 14362280022) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038939215151126) (lf 8117243009348296425484) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507124990184) (lf 8117396137233185439766) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 6107389979) (lf 983045) (lf 6107389979) (lf 6107389979)) (node (lf 12416639157) (lf 1022399588717477908) (lf 12416639157) (lf 12416639157)) (node (lf 53332555817045) (lf 5682263785514463297550) (lf 53332555817045) (lf 53332555817045)) (node (lf 1040507) (lf 855768596964950042) (lf 1040507) (lf 1040507))) (node (node (lf 11476983971) (lf 139646433427502) (lf 11476983971) (lf 11476983971)) (node (lf 97926090784102505085681668) (lf 1022408385615937568) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709958095008) (lf 8117423154432903200782) (lf 123709958095008) (lf 123709958095008)) (node (lf 3440941) (lf 90165322678308) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1138699) (lf 3375461) (lf 999920069864292412) (lf 1138699)) (node (lf 97318390292621) (lf 13690896460) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854107422429315212) (lf 1044959921273897028) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941731) (lf 990873288056635412) (lf 1941731) (lf 1941731))) (node (node (lf 5704458261) (lf 1035927978913873974) (lf 5704458261) (lf 5704458261)) (node (lf 101716973625493) (lf 15033368672) (lf 101716973625493) (lf 101716973625493)) (node (lf 122609976533143) (lf 720652910220017676) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007267) (lf 999881586957221910) (lf 2007267) (lf 2007267))) (node (node (lf 6241345549) (lf 9371765739143089799212) (lf 6241345549) (lf 6241345549)) (node (lf 105015911211163) (lf 1022438071625023508) (lf 105015911211163) (lf 105015911211163)) (node (lf 15034196172) (lf 7010438366023221690382) (lf 15034196172) (lf 15034196172)) (node (lf 1148555359906676926) (lf 8560289133987883630618) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 99517413531813) (lf 123157382692916) (lf 99517413531813) (lf 99517413531813)) (node (lf 12027736550504451858438) (lf 1022413883442593828) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 107598678076771388835266596) (lf 8117243013746342936596) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3359031) (lf 990883183661121574) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597587) (lf 3547567) (lf 1044931877553012784) (lf 1597587)) (node (lf 1035920284480454790) (lf 8486421108292781178934) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7047159881) (lf 1022418282294476848) (lf 7047159881) (lf 7047159881)) (node (lf 135805324288167) (lf 7969714097152671875092) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 81000834017446539126980612) (lf 3482023) (lf 8560280160873489334360) (lf 81000834017446539126980612)) (node (lf 91277957943849737030778894) (lf 1026943867054456916) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5839167571) (lf 6124958620587021942796) (lf 5839167571) (lf 5839167571)) (node (lf 7315497005) (lf 6789122477532624715798) (lf 7315497005) (lf 7315497005))) (node (node (lf 963870386017198214) (lf 1035945571099918422) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 101717107957927) (lf 1022399588180606988) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709622509769) (lf 8560081960708442816524) (lf 123709622509769) (lf 123709622509769)) (node (lf 7852433461) (lf 8191093043734633545754) (lf 7852433461) (lf 7852433461))) (node (node (lf 4228128791) (lf 819754091852234798) (lf 4228128791) (lf 4228128791)) (node (lf 8523341879) (lf 999881587292880918) (lf 8523341879) (lf 8523341879)) (node (lf 17114587355) (lf 720654009731645454) (lf 17114587355) (lf 17114587355)) (node (lf 3195149) (lf 87966299422752) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1237127) (lf 3211601) (lf 855785089639366712) (lf 1237127)) (node (lf 11879653543) (lf 126456051843126) (lf 11879653543) (lf 11879653543)) (node (lf 13758980235) (lf 124807320944700) (lf 13758980235) (lf 13758980235)) (node (lf 66527500738633) (lf 792714902304587796) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5435957263) (lf 3383707) (lf 5435957263) (lf 5435957263)) (node (lf 1466419) (lf 139646433427540) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632900) (lf 8117234002149041668108) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1974511) (lf 8117315072439892623382) (lf 1974511) (lf 1974511))) (node (node (lf 14563877015) (lf 15301910628) (lf 14563877015) (lf 14563877015)) (node (lf 9076653869361651925142) (lf 1022399588314824718) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610379350219) (lf 8191210129628363997196) (lf 122610379350219) (lf 122610379350219)) (node (lf 16577781975) (lf 7969822186842263846938) (lf 16577781975) (lf 16577781975))) (node (node (lf 10551960982613844508686) (lf 1080981565829988398) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 12349472928) (lf 124804905173018) (lf 12349472928) (lf 12349472928)) (node (lf 6510321697) (lf 828740400788733966) (lf 6510321697) (lf 6510321697)) (node (lf 3522847) (lf 8560289137286418513952) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1646727) (lf 3211609) (lf 999903577189630012) (lf 1646727)) (node (lf 12550758563) (lf 9371927876426256826426) (lf 12550758563) (lf 12550758563)) (node (lf 100344827939109294114897932) (lf 1022424880303865918) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1080992018976014504) (lf 81369229656084) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1812127763) (lf 11543830572) (lf 1812127763) (lf 1812127763)) (node (lf 1482805) (lf 125358956118106) (lf 1482805) (lf 1482805)) (node (lf 119311441748167) (lf 6493947545257412608012) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507124957360) (lf 82468741283862) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 119857170497674) (lf 139646433427463) (lf 119857170497674) (lf 119857170497674)) (node (lf 12416639129) (lf 1022408384810631188) (lf 12416639129) (lf 12416639129)) (node (lf 6241869909) (lf 7010429358823966933006) (lf 6241869909) (lf 6241869909)) (node (lf 2056411) (lf 8560145018799807512602) (lf 2056411) (lf 2056411))) (node (node (lf 55528357404707) (lf 819754096281436212) (lf 55528357404707) (lf 55528357404707)) (node (lf 125907571876035) (lf 137999447195680) (lf 125907571876035) (lf 125907571876035)) (node (lf 843875) (lf 1044913185855504398) (lf 843875) (lf 843875)) (node (lf 3408175) (lf 1044925280483246116) (lf 3408175) (lf 3408175)))) (node (node (node (lf 9597722763) (lf 3506533) (lf 8117450202418946539582) (lf 9597722763)) (node (lf 130304007577741) (lf 8486529206778466173004) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040845511) (lf 1022439174492110918) (lf 16040845511) (lf 16040845511)) (node (lf 1958115) (lf 8191327227616722354196) (lf 1958115) (lf 1958115))) (node (node (lf 83572884127876) (lf 1080966172666970119) (lf 83572884127876) (lf 83572884127876)) (node (lf 828761849185206420) (lf 131956697071716) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 8191327264458147414166) (lf 7969714092754625363980) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023651) (lf 8191345243114743496726) (lf 2023651) (lf 2023651))) (node (node (lf 6241394709) (lf 9371783753541599313964) (lf 6241394709) (lf 6241394709)) (node (lf 1126002723126591642) (lf 1130488178931875862) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510338139) (lf 8191029986742780477454) (lf 6510338139) (lf 6510338139)) (node (lf 8523751521) (lf 6789149504627947126816) (lf 8523751521) (lf 8523751521))) (node (node (lf 6641602578041397330052) (lf 1026919679140855860) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023060679) (lf 1022421580024102948) (lf 127008023060679) (lf 127008023060679)) (node (lf 134705812644037) (lf 6789095454835348815892) (lf 134705812644037) (lf 134705812644037)) (node (lf 3522871) (lf 7969849215037097885734) (lf 3522871) (lf 3522871)))))))
set_option maxRecDepth 524288 in
private def p35763 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x481e7f3900b06223b12902c6b50c2d480e3ac875b14b909be34e81e304dd48062c2858b15b547fe02184fea3fb17742ef8afaa3f70adc8eb51f98d721ad44e651f7a3d229dc2af8a7aa3eb1afc8f9c439091947c68f7801d01d2087c1a251ef807e01041a251ed9e2e3a9c0d48da4a3d70044009815ea3d315a42b08a9ca3cf177c35b873523cd203645f880d2189479e10686168f231e4440651e5a27e0a5a8f1c20d1fe547868e88e008fb3227c3ec51df9e0e384c0b78cf2a3bb1afc24751db841a3fb285ac257216947661508296a3af1afc36e51d58752470a8e9c4a70b0e14d28e8d1cf19ee05bc78551cf82ce05ec67144df89be1c428e6c75b04ae0e3c1b551cb90f622cc3eb51c9856a0a328a0c6850db9437e86f86f0853b1adc39a820d22820a723eec8bf0fb9471e1148c1ca38b1afc36b51c38d7a1dca8e0c6bb0c5121f644f887ca37f1ad430a4797915a1e5c02a51ab893246ac02a51af80aa46bc0f247ab916e1eaa451c8bb11461bc23d2c8b90f4946ce8d980748ab346fc2ac8a7d0aba2a922acc5570ab229da8dfcadb14f6158c54e51bd871e27623fdc8b30ff5229645988a50de11fc645d87f0a2931cbc35a85030a0215e41f78769229218528ddc887102546e61c78a48a36f20fc3cfc8b90f3d46d60a480d700e946ce0a483bea363212426151af8f861e528d6d0b70ff11e6602a879910c146ae3cb88ad108146a615b80748f8b22b43e251a784120d028d2c14b00e9058e3af876102c3058c00b8160a3470aec15c8074a3430d1419e80e9027a046a8cfc23103c946763af86c508861de4380854aa33746342a88691096212bc12e82590045466616e82db2299465e3ac82c502ae430c29a8817103e21c28cac75d0e721b043b9518b8e6e462a42bc8b310ad45de8bb8772a327207c40b51918ffa221e44f8886a25b1d6c1c9912ca31f451c348518d8d0e1c2c2a8518b821a0c6a8c4c76105aa0e8c1c05187887211ba8c2c42900e9460e3b090a706fe42ac16d82dd22a546063cc8054a14f1d84347825f04c2429a402c8ad100945fe124865ca2fb218c404c873101145ee25384d68fab188432d47918f221f528bcc6a30dad14163b086bd0a0945de38183789133226433951758d7a1dc28b2c6a5088645928a7c7610e1e0b6c16e914f0aa545ce3b0854d0e1e0e028b1d16310ad219e45f8866a1af1d840ad844921ae45c63b0826102b60dfa8b7c06d00e2073a8b6c6bd0eed45ae35f90fca2d303a409045278a16135a291c52300e2149a8b3c10d0736083475c4505874a1dda27fc5050e0213fa8b2c6bf0d21458e45988c2a2c311142208022a2bf179c36184070e7e18ba8aec4392289456e39d8770a2b334fc0c3905ea2af090c11e86089127179c2f5821e90df1e4444986728f1b1e344375155917621a28a9c449229d45460478159229f111c011514d887e10ec01147898f1221a28a5c01f02bd452644288c2a28f17a42f580229077227c41d51458d5643f28a1c4a10aba14ca3f2c0b109151e3e3c787e4a2630b5489851418c2e44fe3f088859166221289ec257052d44ee12982a5052d44e63428675050944de342868106f1225644a8672a26b147c03a51238ed2448c14b51338ce621b444f8898a2631a1434083a306f144be15a8284a19f433c3b4512d858a0daa895c257058a0dca894c13f0231449e24f84d4a05f1b3c364902e8fc7227c3f151258eae095c1cb829f0ed2448e3f1889f11890876020821c81fb00b488c80fca2430d4c02a88070f33226c3cc511f8082186c10f4309806208f40e9820285ff0bfc37d8308a23b010411f821ca23712a42a6511981ce03943885117859e0de288ac1190e86046a889c2cd067d1396381870f09f9137626e84e50e214446017814300e9443e0e9820103fe44363908302a217074c100510986060bfc39082490cb5441e0208259043d441687e86910ebe0592881c23f047a0a12880c6a70d46196287fc42108dd43f63b0825b0d2143ee36184390d2143e6020824100e943de07180fca1eb08dc1a750f382ba057c1bb85490d2143c6071814301f913d621e869089df13d42778710a1df010c21280749f6b1b2c3678fb4a1db038c17b80fca1d7029c05490e98d560a12053c02d014d1f0e45c87c2a1cf0ebc1d99010905b010411f8222901f22dc41647bb86e6070440788bb0f7543960f183890f15438e3ab8733073e1da2870c6f106d6437e45288b3102143760708102a17b1d7c2c890bc90731d5c1cc90c521721da23c5c56907aa1c6c04e85dd0bee21ec3c587d7107209cc338845ca1b701a429250d9917e203210bc2d706ba085c19e47898f12230286bc70f0aa542968528552a1ab100401150d3a0aa34b42299058a1a31d8412d837c84e71a7c13950cfa1720dba859c5dd0e3a1a7485950cd81f2130a865c2cf060d181e2f28606a1931d0c38850c78ebe10f42a850ad8ebe42b2862c7570732053c1c3825506dd430e0ab8372a18304340de50bf8ebe12a42cd90bd8886152a85dc75f0952166c2218552a173230485bc8bb101d09ce04e8272a16b0b0c1b550b383c617da858c4290cb942be0ab82570a6a1bbc1b950ad888612a42a948959176225245ec8bf117942ae2a8870f06fd42a604e8190a14f1544852c4af0962008a32bc73d0ef1195632a80730cad) (ReplayFast.packedGroup 6 0x47a94cc39b072226c294bc0d308e54a56506838514d54a4e253929184ae43b2947c24104454a36035806f039d4a2e37986fb226e1dca944ca0d07122652943c147039e01ac1b2518f82b605641bb918ea50b053c1b65283859e0c0a940c13b023149fe0fe86a90c1d49f635383e8a4f7096c1bc5279859e1c4293bc25b222d49d604180a6a45310f491452738ac214da938c56b0bad49be2038486a4db0f1c1f2526b8e721b043b85163a2c6135a934c81f1081499e43e85f090870f5434d871b093e12fc427884910fa210c2f884d50c620fbc31352658f1a14d2931c1510a6949860ea81fea4bf08241f7862e90b3216444b525d8e2a129c2869212a4b710ac31352598486197a92bc243043942b603884a9215a0ff428f84fd09fe49560749114a4a70f5c40e8054a4a34494245524f8d4e0f8c303521387aa484a926c0870169492e074813d0231492624f90cca48f093c32c5245849e1972921c85710d549063f68794a47f050c080523d8732205c434523ba232040291cc7950fda0aaa8e4c63521431a6c8e450538ea21d34829504fa142413a909c55d2426220291bc1fd060148d64609155110148ce08787ab0f0d48c621c8486a45f0b0c1b950a9839242a2916c5f1097e214443f50a18e9e4282915c4e30a5514ce2198532a45315ac2a552278d8a16643b85225846e448290bc2b3055e01d2909c4bf2423213443552058e7645da8f8c73b0b2e45da8f7c73b0b4245da8eac0e902310ab63ca87ed0559474e27f84fd095a04628e7c58f0952152a8e4c3d50be146fe06b81cea343095c1b9519f849a19728cdc55502a222a2244c6830911465e1e18408a2ef1b143b84881886622028a4c7572291450e01d9216a27700ec909512b8ebe466a891c75722451eee3ad87baa15f0e548575125807a4842887c2d923e143b61c89196a1d747bc8d040fd828203f2852c75f2149430e018910ea16b00b4875429d8bbe0a72855c75d22ed234635c9124917f1d84855478b8d3e1e2a45dc75b218522e62ef9204916f1d748ea48b382fa473a458c75b216922b62ef91be91571a948e448a98eae474a453c029233d2286359913a913f096c881489b871e44aa440c75922850416016810490f3050c876436f8eb60dba2f8c5dd0be118562ef861483cf00a40f341e9805207a20f2c02903c90f6601583d887af00ac1eb43db80560f6a04fc025013d043e01b810e81f7009c07d421180720842107c039041d085601c821487bb00ac1ee41eb805207aa109c03904250fce01d83f287eb00ec1fa43f180760fc21fcc03b07f10fde01d83f68c2f177c30b484b9176212a43ac8bb10f11e6e45f879a90a722fc4404843917e214a3fbc8bf0fed209e44d88268f8f226c3e347eb91361faa419c89b108520c644d8832904b22b4412481f915a20c23ffc81f0ffd1efe40f87be8f73207c3dc485990ea2162428c87510a11ef643a87bc8f6f21d43db4899913e226243dc8b311611fce45987f2909b22cc426482b916621ea40ec81d1055224640e889090cb20744324847903a211a447c81d11a120de40e883690e721cc44747ed90e61fb23e8c8730fa11f2643987c8800f22e400348239172208a3c2c8b70f091f3645b87cc8de322ac378489791521bc23cec8a70de11e6e45086f08ce7225c33940558f3a01523cac79b00a91e4e3ca80548f0f1e4c02a40078f0e001a911c3d50d361c6c22e8093051607742fb50cf872e1ae43ab815504ae433a40bc817103e23243b448698b160e640ab836d0dde1d5c1b786710dd619ac3b488c1117621a429d436b8eb60daa1b9c75b06e50db63ad836c86e31d6c1b847698eae1da229bc7590a6d14ee3ac853a8a671d6429945358eb214d229cc7590a7117ce2ee85f28beb17742fa45f78bba17da872c69f21c947ee35291faa25300fc89451c38eba470a8e0c5e72381488635191d6a2db1d748b651758eba45d28cec59f2339456e3ae915aa22b00fc88a521f847e447a90ec23d0439455e2f29156a2d300fc8b4511b8ebe446a88bc761222d442e11e910aa1e300bc87850f7805e43da10fc041043d08860208220844b01041124409808610223bac75d0ee91dce3ae87728eef1d743bb47718eba1dc23bcc75d0ef1195e3ae8656844701041114201806208022a7c75f0a9d15363af854c87031d841c045538ebe154a2a5c75f0a9515463af8550815b00b405640a9805a02a20edc5eb03b50f362f483cc820700bc08140ff805e03fa317c5e70c5d437601790dc823700fc08d411d807e0472090c03f0241047e01f811e816b00f405a40ab805a02aa057c02d015d04060178100823300fc08c521b805e0412304c5e50c1118362f2860c8c5b179c316462b8bce18aa314c5e70c51189e2f3862683ff00c40ff42078062081a101c03104050816018820487cf00cc1f343e580660f921f5c03307d50fa601983e887db00cc1f643798ec20de21bdc76106f50df63b0837c86ff1d841bf460b8bca182a307c5e50c1d46363af918c9127010444952198a5217623c2c785000d485e0659212a42b032c8905213881e46aa4dfc10d137d484605a808901161a42907c54102c1401636586cf20090f2620485e907921c42906c68904c2097c388920b895612b40115209a4123e7c2e08fa0a413171c2e2906a81231a243438091228d)) (q (ReplayFast.packedGroup 6 0xfd428c941f90622182a0ec6a90c0d506e212865aa83304fc2759417884614a23eac2430fa950561e183e8a827209c43054118c4a0882a07c443091913ee27984fb0e2150361208220a817074c0ff540981aa029aa03c2951fcd4d462539350a80b0b543a0833e9a1f343c1898ccea8070b6c12f8378a80318bc92b8626a7ff183c1248606a7fb3c74683816f1c4d3f067ea8fc106263aba9d9c71527653f7669b8fdd04d240729fdc6a309164ea423a53f9819e49329fbc43d0ad6153a8a7c70f229d4fd6347825f04c242929f9c4a70a754fc61238206a5ef1b7c0ee92f6a7db1af49f646e1a3461b7e37086750dbd4fbe09d811a8a7b1c3c29e8547214e0e029f6c3a50ee54fae39d8774a7d3101c96493df0a0e18bc894824327cf007410e53e5827a047a8a7c5530892453a9f1c4a909f94f860f893b4a7bf101c39f84fca7bb1aa414453db81020df287dc5e721f54c063b09300a7b3087c19e53d78886121a9eac58f24514f4e1699119060d4f4632486bb0dad4f3e29085d8a79b1af48ad53cb8b3249aa9e4d26d07ca0f0c27e53c790fa21b29e2c5930ee14f0e1248206a7830b043cd53bf859a1c42860c39f21814ef63818300a777163c27e53b5859e4ed29dcc10d276f1ef40de53b5a1960c040a180fea76718f42f852b38d524aca95bc761256d4ec68f3820d11121ffc18d4113803a005c0899346a75f44649cc420f852a083a9d6d0fb08114eae07680eb0e214ea603f93a7819a02d29d2c0192747033c05a5371827e4dc29d0c4bb273f036c07d447988f219ec238539d88da1194348539b85b6097c1bf5399828203fa9cbc13d04820ca41b25395804a03143c353938c3a13a420453918cfa1a3c23a538f828e033c8c2538d85ee04020f0c1e107b54e2e32e93898d42196a9c3c7210c1d123e25d83c107ad1226244848e9de700ec01b8ef2a70b19d43418474a707052429553818e7a1dd21a1c67b0d1e0a1219dc3430e060cea9bfc13101b61344087537d910e1e729bdc2d905a60d929bcc0ef0e214dde0ea820285fb092400e911905fa4dd63008202a6e7180c32f537189d6046a9b7c0e301fd4db670c81871f314dae19683210e214da630183e8a6cf02040545365811a057a9b1c1e926c308443e687c0a6bf1aa434882790c114d762ff83e8a6b71c3437f8340a6b309141015329a2c24ca29abc247040146160199184a6ab12a42805353894e127c54e53518e56143c2bd84d4a69f437c458502388361054811534d883632229a5c325023d4d262678c86a68f482c28053458e061c3c280534384ae0a6a8cbc421232d4d0643d88c2a67f07440f2533d84f6080299dcb7b05ce301a99cc3ef09b543263b082d521914cde0a2921aa66b230c990532d82921494293c06d039d07060e085910a4d4c5e16e837e8a4f07042a09317265a2bd45698731262a29044e893211186215c086852715714c5e98b8b14a493142c9245333893e130a998c0d3015d4cbe09d811ea65b166c0e0532b8d86086c31753298d861a42993c7f70fdd4c96043815ea6470334057532187424c7e35c8768a63b06a46d0531b81f20ba298cc3a5261d4c5e1d281c10a824c3a0e0c1c115c54c5616a83a306f54c4e2ce8570a623127c961530f86f60df438186850ee54c3634d92dca61703e4263530981e212cc00d815ea60f48341bc51b7a36e027a982c0e902354c0e160831687531cf41d48772a6030b5438852ff8b82116297ec0f903254bee03480fea2471ae489152e385aa0e8c1bc52c98d861cfc2038626a4c710ac32f519b83c61c742f94a97858222920e0c1c1152d43363388372952f4b8c2ca8555152e498a0e0d19b03824b8c2ca878d118e29ac58a8ad307321cc49648768838314bc0e0886b109a155497185cb0b2a2b4c2538b1315724be450687190a1a433297cc3a306ae0ee28cdd19b25e94bde31885f2a3370c2c297919aa5eb2904979c73d074e4bc63628772a5df0e547ac52ed8e522292975c2d7043d4ba61ca825711754b9e1d4873d22621dca972c2d506f14b8e2978570a5c3054496fc4a10a694b761ea85f6a5b707f418352b7859e483488b50ed8d8218ba0e0c55514822b8c0e08a6b07220b140ab90ed162a481429b86710cd222ec85c90e2a40b0b141c892b6a1db0704520919b15c629ac2aa89d104ae43b4253920515a50706520919b259a2c5457181510aaa2ae40e08574a31708348c552d9a2c21a4296bc7ff0de148de3f4880506a9272e3909236937f48341bf41c1894214d41cf88710f1a1efc46390e30d5a1ae435a8439091a272c93780b1137e070289bc7750eee1c0c89b52d58e7e1c42969c43924df1b0c93752d18e42181a967c20d06294b361d292cb8d8a1dda963c07f00454b160e48f18a57b0e9495e8776a337290496292c715c62c54569919b0f1a231c87192c98d7227424e7c6b9139d4b1e2ca8570a58b16642b852c3821a4b0628684d6a57f143425f52bd8d0a445a95dc13902314ae6167837ea56f21c43c69193118e22ec33590e2a56b1df458952b383fa1822958c735041a479c8c8d19106294abe2ef873511494ab6167837aa55709841be446788ce1a42954c10d1dd14a9e162918aa54b216426b52a3821a1cdc293c49f0a4d4a863478288952f129c2508a96a53f043439b917aa53b0b141b6529b827e) (q (ReplayFast.packedGroup 6 0x4054a71c1a927cf40748dbc4811b65123e6118c2505b2089c00e82030c021c4425680f11e5e0d7c87394e31f0904461138c23184a123c088900b06520cb47f3822f0452407ca7b8fc28223123c0888c23184a08b4119823b1fce3f0c80f833927cd123e11391b7201604f42478364aa0b112ca81c0d3015146de0708e3f01d23cbc8db813b29f946de11d901f044e00741168fe70442188480a801f04663f0c6118c250c3e4eaca50936920260f0416f861101c238fc029804f01b246dc80c84bb01f61e8ca7fc80f07ea132c08f51b7803e08cc7e1823b203e308c6128227003a08b47f382210c3e4eac9b490130c020d1c07080eb2186099471f80e91e5e10ac8db94fd82ce3e12a7dc0e902ce3cba9f3d4a12755044611380e1091e0bfc00e80eb06061c841008265003e53fc80f93692026402c1168fe705be38fc0748f2f02220ccc80893e703323e129f3c22729f646de009800b00ea197ca5680cf0d8e34546d991b7202d123ea7f901f091e089c6118c2527ce0ca43a08fe729ee08a47e153e7827a123c0768c23184a4f9c7f3822929fa3f0a9f3c22727cd540606980a6a9ff123c0768c23184a08d4117823b1f863f9c8058329027a53f6178873f023d123e113801d091e407c117823b1fce5204805448f85be038471f8053009e089c06c801718463094a7e93ab0e42123c32d54fd85be038471f80e91e5e03ac113801300161bcc181813d29f601d4a7e8f85019e439c0d78db2a9fb04f40cd94e309f24072a7dc053009e036400b848f80da10942158429202a405c80c9013097603ec3d38827091e53e6225845301523452a7bc0ed003a4eac1789374a9eb06740cb8ec501d23cbaa79c4bb07ca404aa78c3c308420f92a77d01f0dbe1b2452054ed8e7616843ba54eb881e0fc2a74c24900e9539e2d186c50e7a1dcaa72d3ab0235538e0ca81991d8a4d2c80854e1845a0d4aa6fc19d29bb4ea46d954db80fe0334054432781c2046a18ec327063a1c42a6cc24921dd535e116822920160bdc7e154d5810242d2a69c0e3292d5346005801300e9533e004801100e9533688c80fe85e30be41788710a997103c24a54c980d201b429654c7878a0f9aa62c46907c9494e01d83c124a5530e1788202a983093c32d54bf82020bcc17d8710a97b465ca5dc6c30c5152e604180850d2152de27394b0a2fb14748be8354a6d310a49b4540b847a502aa5ac3c10c260fcaa59c07908a6027a15bc6a5056d52c609f9304a95f033405354ad805a034c03a51b7882a02fc2298079236e125aa55c823105d52a635091c488fb11f42418690a94f102c0368821091e112c05454a580de01c4310865ca6e710a49b954a38b96073aa50c6010611527e09f84e7023552763ca8809069d526e27880ed023552660749128a92f051407f50db80da436aa4ac22903a207a2a49c02b082e4602a48c2fb286522ce4598cad02d632d2a3ed47d030205ac590548f850a0a2c06a80a8a91b13445d2548b8be6440e43a8882992b440c10f45ad992216b464a5489810e451aa43cbc30b862efaa38cc5d02d62f42543c689150d2d7601f804126b52aae5ae8bf918620b9c5b34a8b81762d3a543c28b26b20a22542cb5b02622fa24fec5e713fa2aac1ea8a8b13ff18cc54349fd8c7a18d454283d5155d27ee2f285e713f627fc31d89fca38f51c463b841519112fd65fa91c7180d5216173933ea90704d40968b74a9030ca4110547f80fe02d2a3ecbb502d22cbaa3dcc3103022caaa3cc031005a0a2a9acc5e50bd64d62a3bc1450a5951d606580bd169d2dae21383e8941704e407080fe940b282c50249db8622276a5aed47516d60b845ae547585c60b945fe5425878250925fac235045e2fd2a39c02b00523002a38c41d083231ba8d7c1d1235d51bea37817d02d62d62a37cb6b02ce2ed2a36c0c101922cd2a35c46907d52a5654a8a98a8cb5194597817b16d551960be9464a8d3004402c80a8a8cf0bdc576546583022c72643cc87185a08ac60e4c87847208bc6044bef990e2fa45f785a917cd321ea328c830b5a321aa32c5c30b62323aa31cb750b862dca5abcb7109a22d5aa30c6c7248d517e44c881306e151761488b5496f312ec5bc545b96da12ec62f54598282486aa2bc36d031e2ac63db8814955717942f38ab7155618cc5585425899a5092a16c0e30205282e3198a0a95e302e48c04aed8bca17aca164aeb95da2bac31e8af095db18d431d8aeca8ab43643f75453802e02a2a28c5ef17c5513e41387aea89b031c156544b807600dc5c84a958bca179c54a8635152550fea1f874d0e9e30e2a1fcc3b0ea23242a1bc5bd17d650dc5f445bda87e170c2de8c8ca87f32142dc8c82a87750eca1f54498ce214e2a23c5e50bd60924101522d8d360f54916544597c612ec5f442b7856e1b72a21c5c718dd51062f285e907d150fe5f385c117d150f64398794a87717142e38c82a8730ac412786d8a86f16d45f35427805e509aa1acc0716f60b9461d54338286486aa18d431167205ec5bb543182fe060c58e5429992605b4a14542f99121b3c616542d848e080a63fcc7f191e13445d0542b847e087aa14cbd1192605fc0c18b7b167a509e0718081228d4ace39092b28fab10943ea47998f32145aa12c41b0b520fc4934d2690929508e3ca880921e9508620883c10976) (ReplayFast.packedGroup 6 0x51c41841e19c7e007c17c81e1203248cca8e5421818a405a919c4d1024a00741e084bb23664e8416f82030bda0f6c1a68820a36713443d1834d901e0fc20f0c2f903c238fc215801d069a534429681cd28210d36185810702960d2610e920685f3103417e901283c338fc0928037004e014c0f0901908560bf480983c106920d34269901d2366015440e82f90bda0f6c25e901b0b92148a17cc01d05f2080a8d9c013001602dc03a814910633e1430dc0c9202d0d3619a842b006e014c06c80130016043c3d79181016e46ca1a4c3c101b2132c1a64335885600dc02980d902965344a8380b7099648ca17cc2d31c7e078480c842b003a308c612820105f2442432f86a50d761b7217cc2d30856005c009800b003a541c17c865b24164b5217ec01f26d1078600e801f2a3a4dfc3d687a5024a186c9d085ed05be080a088c125006e014c00b8429202e404c9ca94a71a29014e00e822700a6044476281e1201608cc11d8fc3203e0cd4212842b0852405480c901305fa38fca8582df0692080c2f6861a85fb044476281e1201608ec80f8335084a4054215901909a210a480983c104663f0c1168fe700a6013c11380d9003a308c61282fd0c3e0884185834d821e1ebc41883f0866b0784805823b203e08cc7e1822d1fce04447628227003a308c612834d01c60bf4797861f04420cd40d59010869b0784805822d1fce089c00e834d043d4dee0d48db28c3712ec1e0937f289e0f6a1a6c01f03c2402c1198fc30476407c9b490131c7e08b47f381111d8a013c3088621202a186c80c950b09a20d34a10461b83c2402c1198fc30476407c1168fe7003a089c30d861f26ea04447628c23184a4dec29481491f0a54a438880f12a4d54a60888ec501de549e0ca8f2ea6f70784805823b203e08cc7e1801d044e080c2fe937503fe08b47f381111d8a005c009800b18463094905937b0e220a240778f2f032a3e14a92c1492959186e0f0900b04663f0c11d901f045a3f9c11382d30606442486187210c36197ca86c6a50db9535e2a08570a6f70074883861f043a0b6438851b784f24e7405442fb8c06196a0f0c1111d8a089c00f8c23184a46dc80a950d05be0b4c9bd82fb1c7e078418393692026542c80c814b2a0e10ac26e852d29a240740e681a11f090786a8681e1044e007417c8fc30452547a17dd37b2a1a0b4c0f08227003a308c61280e705f6535c3888fe70c3e0882a85c4d1009e4e843d1880f2a154dee0f0801d26f5548e00b80a6a827504c28b552182960d92a86c1e102223b1411383650286051c71f9411aa363e129bdc227203e08bca8f52458c4208828dbd1b7282238fc0f081111d8a089c00592451f0a051c873937b2a1a3f9c117901f21de033c0da8db2aa1b04447628227003a308c61282210c4a5432a08c1e1044e00746118c25028644641b294d728223f9a922c1112a363b128dbc1e1044e49141b281471f0a0444762835ba36e0d6aa8fc21d1fcd46dea7a91b6aa3705eca6f8d14a48b1be43798c23184a0bc43908fc3045208d47f387d5203d0d6e0d0901c83c3005c009800b003a007c6118c2505b20d6c7e18229046a3f9c80f832b03c2188421287b124161c443ea92450bf2475a0f0d01506b63f0c1148fe7065608d480f82d9061604447628053009e089c06c80170026002c00e801f184630940f0842b2a0e132c905810f0e221ebc9ae88312a36404a0f0d01503c24062a85c05327a70f041f841e181b20444762830b009e134408787ad10461e941ad8fc304523f9c1919011065608d480f82d927a6547c80983c12a16014c02793a109760782a8fc1111d8a007c6118c2508520fa42ff950ca7a70d6c7e182291fce0cac11a901f02223b14027801f1846309416f93d30e420bec71f93a12026545e21483e886b70c2c0888ec5009e036400f835b0e820cac3a18fe7045e407ca8390190f624054268810f0f5a1e94411951705be0bdc71f93a12a3b4da4809551780a6089c00e82030bda180c80983c107b612eca85d4331c7d1ec6212840886b70b6418581111d8a013c11380d9003a308c612835b203e08bc7f383232022542c1788711040617b430290132a2e132c08787af10621ec4a8e81b920395476265901f045e3f9c029822709c64054a8dc3c107ea184410f47b18f6221942658c2518461c44029804f2032546c80d84b72a331d3428c5517984a308c16c835b2a161c4400e822705e2080c30290130bda407c1178fe70646404418581111d8a014c02780d92a2e4064a8c90152a3a043c26781b527cd547600e82270406181480985ed00a61eb4411951b203612dc1ee8451202d546e3d888650f5a208c0888ec500a6013ca488e3f01e612ec1ee844b0aea15dc2a085a5203a133c28b55198782134408787ad10460f6c25d94911c7d545e808814b0a4614a42119017202a0f04a8b87ad10460f64228901b0b9e0eeaa8bc10f09a6067c80e85cd1f09542e80f822f1fce0c8c80881112a163b12a8ac1ff283a080aa89c6c9093554460b78d152a1f034c247c46901510d6e16c81111d8a089c00e8c23184a0d6c101848f0c025436388950b81e206ac7975507829654221adcc23184a0bf471f830b003e0b7c178835b095a03c49b48f2f2026541c80c9509885614a2a83c1111d8a013c06c93a10f461eac087937f099e)))) (q (q (ReplayFast.packedGroup 6 0xdc20f849700a6036400e861f272920c601b841f004e014c00b88310972406c2478d15018a460443081cf0b4a186e3a6851a885b407c80c841f002e05ec0bf861b1a2a406c216806d091d0be6762801705f201b42109017202653e41a482fd203238fc25d8037000a407c20f8497004e014c00e91810f261e9c41193a107bb0f7416f85ed0bde080c7e14831806e009c418883d1f0920c60648830907b00dc01383490f3216940e74349818a441a17ccec5006e001480f82fd2032107c24b8e3f0692132c30d8f8505f220f480e461b804e014c00f817b02fe345480d90170c360264418c5c30f310be61a484cb1d8a001471f910d203620c4797816f03520be2418cec5003a46cc80881b5106146ce907838d06ee4b8c873821d240e53bc80b510d800a407c17e9019083e125c71f80d90026007425c81891a2a52b40a3900b0ea6146442e861f8f56043c185821d0c3d0d267628037000a407c17e9019083e125c71f802700a6005c1a48797108220f480e8481202e36cca7a81a9036a3e1479790112046406c0c485b51a2a541424a50238b96150490783a50b4520f60d081ad036e3e147978831a7f236ca1a4c0b7069240740d681b71e5e149e9268db28693120480b80bf1b65084e309821285fb38fc1a48f8505fa546c71f4349892e001480f8e3f004e014c009800b003a052480b841d10623b1401b883d203a17342938075016e033c3ca8db3101206d4873900b0e9e0d4c18583488a4f0524293483d907a40544188ec5006e001480f9017083a052424b8e3f004e014c2699023084e404c1e083f1101e44263c39395220f02fc17c50238026002c03a80cf036e36ca41ec8311d8a0524009800b084601d40678db309c606dc80e44e38846052427185cd0a4920c671f882781d23cbc3d780e91e5e0524069817320361f1e2e781ce892f38fc0928ec501d23cbc24b87af82de345224bce3f024a3b14097900b026240640968f85009201440918005203e005c009801d295a108c21390152026405ca8287af101e20f436484968f5f0f04a5a83f31fce1844a40461f8276051c9034335897612e4809901b085253120f5c2e506a9044600b80b481574eac2768528800b02ac7e18e3f000a03dc07c81eb066a34540b781891e5e406c07480f101de3b14088861f20321e8e2e781490a59187e0888037004e014c00e801f1846309425d901307d2405c2f685ff018a106c38891810f261ebc3e194951fce187c110830b0e864dfc3d89014866b005c00980d301520a3480c84bb0972404c234901a851b10aca9241eb9f0a059c0bd8f2f1a2a03a4a6f8ec4813312eca7984692025001671f833506b63b14a088e3f066a0d6c76280ab1f86209c79787a31a2a062480d800529a2026441890188133405c05b8125006e009c02980d9003e106c8c087a701f60b9480585c10f32132c26784d1203a40542e5854108120ebc8ca85a2800b38fc055833506b63b143d18d15024a00dc7e1802700a603640a481472032402c17280fb0f4e1f1c04c81e503d64cfc00285ed1fce0a343ea9014851b10448d9409980a602648c0841b202d0a0e141867d05191e8e0928fc300a6036400b8013003a52b406980a70292051c85a82652032402c17280fb0f461e9c3d587c7267e3f9c10e9107061618849bf9014904f0d6c762812500a6005c009816f02e6345480d94ad01a6029c05495110292051c132844b202e404c80c900b20460b949d087a70f8e209c0f2800507ad0d6e00980e91e5e059c0b78f851a2a04eca56433580da102c212842b0852405480b9019202604c408881e11d89044621590190852404c21290150782405c20584d10222203ca7541e1804e014c00b80e91e5e05bc68a93a9015236cc225910c815738fc0138053002e004c0558ec501d23cbc0f083351f0a04ec1ad910902de05cc68a901b295a034c9d480a92a2210946d9844b202e404c80a910d817e494a884c13b003e4da480984bb097a406480d842b1063173c296435b98463094098812f2032402ca7b84ed2a0d0cd671f80ab05fb53ec76242f9a9ba34520f0c2fd03c2404a055c2fd202602ac0f0c415202d02ae0f0901505fa404c2128e3f024a00dc01380530026007400f80ab27260be403480b70f2e1e8419a835b1f0a52b40678d15202e36cca59826503fe0804169910c866b005c009800b003a308c61283352a0e0c2c90582f106c90be600590ef02920d6c7c240ab83c2405417e9013084a38fc00e9019097620c42f680ab03fe0be480591090bfa17b425d8425024a00dc013805301b2005c00f8c23184a4f9c1ee8821104620743d5885f0f261ea49d0942104f202a49d684cb021e0d2c28c5421a84234529f3c017089602a49f351098976049401b802700a6004c05b8055103a513c1ee42f98bda10940928037004e014c00982f900aa20741ee844b2212513ea088069295a4f9e68a8453202d442600b800b21de02a40a38d1502f63e12055c8310c0217b471f81e1202a0bf480984bb024a00dc0138053002e002c16f82d303fa4e8418187a7104e46041ee80b7089643bc05581471a2a03047c2483183c2405417e9013084a38fc0928037020e009c02980d9003a080c16f82d327421e8c3d387ab0f9a460417c91090c2218847f39207021e084c26780b327cd0be600580b721de) (ReplayFast.packedGroup 6 0x53440fb80a6a40f03541e251b781a249328d9c149039d46b60d28d74a33b47dc85f8522a2af023c0468690a21b455c10f510985a2008a883c6bf08721a8c34850ffa14a43060ac8022a0330b1418d91ad06d5405620a84b708a20f5ea0983d6a0271cec8e1500b8ec249e27e1c6a323ea30960689124904f0b3418047af8d660a6a238c59914690be617c847115491466380917688e30be40f08555104e2b6c28c854b0e0212a456684710b1a45dc57c447185f2209c3d7855503c22b6c24785190a961be438789390ad229f42578471028e30942548acd1cfe143457b4c2581f20c0c4fb45198aaa0be441381e115b615a453e8af70b3e2be42cd851915331dec57a4a93a64227124f8d0c10f7e23248714335866a11ba41ec3a5251520c616a83a324f511c68b7928d295a11c493e8474904f07842b48adb087a29f23d7d32d03c2155456d84a90b36152a17cc56505f11eae2f485e500e20fa23d3c4a90b3a152a30fc3572225123e0a080ff26de039c2a842f983c2155454e856714ee10f417c83b1091e2b043bf92211571123e1c683a7074a289c52889bb0eb6053c162889b10221fec2cf854b24d612a4559918b15350d6e00d801f095e05742a842f9891e2b042aa81e1153a159c53b843d06b6152c2cd82f90a331a8c35f93fb08de0f0c87f840927a25052247c55503c2467454e43dd81a60f1604080a686b7078454e855509524cb41ad919d15810d6e25784b10ace29dc21e8919122e15541ad853d0a9e056ca01802286b712a454d85830ebe1c2c38086f9275e29440a7839906b616dc7ac435b8962057404085471a7e062473741e18ab607821a6c6a3049a461423743358d56029c23c42f98efe2ae20f0c55f154902ae09e8325023102668c088610a35014e244919729e210e4361848c800b0f94a7883c5090d0006000807300de02ac26587ab000a3b140708e3f01d23cbc0008073003e0be402984b9203602643d740538156014c80a84cd203a001476280e11c7e03a4797800102ce05cc7c2901b0b964a32029c0ab099620f40028ec501c238fc01380e91e5e0004039805301b2007c20486c303c20d346d980352302059c1ee87a71f0a3f0c07d82e5035e439c80541e1800201ac00b9017017e0d6a055c83d000a3b140708e3f00020364055901505f2123c80f8249049e07847e1900b20320b9419a80fb0f5221943a88518866b123c80f80ab202a078480c80051d8a038471f80e91e5e007c19a87ae891f187c80980051d8a038471f80e91e5e0004035801702e605bc80d848f1a29187e0559015000a3b140748f2f0c3e13dc80e834d1061187e4139019000a3b140708e3f09760f3c31880ab202a0004039801f13e2187c3798a990ea6402c1238fc30c1a17bc54949f1904e40640028ec501c238fc0008241047a402c7e182ff0ea60b944f848278156078480a42f9800a3b1407580ed003e0be480b41e1800a506476240ab800a3b14000806f00e6007c6118c2503c2104420684132032404c80f935d0155078641e80051d8a038471f80e91e5e0004035801702ce05cc7c2901b2a22404c80b81e10976209c80c43dd800a3b140708e3f01d23cbc0b783dd1a2920f60028ec501c238fc0748f2f000201bc0358073002e04c480c852909ce407405a8831836236ca3d5c5292031187ea5d84088c3703c49bc434981723452109c295042500160028f85202e0d2409281291c7e402c0718f2f0356439a1fbc6a70c110d261a483f71c7d149e13c869087ef038c1fb8f2e892f0f04a7543dd800201ac00b8c23184a05cc05391b720350d261a483f71e5e03c407783dc87ef0004035801703520d6a1eec0f5004e00147c28037020e0004037806b00a6007c07982f90f2e21041a68db3036e4074a51901b07ba062468a43dd80d64d9c946844b0b4a12521a6c00100d60442002c00100d6065479794f50a4d000600280e301c23cbc7628001032a3e1217ec42300e90be6205841d081e407c80a8c23184a105420d901305fa4062000c0050282000417c94d085fb4d749c9871085f3038c79780e11d8a033c9bd40018002406403680050282038476280e31e5e073c2e681ad2039000600280e11d8a038c7978001202a06b4a714001800a0384762812b0816405c06c801d09a20d348098429203e0be400083f701c23b14095840b05f90be60029017069a404c214901f01c23b14268812b081601b401b8053002e0be442e93951a2a123c80d85b50c350d360708ec509a2102c1e0834d00560384762812b05fb00dc029910885f300140708ec501b2007440787ab107a0fd2002c0171c7e0be40748f2f10620bf480c80050976404c25c951120350d6e05a8db2800b20c430f82f901d23cbc002901f05fa406420f84971c7e009c02980d9002e00741ad816f02e601b468a901b2a064ea4247844b1b66404c01a91810f261e9c41183dd01f520c617c80e91e5e53f471f461f8692405a216c83700a90be67628037000a407c17e9019083e125c71f802700a6036400e82f9202a13442168f851062404c30f80b70f0e0fde40787ab07ee20f608786130616547a418c2fd20321344002901f083e125c71f84bb078248cc7e185ef07b6208c42f95188c3f405c002901f05fa406424b8e3f002e20c4038861f1a2a123c886901a8c3f001480f82fd2032)) (q (ReplayFast.packedGroup 6 0x484aaccc49f2b314b0624f92c0abc710f423a52ed8bbe4bb2af0c7070e16441aaedc4390d7e1a8c24391f5282a576c23955df8e864832aeed4af0915576e05180a501695766021920b09f603caaebcd3504d23f6aaeac6870e21454e1689152aba7055429c55d1a2121c422a7c4430a9d573e08d833ea8b7516c63255cd8352378aae5c1670985572602080430c5d571e10688a0ab8b0b541c055c383a60d02357c6af0c761ca430b55c18e764f8aadfc841104a0f62aded119020556ee22185910a9d1fd642887f4ab73186c0ae524f8e42493aadbc6bb24a556d625f8851112d56ce86182feab6312a438855af85b2008a316c7410c594afe24f92beab5b19c41b855ab87aa4ecaad4c1691165569e1f48478ab4b005c07f4d258f72063a691cd2508a2348a3edc27103221edc3ed55a390ce14e2ad0c8110a72567e33688a4ab3b3d04a168e56a91f07f4ac8801b291d1bb614b913f0c2d1b9e25086b304ae1d6c34b90471f7e1b9c3769594ab371b0439c8628ab331434261559784a22262acac75b10d621c445291932adf19bc1b9554d884e0f92823c55d2add39468238e512a9944ce3ad81571f7f157421991329d5716643ba4da99f7e36a40db8eaaab1f00c40168282a70f164c9fb4609a70e563c30455938036007c0ae52c18e564b02ac8d27f2566563e21483e4a5b710e423a504b8e424b6a694d04b08a634a227ac6a309e92a5e3968a96ab1b027434f8270a26744ccab7558b9c823cc40b78d16ab13398c69a817b1f45561e2868ad8ab0b367c75081b71f49560e07480aaab03061c0c48fa2a08f553425c84bd208d52066d28ea7036e3eea8d6d481235a3b92a40c1a1033a373a7cbd4811f2d394672884b71ca93e5e7cb8e9f036e3672a40d4811db206946b94de99bd2388c0db8d58aaff340c64e81b7198d55f60a1936eaaf705c4784557984b64ae2abbc1a51ae1453e9fa914f06fd55d6589957395fe18d458455718c7a2c32723c4bd1cd5346e380855288d7391c79a816f1a35118e231846b0d2155be250956a9f2b3d047ca81691a5155b60be8181198555ae2198538aad352e40545567a91e020414555658f3621daab1c0d5015d558633a868308dd557e07c8e5aaabb07d4011555baab63e128a5c01b22953c1e783817519e5556e68a81691e5d5566a5c9408aaaf015442384948c1b1824306842107861a9c1f255558086101401155538482087a92dc529282e496a928c6850d121a3c9285551827e046aaa7c63b15f955368268e5709764122aa5d4010d060f32889c3031416444a259d4f10c0e10949ff43cb879612ca8b9d1730d1e153aaa4c0f9141d551e27291290a0d551616d94f90701550632e8608a7ff4ffc32e8606aa6f54dc03984292a81550e10f833aaa8307fc304553f8d3209c21fbc01f07ed54f63ac84a1114554ee30490b10c1d54e69fa914f070154de30793ff03fd54d635186bf087247d424394af282a11caa99c4390d4647d4a578474aa6302040565357859e54c407190cb26ae0c0aa98c2cf276a0804037824701fe0c0aa97c2b52a1954b612b82c5041a0c5414b87e30ff94ef637993bcaa5704f408d4a75887a1a8c8c7498394ea02744c1552985421b7a8a9c70f05a6454c2a955278892008aa8fc4af088e152aa8ec43d2289546e35f85910919546612d8284aa2353e49cd550b8e2a2af28f2c20d23ca53caa2fc2570d6e1d6ca2f5191841a4644a82c63523cd53f612d92e4a9f71a94348516b8d4a110c8b553d589524f52a7cc019003a057aa7bc6f30ee553d600c8259291d4f6e056808327b5522e34a8633291653ce31991e6a9df0b0c1c29284a6f709349bd517d826e45f2994c5e7265126fe3b089bea60f1d84983518f8ec2463a8a4c5df22910f5e20b83d6a97f050ca5f535f8bca4d7a961c737258548363b0920ca153159c85443c980860f22857c75b215d538e034936e842708bc10949f18b1a27c2089c06302254ec639a93b0a6231cdc988523d8b1648f2909c71b2425413e829904ea18708f486154a7858a529aa48c6c12921209e1ab8826a23f090c88f54b3817e52ca1adc44706b552161149484a8731a94a1c538f849e4e3a9c5c42b271507062bc81c0a40b162c90254df8b2249c2856c591215953762138528a72704fc9c942fb84920bea93cc24924f14dd61249374a987091ca61432782720c9a9b9c24926e553161279520a48b090c922533f84524cfa9d9c69527652a1e33b8a86a71b050c9c653d18d424f42995c74126554cf6122933ca69704f49a548b98e5e22e2456c72f1159226e3ad889a820b05040824879805e21e245bc73d116d52be03f94aea97705049b7541588425052a5ac427288149fe390927ea43b074c90e510b8062442aa53c25507260daaa48c739280152060ce81a11b8944261699108a89f082419e524f8ca2493aa10c1550a6d507e12d83a52155504e15a9220a8231e243b453fb859a0d5c4e553e78e8218ba9d0c42b0a59469612591a4a72b09140ff539389da04729bcc14326f140562da901487ef0f941fb83e8a6ff106c0658786a6f7468c32e42fb88520bea9bcd49129990fc626685a907e2507c28b43f1899a0fc2968c1ff25a208029aec07300da1aec15e41e7845e17bc0e881e6a4fb19ec24652798c06080a929c6a50db548ce07f921b002e) (q (ReplayFast.packedGroup 6 0x24dc49c96130e42493cb2b830329760ee2b2bc36323461b72b09c52f0ae25152a8ec0f91d05464620083cc95df1cfca00429795b62be46318aef052e27dc07c89c5073a27dc54c85e52322040c72d838922d6263254cca9915f1464616e815906f52bbe56d829715f21cb4631877b15de27dc57a834b058203e44e2839d23222bcc2f386bb2a3a584c2bb96559cda50cc820551d93ee2bbc3b0951d09ea263412f81e3040a3f34a198e28ac3b051c0e7429795f2318c167837b222e1a1433e877b138a2bd41ce92a9052e1b72954c1150a4645a49548acc87bf4acca47959124fe07f412e83df2162467c035961caacb5594ad552d589524b52b26d27f2b224acc0fe90b1003601ac126961cac970e1ca535439848e44e4a1c5649841a20443fd83148e97157c3a55243803a05723cdc0f90f36490a50bc39f142d591e09f93a0a9f7163498852cf8b161da2901c0f9196d4386254859b2c8a42ea631cc6314c2480c08a90e0a407318c1c88a60a1c30e544d549c7871e271a738d3ab0241319625485532c9a446a631c115240629846318a352bee4654b25875b0e2e1cb41628acd15e6127c45187f911065952631ca61240604547388a350a461d6c3af81150e2e1cb41628af9159a1dec24f850d2c8e2bd4631881111461fe422186bf18ca0e1cb2b92cf1319319663282c50eb64384a53825129f62632738c115146a298490182c515f21dec57a814f2c922bcc738836d1026204444387fb2cab2714b28c72d2ca139c61c3898d056a39c2b24d20314c22be43bd8af52caa595cb24857720b9595e35d83872a5e2632b2ac555217d594e40b8372aca308348f3874f0629593e31d91bb913646ec8f3564d887a15dab24c59b25a558c63509630a59f2bcc51a82b5076e0d1c96789c4ac8f1c5cb235203a406592453095ff0ae2319c08a8717146a2b6c39684a102aa2294aca88112891199e3338768ac97148c2ef8c630a1a2b22b24c115146a0b145305449a8920dca921c7ef05d145ee086858902a245ec9218534ac8f127c2868c631149472638b91c8ac8b1cfc20393df2c87526428356418b1658eab1fc243044558f610686aeac770e44162875b0942055cb1c853b0ce219b486f88ba90b30b14286849f0e5a1c5c1c892c318c62162b1cc391058a055caca56378b1614d2b1ac66d0a7158ce0a081ceac070a9479751cb8e82466e0e9960284df1a54152919b239609bab17c0812a054d5e1d19356abbb143473054558d7e5774a0a846e85db0b0c12a81e306e25154176552990fa1f64850958d0c6254a2ae5c1e30712389aacfcab10325432625490c8a3631c5c24f850d0f3646c291ac58b246a4c82a27c8c726414b7634d92dd2142077431891390db14806166835706793ea60ab875b25d25654408959f0a75045638b92f315f21c9c3bd8af5240204541c683a314c2271435c8fa9159a127c286858d264220e446188c1131a213485b82b529de27dc1ab93fb077e2bbc17c84bf07aa488453e4fa995ea0a5c738d0bf16db48842bb4297a17642fc2cd91b723ea15da08ad2f315f2480414b8a6126ae27144fb80f90e4e1c5c1d081150a462b3424f850d0b1a39ac990942d28b2230c7ac8fa9109a572a08ac9c5074220c44c6935713ee0e243bd8af5127224dc25481151ce250cc5b690c90e461a848eb4e71877a0be4a2c916f1cda393c3d187511cd504569ab81152866396a08ac2b90e864d5c16a833f067a282c08a88931c9e468c864874f0e4619447384297a5e62be43bd8af50e4e1c5c57c8399052e27dc16180f9070a53bc40887f305d20d1c1dc94591cb50a5e57c8399059a0d5c1db82a1056a27144c686b904ae431441c88130b1a1f8c56682970e86513a900d2f315f21c9c549d2012c5e1e344638a92ac63192436c50e198c643823a5c4a101f21c5c1618155070a1d2c29c86710cda437c1b8562f95b64804aff92e0abb742fc2cd95db0aed58b63428288ac571a843035357a4ee0b54ad98357222e1bcc3a0940306f64d5c33e8303221a282c19d562987c20f32a93d51f2a4e152a45cc6351171589e3528288ac4b18d48cd55cfa806087aad9c83105aa0d5c30f833d141656caaa0c06f06ba573aa11c2c304ae0dc244bc23728451d2e161871710d621c43c6884d0fe6464c26182e906e21d2c3378896aa6f07fca9b9540a8bf177ca2f562381ae588611f82bcac3f1cf41d391c2ab5f0b5cad7561d81520a0ab05c69b2c1551e63478447089251e4011561b815a54c40428550ac33053c7b65617893e557695788108c1355743045615895216742a956138ad229f2b08c7a70d06456ab07c031005e0c1ab06c59f0ee9582e1a383d50e2e20ac42692dd214207743a982ff01ea1322b04c4070e7e1b0ca0056078e061de2acbc73f137d488e41d887d0bba1a6cacb9222ac0b192496441e585960b243c287c103c9572e0b695caabbb5774af85603847a087ab00d41524a157fe0f08adaabfb109c29655fb8036545a7e1cfc3244157e60748340abef1cec2ce8774abeb167c8bb4a9793ee2a5c51a55f3a8aa53ba8adc59d22b5469e08391a6abe31a8c96d52a98a1a4aa27d5cdd71dd606747d555ef887211caaf6c2090d5d57ae0c38cdaa7831cb49e055e9884e0fb2af3c4dd0a45557601980310c1d1826aae8608abcb033c89252138942) (ReplayFast.packedGroup 6 0x45e271ac14f25392f06af98b9f8e2e0b14b1d485984aa2164b2547db888642ec8db951a84e3199c1df4109822a04241389135173e1f6c0e1945907664a2c4d289f3029e1ae44f849e99a423e440b48f3a8fb70e4c3b1830b2cb627a41d594330fb52e7e1858b9f039659624f4cbc113e51f6e1c2955e84e30424b2e811527aa53a41508e35056a1f6ca2c83b3251609c23edc30b1c6a0ae4b3687db06c909c64f489710d3e027412a82712c9538d671a9459076659a271ac58f09520c2cb36943304960d94290813d0a021cfc71a566d8ec60c2cb2d54e982120c2c08a8b9f039653a4b2cd6592cd70d94b31c24f0dbd59663b1830b2cc553a6a2c81cb07260c2cb348347075e0d94a748247049e090471a873f0c5244e44b896592abd59a694596578ef62832ae0c385134938d6185928f0ef62c2450689d1252a03e41068e34a9d30b1438b964b10221fcc3bd8a0d07064c6a5cfc3bb0ec60c2c1d547db8b1e4f3a333c06b00d20d92084c1150fb6199c08448598f225632333c3930ec61d5c18583ab173e1dec33382b513122f042c68859021a4cbc2e68eec973f0c2c3b183ab05420b143ab872d29d24cbc5cf825507262704b2583870d72204c76d88390fc606dc14d54e987260c2c3b183ab0e5a596c5e083631382047c1c386b91f323b6c0d0883885471b7ca8385d88213045418587632cc60d841b182c50eae0eac08f83bb02121dec33382a3173f163442c85cd173d0a8eb378988821304541dd81cd0616047c3ab872d0ef6199c08485790b9a21644e086b9107104261c982c5173e24ac494892d138201d41c386df20b210948088edb0196415c1518109227544d63bd8666973f1d5c3968717093e53ec2c6810d10aa2e7c451466787260b143ab872d0e2e2b4c2c6849f29f6215442b86668fb7597408a877b29d21f6c89a427584ea09f4348513587260b141859135056a25ac12b814f06e6204c40888870ff65944b2b5135858a0c2c4e88257029e0dcc4098811110e1fecb2895c084e30e1c3c882708fb709943bd93d507261d8c396830b07561f6c15c82bb2cd2072c1d99331070e34b4818809d0ea2242c484913520b559a618587630756163c1c982c52cb60d1cb2583871022417c7cc87fb03420c5a3edc25505424f54546869f2cd2070c1c3809d0ad2053c3ed56698b1e12a41dc83472cd153a608a877b0ec60c2cb31836306c253a4b36876307560eec0e6966b2cdf1a948eb566b91be236cb35566d86161d8cb31836106c61d8c4a7895307560eec0e6966ba15a01d2a74c11506161d8cb3183470b1e12a4b34825504ca0c2c3b193d507260eac1dd81cd2662592c1c38813202234b43ec826929d23f52b34c393058a1cb44e8964b1026204444387fb2ca20c5c58481072ccf1cfc2038506a9d34f5401881dd04e6242c85694e90dbd59961d583baacc70eac1db565d94ba1decb2e5661856a0efab2ed65d15c54df62ef937d23cd2f061c982c50ec61cb4185810d29f6596c42d8347178159761c98763061605840a783ab1e8e0e1c35f965cacbf221c8f343ff8c9a1cfc35d83ff0c4d5976a97898aacb70eac1dc55b58bba0f54ada5659870a25c2b2bd0e113214b4e2ca92d2ab2b1a9c8a6959500454f7612d93dcacab0fbc283949909f9590e39f8500ab83438458455a182720472acac3e108dd559612982a52b19045608a829714694c0e1a59302aa7f054482354918e2e1774ab254558abe5126250872d0a1a45ea304c6a10e4218221efd48f24fe0f7c12c94f129214cd612b8387013a0a941b587912a7d4a2e1a580f9070a393249cc7010ee10a5e14b928b12712e563518add8872515249cc2970e2e0e343968939172a2b7453095a115b52b765318add0eb60b142508155264f157caca9448a5ab1cec2ce84a922b64f34935868309665854b2195c0972b0a5c5ca928b874a4a2a18ad32706292e563968297071a045438b928b14c21d6c96a8523172a271296ac2c50b3a3194935814d138a226c4098811110e1fecb288af2972b2b340a7849f0a1a04345ca963097831ffc18b4b95972a2f02945c93915f12a4e2f392d492731d8c54c872d127215dc53e89c5251648d485f8ada92731cb449c852f152524e614b965515b6271494586bf126e24e453a90baa5171cb4566928b0b1a215c99a56558ec60a5c08a83aaac770d2cb1cc0f9070a0ba2b18c257058a1cb438b849f114a204444d836b02f205c48d85103aa0a440c8e456138ec20dfc3869106ab430b1425087590e5a1c5c4e292e92c7620442bc92ed24d62bcaaccc2c50eb2055cb1c9449ab42512268dc59f0886346cafa46679186199c451530f8d7658c2954c5892c754a2ea7d8acc972b0b140a6916911362e5486f4c6384b249e214bc115052e28d254bc7172b310a5e6318297022a1c5c8ca9137261e4a2c2bc814d2c2657fc4e28adb15e61d6425092df0bbe21ac9548a96ac27318c14b859f226d54f691091b709154aa663182cf2c1e0a5c49c92a90e764adaa0dc24b22214aa61cd92a8a76b1a1433e922105720aec36b941b24a1493e03482bc9f7f0b3c18380e32769319e8aa84a10a7219b4a9e429795f22a6414b852f18c627141ce81e10ae2319c7df89f7069603e4b2a4fbf8d721d6493b82cf222e26341bd82510cfa1a14347814d249e29f434f8fbea49f))))) (q (q (q (ReplayFast.packedGroup 6 0x77e24f879c838f1bccafa419187be1464084872d058a054c14b8a910aee071c0ef8153052e1e040848b1503222c1caaf8bc114290646162872d02120f7c0a982970a322a442bb85650eb606420efcab11339071e2b28781162a1d6c1c28387142a2674aaf8b0703231e7424f90bf15b1054e28c871702121cb416285a512ca25845488569080a1b1c3c188cb119e1fac1c8814f178228540ef92851026205443e87d90f6e116c4ce8255013a054c139958d03222c1c11882a1038e4c3c1558bc71621116e35282b52abe4b7458341df82122f0450a814f080a14645488717070e267435282b52abe2c1c86f92dc82a70e1c12a85690e2e1d6c3ce878b2a52129425181df1026054a202c1090a322a442b487170e5a0b143ad8b151772101456c849f0a1a5244583845f142a4a14408884d114a12fc33783cf08b649fc4ce445f81f22e7c3fa8a9688b7027434b8813102220ec3ec88a52b1a19b4367845a880b2ee4084851915222c5434b856907be1c5c162875b0616053c9428bc11026204440a8a1510fa20ec3ec87b72b562c1c202899d04aa0274ac681930d9e2bbc22f8b11096a4aba5dcc109162a1464548872d058a1d6c1b3830b070a0e1c50a899d0722053c8de8ad9093e5244583959113b20eacac98bb92c6146f60848387133a0e1450a851906161014084814f0a322a4458a8b072b56437e43b90d911362762202c6a908092f1e39691cd10b2204c3a7965e97332f044f94859858a59248e6456da78a1c042a543dfa37a2e642b685190aea47dc8de83df17320d9c18593cd158e14340b08859029e3a5c94d8f6c87bf2e648de92710a3215d48fb83df0e2e1cb4162875b06ce05840a79285178e437a1efcb99237a146439682c50eb60c2c1c2838707be49c624f91ef158d0f7e8fb898b13ea29ec3ce8adf0d520f7a8dec109237a2ba22b6c72d0a320a5c28991ef0a461c5c162875b158e15642b6849f1916228c42a92c28f3b1c5c2ee95b507aa1a6c3ce4bcd871a58c25e0c39117811d2e3ad874a90b711d423c93850876545c8bc46f18d96308228cc2c50a320a5c28986f10aca47bc291885b072207240a787bf1382226c4098811110e1fecb28967515a1216e1b381610ae25862378c519052e04248de8ae9072207240a786f115b21efe24f92c3021a160c42d87bf03791bc6084814f07220b1418589d91136204c40888870ff659448708b108a331bc45cc91ef0a32127424f967b158d14663788b9923de1c5c39682c50eb614642bc8593158e0e440a7938a8a331bc45cc91ef24d62f349388519245149c63ad8ae1138646c61c8967c979b1c5c162875b13822b44aae966897331c5c39684a10abe529a378c71702121cb4162875b0722053c5e68ae927aa2b6424f86f10af24e2a378c1090e2e0e44162872d179a2ba49ea8ad9093e04342b5814f0eb60d9c18593f7245245a4258815d0102021c3788b9906da20449768b1119571b0ca074b998ad610f40c6818b24e2123c65546f1821a127c38b872d058a1d6c5cc8cd70de246c48c98187250959fe24f937ca37b042439682c5237a2f321a6c6a30dae0d3436e567d8bbe58c2b3dc593245159e62b48a90a7174c4442a90b7271559de2af8ae8aceb1ce4afa56738d7a54bab38c75b072258c44e4566d848a0efab34c72d058a0e3c44d8bcd029a4e1c563415386e2054c3c2565da9720ad4a0452c38b064b0ab2dc2c5072206541b95635940e593cacccbc11349281e5e08a06aadf57dc1c6830b151a2744584910317822bfc50692d58e424b52aafc2b503fa58ea854c6490c152ac60a79285156242a2a74d16f0f452bbe2c7844324dd1016a47959103fa5934a7a8685080a2bba942c2c507224a12a53c3912b31473616291cca79b165c9e6436b84ae0daa9c5d56f11450f9e12c821c87870f0c1f350cda16e45548665327821a2a6a96cc50f15354b3e35f848aa40b4b24563512d8d7e4b62867c17d1bed4336866853a9a5f177434d8d2e95672acca8289ba9c6b110c2c885529a5f1d6c35c825711312f360aa875b0e2e128499347658bb20efc8eb86df0cf61d92151c2a3077d21660868ac68ecb49bc127938a82131df40848297154904263bd83930eca0424571815510b22a345e6889b13a12f363bd872d2326557c4648ad325a62c2435a92ce90b30554219856110b104263bd87650efa0d9c297810915711c5638a869b0be521662c592050a6d1d963b283870e5a216469786bf2a5e261438b964090b31d941c3877d06ce14bc08494e88ecb1d9471a88150f1a20443968d2f179a157c0aa8859094258d271ac3931c6934be3be836702122a7242cc77d0e5a0b143ad83670e2e042425088a48ecb1df41b3852f02120e4c39682c50eca15ac4dd86b904ae44b440988112326221c3fd88c92ca21da455985790d7654bca9947658efa0d9c297810929d229dc3ad826504aa529c34f8859013a204c15087d90886164435f82732a36121c0ee94af29e23f745968d311a5e1d942268898979b2a744dd90cf0af22f324b7c387070a25bab2cc2b52c7744e4a9755f38b1a2b1aab5c3ef1159557e8c988c9102a1e3425385870ed219a429d4bcd8d7e2a740aa836702c2162c91e8bcd179e19a47e191f70a6d53a64c2929d856a59ba945c15524cf1584ab5479d8f3a1d3493351358d7e) (ReplayFast.packedGroup 6 0x4cd4415889d21161b4443b87570bba21bc217887f10a2436445e86f309b62b9c2f891af14de1be455e877f15ee0e644ad89570e26164485e92290aa61554547814d07aa10d4218849306e61bbc37582cb0592131c25f8769000e03dc2c6885f0a35422e99a8877038e2c4c35881530d2a1d5c2ee886f085e436445e85870de6136c57385f1235e29bc37c8abd0efe2bdc1cc87210d9e053c1b986eb0ed215e42c692290aa62b5c547959304320f541f5865521154cd62c381c71626136c57386f902a62af43bf8af708b62adc5474587838e1bcc58985f1235e29bc0a983990d96275412b8633161a18c42c386c315ae18a4398858d0412448a2f8c1c7157a054c589877f15ee136c573933515ae4f5454783d50b1e1a5438986f90de642ec2c38aef0be22c3443b88532caa22b299ac1c7157a2c4c3bf8af70d62136c57381530e421be422185910aa648a454783d5029a132c52291690b1a04344f88ef103860fb421385d8a4bf142c56b49cf86ae0eda26dc4db038e2286589877f15ed161e318863325922c3226dc71302a6071c2c389cf0dee1bcc55e8b13148a29bc25086b10e6627541ce9335151e162c87188c511861f8c443885729e62c3436192d322ba2b5c4cc810d1142497c26d533593aa48d455e49cf957a291439996408b0f071c4e78abd26ae29bc2c38b0d0e5e162c0ab83990ed223048aa93118abe4b7a2c3d35714de2af44e781c70432275456b87310b0e0e5c3b488c1216e45542af90ae84331b0c39086f90de616549ef84070a3e4cac10c49cf838e1ac44e747af854a1eba986c6c529ed4bfe24f850b25494bb615291e4838f071c58b52a58eb60b1408687372549071e97681c715cd1eee08687baa5db2af437992918d8a12848bb92270ee627542bc8af7074a0e9c2ab8a6f25222912970c25713a94b76201940085470a8c0e6924ca5ab110c2a942198c5e189ca0082190cbd4b0e21282490cbd4abe21e8552a50b1b0c9f4518f86ee463cab381f122a149c636a8690a3fb460c2e5914e94eb15ac53a90c6a37b009c01584c8a35f0e8cad94aad8802141a51dc6bd27891d962b590c682a71c843798aad1606054c08a8765160e28ec8e1878115fd435e44395eca14342fc2bb95db2a692b7e53a857694770e941d390a08ecb1c845818aad02a61df408a41538e421d9453390df160e2c0c556814f02a62b7c2af858b25be1dec4388aff23261afca9790c5131d054e37c85910886154c3908b03155a437c3b28a6702a628ec37d86f306ae435c35f951b090e46dc04386df02ba1f54afc50d78e422c0c86f89c9160d1d963908b0321be2c1c55691af237a2b7c9ab876493931dec57f4765928224fc8a7814d21ae27240e184430ef62bfc151d51b236e1d9415149c993921ae451d89f1159e110c3bd8aff0fb6546c9d18764a37b1c9c2af858b02a24b7c3c688c7264227228d8c587282222a28d7c5790e422c0c86f8b070e4e2ab49ab8a3b13924c8446188572622165456750df8de6489a850ca3b03be299a55bc59124512abe9698b0c95532aa455b8635155d423655c8abd0c7a2ab280cc63b0c662c0a645c88110da20ec21983d50d364bfc9094647a87a191a5e6c881278e128a5e3c57f25c12f0636284869773121c5cfc42308112e6615a96269603052403a842309112a4e1fe8488940f08fc0eb821c939b08a48d748cd828243da465c2dd0701226e27484888feb043476947eb815a54c4130837e8f7f005c034810087e310441f8479d8d461b72158c2b128711e2e34e96248cdf05ecac044f584be551225ac75f09e9044e02d8112894b1d7c54944a38e364c3222fc6a32bdd116e38d90a0880b1c6ca8543df807a4e3a0eac1d529850a5e035865e84e718d458041df87be06442cf8273052e159428c85770a2606441ef81df0d7a456c2918c8b0eb645b42518bcd094909ce20285ed03220f7c0ef86c702121cb43ad85a50b261e0c935916d119a0e343e1845b0ad2128c12b84a508be58c42ef8a07029e0434aaf889b1322204c1c387d92032525413944a5894606440ef916d071a49ac20283df0d7a456c5cc8ad12abe2f1c1c38988894706440ef916d071a49ac1ef84050d7a456c38b866f2b320e1caaf896a88b706440ef916d071a49ac28c83df0d7a456c54485df08b510160c883df03be1af48ad851906ce12942c982970aee148c289856506b6322c1f5908d094646541c6845b07aa1012251c51907be06440ef84a50b2615dc35e915b0a460a5c289856519160e440a781c908b61efc2518ace894b06441ef81df0d7a456c935916d23fa0e3422d856909461016b388ace83bf06441ef859f080a077c0c885190e2e0b1493584a5096a19bc1c78bc7140e2c24b269335132119be162875b13822734b0b9284896b0644935840503be14643ad8387070a12d41c7866f2c9a2e64b3e8a068cdf101438b872d058a1d6c4ca8991131218ecb3f44b592d659344d244a5832249ac20285190eb62a244dc91b114f110160ef819107be146418595f722b60e3433a86830d824b54b0a814d2c6a55ba0efc5190e5a0b143ad8405094a0a5c3c08565151a2bfc0ef8ad2894b0f7c0c8875b0b2649ac8fe84050722116c2b484a3139258c456744a38e5a0b143ad879d093e2b4488189c088b714643ad89b92c6229e2202d1ef0321)) (q (ReplayFast.packedGroup 6 0x116426491bd018a05ec07b81bd006e46aa0f2c1c7037e0e640a7810b191614dc08a88c5118221f485b836f10d24314128866503ca054c0e3863d0e2625ac2c389d083cb071c084836702a61c4c22d85f303ba26bc37c8357138625ac4dc86ab05161d9405182ff01c605720dfc10b038e1c9c35c8257072e1da446090b7029e0dba085c1c70e4e079410c85370216322c08a83990212189c0e184d5070e4c8446387bd04ae053c36881bf131602c443dc4432a35135608582192cdd079610c81c70a6e079428685090216054c1cc81090e4e1be43798627038627041c3814f12d621ec26a91f90c6a1da48a488c7020e4eda313c89d077e0d5c28a41e583ca08661c3810b056a0a840a981c70a6e0e6439386f319f625ac99088c510fa116c4ad898083cb042c4ad81c70a6e042c0a981e5070e59bc393896b13024c842b4960b118507960e3810b02a60e64389821909aa21ec0f28387130107960a981c70a6e322c08a82df0e26484c1c388dd12d623640f2862690f71aeca97462793162bbc4c44515870e25d226ac3872cde264210cc7270c6a1ad43aa93410ed1042e0a981c70a6e322c08a83990e4e1c8438984d50a2a1dec08590530542231446188c7211621f442b887b0f7a2c24ab991c90eaa2a340948133258206f4569815727aa2b8a085c1c70a6e135464581150732042452090531172230c10c885715a6042c96044d582a6071c29b8c8b022a0e6408487270df61bcc69790a105421dec520835720a62314461887d10ae22e410c89d115a64b0424f84d5020e0fbc1a0820911a202c436186270c62122c22d8439151922e682988c70f7a23144438357038e054c37d86f3161222e41048341077e041c0e1814f037942866978153038e14dc64581150732042439387210e261bec379877b129a29041ab9053118a230c3f1888710ae21ec8458655161255cc45c86b50c2a1d54104822d0682041c4e892c126862b4c059913b0b2a426a845c1c70a6e322c08a83990ef6042452090531186215c1ab87270df61bcc10c89d115a6095c89191a7258134be0e3877b1a5d414e0e38d418e4e4c844e84d2f838e042452083570a6e14345698c8b022a1c8410c86550b2a414a67dc7270c6218d44c891c1041225ac12b912295670d0c4c2c6ab08dd14de29b81c70e4e2944559898510721ae44dd4ab39566071a29bc1c70a6e2ace3bd929d157114de0e3853714eb1dec55c453782a6261434e85370aaa246448b8c8b154a071c39387570bba1bec4dd93570d724c841298a27118a22644438ab312b629dc53a843323062a7229bc919122e322c55281c70e4e1d5c0a985dd0df626ec35c932126ae23144608a27110e4554559877b15721aec29b89850d3a094c44c895b14ee29d4219837f153a16449fa4a75930a289c53b8433153a45c40ac90e10b2202b40909327013a336229bc919122e1be437b92772af21a940a690fd085e14dc54e8a75231d322e3be81c68a17142c9994bcd872a0dba56ec57f1915256ea0986a30e421bdc37a86bf220e488415d9251282a556422f4957a03637341488ff6917b154c2e58550913b1be437b86f50de60ad41df82f12c7521be2ba85d08c8f26b41c989b28c6f03549b34587856a4bdcb1d455dacce101c937932b022e4582164c4bb1cb5071e2ae81c705922c5c35e8abd02a6177438986f32c3e4fb49e2917522b629145378af70af24bfc56b455d85922c5c55e86f325222b9a249c73725510b2637989d505920e341ce8397148a56cc53742c9838e1c4c0a986c712ae256c55e82c90aba2b9c2c58493151e161c53786f70dea1afc883915d04c218dc22f9409244118de21c86bf0d461c8437b86f5282a17c62458c25244115760a986470b0e29bc16481c70e421bdc44e8ad70aba169439085f08abb2a3c34d89d50d721d5c2ee8af70c6e21dc437842f0aba42ea31bcabd151e128c22d823515ee0f544ad89570d8e45ac22190bb2a3642b457789992a62493406783ed161a027467d80b70c6e35040e291aa913b054c3238a8f0d362af41ea89d50d720b243ab81c70bba1c4c37c87310b1a4c8446288c310fa2264426845b085e18c42b18af70b22546c2a991b70dbd158e2b184c68c8f161c53789d5157a071c39087130dee1bd4351916b220e54d456e82610af216442cd855515ee2b5c3989321118648844269409098e0f3c22f458793aa191c56b858d0e62161c35c81c71072504c4cc46478e42071c164858713aa2af4368864715cd1b460a7858b0abe4b7c438878d2326231c45d86eb2641191e9ea85f18b3642822c3c9d50d720b2455e895b12ae071c0a985dd0e420b7c3898a8f0d3644cc573844303ca2b5c85f90bb0aee1576a8d90ad15de1f6c21ad24d00d610c632d86de83cb1ae43ab85dd0e62127c2c6932110722314461887d1a5e2294251845b086a10c411a81e4898f127c26344dba82654d2263c50b097d124e219855d09421a6c1ea87570bba2f34440921310da21ac43e883b1132213422d845d08b21ad42638235083a031409886468593124c4ea82c915ce2af42af825714de55e40a681c70d4a2af41648ae7094219c433582510eae054c37b86f50a7221b49119107151d0b2616484939332094c4ea42c9a5c229bc0e386f722d5071e37985f1235e29bc9708b1302a61a540e386b10b0e) (q (ReplayFast.packedGroup 6 0x110c0e387210df21bdc37a90bd218e04543c08b150d7e441c34e94152a79094607b820b15d20a640e381530e261be4548845b07aa21fc4288251217a42fc08a856315b109462aa857701ee1c4c0e3815315220f5414c845b10fe214495f8ad905462764165814d10ee4364429820b15d21bcc5778b1122061adc1288a490c2e0fbc9ab8209021629cc356850904ae0dca165c29902a6116c43f885107aa03dc1058ae90886071c38986f91c6a42ec2a8811515b21554263420b81ee082c4ec42518d6e1852105c0f702a214bcb3b8299038e054c390820b04a221f4443845b15220b2c9ab8a7302c219ac1c388150f1a4b7c5e385790b12045426d8ad925a619547aa42cb8a5e29240ef94552a0a29cc56c8b112a225822128c20b04a603dc0a8852f2cee12840a98721102621b4128866b25be14e48238a4914e615e42c4866915220e6ca8884db15b2582458a92ed1621082e07b81510a5e59dc25081c702a61c844ce820b10da4b7c29c8bc7208e15e42c486710cd2045454884db15b21aac58a92d30caa2c441288a4903be0e6c1068a7323ca401444f822284a31c8407b815110da411c548852f2cee4b7c2bc84db038e2f1c08a858915b24b4c32a84a10a7219c4427881305321c4c9ab835714e605847a2839506de3dd43a884c31ee205f42e78f1a841703dc4ce84a10eb20a640e381530bba1c4c43e888708b62a4421c86ab28262c5434a87810d664ecc2f98115079e0f442378473275202941288899086e082c58892d30d862b6422e91f328aa172c5248357077d082e35980f712c2259414c81c705be1c4c37987292c7a1abc30a820b1492082499f83ef26ae1ab43e0848914e61e142bc82cb1f51094607b8b15038e1bd4128825721f629cc58893572c7a2922356c38d24011a7621e86a32a5e1b742398083281119ae129814f070e2f3225fc14f06e10dce1b986ef097d19963518661887a15ac23746418d1e11ba31fc7e32279117637b86f50d2211cca5c8277014d11660ef8a6c8533071c07b8ac1053204542b28458832329cc0c88a4888b3071c07b8ac10532079408a81530c7a2c5431a8b110d7618c437992c9226a2b64548872b0b06210a14cc6f3038e054c31e80f7162a18c431a8b1123822b0436f82a10d761b5c33d8435133a45e4104871313b259e4129863d162a18d458886bb0c6245e454883d50d36169431f8641109e20ec3f1829908b211740628783093220cc46742998cd210cc14c8ae90162546a320c3d525924afc56c4627875a0de221ac6a50dad0a8e3748747245903de0e3877b01ee0a8c21a8661088616342bc86f914d61ab44e886f90cc203dc2bc8553029a152c2aa83990d3a19ac31381c702a6472432088770dde43648d044358d3a071c31380f70b0a045433085790e421be42218e350cca42b421a469d8546189c07b85790cc21be40e38585022a163452a84431c6a0424517877b15a61afca8d8487010e057407487210df61bcc1ab8341236e1f5436f42a3838e189c07b8585022a163433086f90ef61a741518ad28d3b071c31380f70b0a045433086f905461be40e3862701ee161408a8661217a15543b3877b0af219ac2c681530d5a4724320935710ee1bbc52089d110a61fdcb28466b81ee15e433086f9038e189c2c28115245219ac3bd8a8c8cd703dc2bc86610df2071c3138585022a48a42c68a790cca2a2422181530d7e121c1f7866b110642dc34e8a4d218a54bc4c0469d82a6071c07b85790cc21be43138585022a48a42c68a790cca2a2422186bf090e0fbc335888310ea100471a951b010e18d448589090e421c4c37d86f722d643fc4c0825f0d3a17cc0ee81db0faa1f6c36f46ad95a6199458444d589aa29a2335c6351159199696493df15de591cb33466181ee162c33080f70af21be4332892f126216342ae8ac68ccb198431380f7038e054c39093570af21dec5708a5d15c6136c35f8a7b2a5e47244c5880d10ed198631380f70af2071c0a987210df21bcc3bd8a3313862b8c2c68ac7250a136c570910314f519060a981c70c6a189c07b85790e261be437991c9245a21dc28488532ad613f2313c1c70efa2a9407b86270b162a72313c0f7038e1c8437c858d153638d4856844315de1dec55c84358fb610d4a8d4587949e042451245378d7e121a26ac109147d0866520810914d50796289811481ef071c3938153191614dc08a80f70ef60794535935713a2290499088c51186221c42b950529f62c2456992d3151a13545778ae283cb071c07b8c8b0a6e04540f281c702a61c8437c86bf12b654bc526897d07aa135452e8e350b22564ca98809d07d6350a0f2c1c7191614dc08a872702a61be49ab895b0546161c99088c5118621f4443885703ca13548e4845b14662b8431894fb240907964ad81c702a61be410c950529f62a240f28a790b2a59122c3c9b909aa270a151ce350b22110c151951a89ab2204909886d0e9a21f422d41e58616071c0a9895b273626e453c960903c908669ab895b14410796a828a88837f1004243410b8df21bcc9dd40f7873206fc08581c70a6e1c9c0a9814f03ca1dec3b4866b06de204c408881510fa20ec42687bd01ee116c829895b137103de0e387270ed21ab433486610ef6322c29b81530e2618c431f86410e9a03dc8299179137103de1ea856908ba) (ReplayFast.packedGroup 6 0x401485090fb21d21a2438685e50cee1bdc18092e3050a2854843d08714e543ee37f870d21f644ce1d8833ca1f7179c2f590faa207090c10f50fb8572087a850c70d077e424437b90e90602428437b90e90e1a0c0450a50e9a00a17942f590e9048a0ad410050e9a00a19fc33b86dca1c317942f58031048a46a410050df8bce17a42758408a123179c2f5942b26b52f56a288bd4a00b2c5484690df2122401416f86ff0e1a1794870833f067a0c2486e9434a1c30e8c5399091200a0e1462e5091a00a0b7c86f9091288e428686e8aaaa10f43844ce838317f940168028a1521be1c3484886f72141401686f8b5d0e1a1bdc4b18a1506060c0487481f7200a421c159813900ea0c9c58b8d610a3e50fa802c68912c6437c5ae86ff0e1a19dc2f385eb185a0a2410f89d906824014070807f228d43a637b90df0e1a0c0458a85e50bd626741008245185a0a944ec50df86ae28542f385e50caa2c54846835715da301c34492e318ba4cec86f90e1960e078c4ce50df98ba1a2433b82850516259c53983ad284e31ac1b48bd0a1ab05f4a3894d316f543260b88c5ca143282c1815091a1224d6a5b1cb630976309a848c243112542362f3908d0c7a18cc587508d8bca179caa78b04a10f1a2433b85e70bd6421a845c2450401421e64a935aa0cb11d41f55063846e4852829d43f1625412e0749488a08f08fc1de5005a8ba30727b8c6c3080e4f9a7a2c2e305ca3f6a69dcd3b15ed39f6aa48aba84df094c1374abf942603e455f4e1b9c36171c2e290909c7338e45899019161938e63c095729c373edc2e08fb09c23285407c8ac0953303dcb0792b694eb29d455e48a19ac222843be8a989ac32c5c69d8781162935163be8d43822a2a9269dc115154d33ee0f0856515391ede3db818e95df19d493e4aa3871223ba544c4290009124622184908a4b017c02d85248c0b1afc021803d12e90fb636087392b910c561d6877285d7108c243410b80625362055ca8914d602ac58a858d15a502ae58a8aa327aa15e43b3894f12a62ae457790bb215a2c240ac815b0e5e451c67d83770156042c1f686a92ace523c4e881dd0c0a283486480f90e3e290458982c1041a0d2c18a82ea821742ec0ad8aef1612110c55c93d5151a254c2548579232243fc085942d141a03e40fa8aff07aa397469d8831197229044e88181041a386c71c83b1243a0a0a69dd4db2a0635840d28e1a83eb1aa40f994f4821703dc0f88fbe815715e485d89530952253c0ad8aef08862ae49ea8a8d132a54c404e80ab021603dc7df919121fe2c4c0fa8aff0caa55cc1ea8d4482172ae4a168a0d251203e465a40aba7aa2a344ca809d217654c41ba815915de2c2485690bf0af253c41f280210156173c24489d1249a01ac10f83a3148244a41068cf103423322055d3d529e22a344ca809d2792042c27f8743144a02ac5898a4106062834944834b1a4133ee85d815b02b2110c4a984a92806008c2008cfb1a761a142434cfb84b653f467d83789a774f5454689952a62027488b8ab9285a480c5064d2f807e010c2834cfb85b643546454aa38b0a2a8c08a8b1299171c0caa34bcd8d56461a544ca6b074a2a225e3d1470ebe03dc38884af27c2008a544c579259529ee1cc932121724682527c0a9015e1a94a5c4a2581c24aea17ec04305f9281e1cf83a11359273682e8d3d030e39b24dcc23728991eee16287ba9323419473184bb20e12606219927292eb10e42454965874a25862cc92ca8f371d64250871f0f35256e2cb877492630e4495348dd82f634b246cc0b5249a4aaa467c1971bb112463628490917334ec2d58d3e913b03e473e4371858603e4acf8370889303dc3af868708925742440c75f2baa154a43fc72f0ed121d610d93e690b31cd442c486984ae2f32429c5e70bca196a421d195043d20f6398858d0ed120ee1278364901b03dc90e821d04820c023fbc24904011f6e16d825f07011d966f8819d1ab91d1e6df819d1da11c860f18bfe8e27384470982911ab11bd6081942d262d1b461cd91da8c5303e470b457baaf20b3c825957d139514ee040802286df1d8488342a38ebe56c214cc6ef0dd20e5c40b91a08417157ca8e41c78c5e4b0c3144153874e4e0207bc1c705320a8c08a878101ee082c0a992f308b5054e07b86f30416054c29d836f038e0a6415181150af649742ab849f0e421bdc37a86bd2c3e1b4450d8a2102ae48848838535140e4ed4435862f10ae0fbc9a846d186de14ec15181c7053204542ab94488a770a640e380f70de61b4491381150f022b8c9f6961f0a751b4637995f501ed1ab61d3861e8d3b398425e90628ac7164c3ba453b94ba077c51944c78aca2f1a22ec25b21d10dbe1b7829901ee071c22e883d086d11768f780f6886f10dc517445b9482077c535443783be29521e8c1d126c24cfa1b9c03913990dbe07b83a7261a03da165c4a702ae14ea14cc2990547437c07b429981ee1bcc8bb80f70532167c54e42998a5e15e4552820b14a203dc0e381530bba1c8438986fb0de6055c4dd83950b42148c54d93530a1e4a9451383a72c3e187c7ac908d01d24c14843954100e2197a105c83d01ef03dc1058ac084a31aeca00420b81ee071c39086f70dea082c5748251053215ac08a8781162a1afc91091070d460aecb00869c8533094407b820b15d2)))) (q (q (ReplayFast.packedGroup 6 0x17a4016853a8173083c61382ab1826009c01c80b90f860da4115841917c604b463782130d9e1e5c4209443093110661078c270556304c1d78c5f051e19fc63786770dba1b3c4e8436998de17942f580cb017e03146138b4d16624cf45148c4518020994a4240b981720aae12088928173009c609803901722e3c0928b0b04261e4c63780cb019228246134213881617942f384e281730aac62f80b9075a309a05cc2ab18be02e406383688173304c11580b90556317c01c87e7004e084c3bc8792842717942f3840b0832084c63b4779825a0da61d78be2817304f405c8c130072009c2f285e706d2309c1158291169a046400b80b500da02dc0678be3025a1e4c271d4c1238d0da615583ad18bd0aae1c682ab06d20e8410243698dfe19fc3b942ab98261f9c1078c27045631bc06586cf0555084ea3082aa841f0ecc087cbe302fa311205ccc130dfe19fc087832518be1de41928c5f06161f3c2f285e7017204b40988be318e2138ca4f8c6d002e083c63b842b2981083e10993a3169902e61928c5f06161f3c01385e50bd62c2c3d68c7708322aec10781d1180200c45768247040249dc6228369169a02f405c8b6686d300fc2f3904b177a0da45ae8a68841f083c1088b4d16bb184c2408c6c8f5b1eb41928c5f027a00fc18580390f9e093c5be8c0103a2083c5a680b500fe533c598840b16ba1e4a5bec24f0bca17ac0188075081631bc3c980c501962d9e598933d184d2c2e2f285eb045208ac6008c27267a28f459847ad827a00fc2f285e700da1eb4114822b045e30046138c7721c2491a3d6c0b700da00e42f285e70f261064a608c76821f0c2c60980390f5a009c37f870d171e0d1409280db021e0eb4613822b16ce31d458583af169a06745f14b0b875e2f8c063879318de12045854b678996179c2f484cf09a631c45cf8c6c957700e41178792947b061c6224a0987662f8a47bcabb14120d1c10486ff0e1a23dc8998c770cfe179433b85e7147a28e436b863293bf30041a3870d0dee2dbc18282e513bd23de8508b6711ee51cc06b822d0bca179c2158c6f18e2170432a86c716fa2cc45c580bf28fe2d325c5c03923552df601c8b5d23552d9e126840b10a523de06b822d068e17942f58031048a4cf49ac8a4316620b7c0a08351100e00941168347007223dc03a840b23022d760628c6e961f03849cc4b0b881e31b257ec07f016e02d220cc40b0832104c86f8c6c95770c341d88c5e94871c3437b830326b12006400834e94132824850842b0ea231c247bc5e700be010c5ae88f7214231b43098c76945301fca044a098e9e31da3bccc750ef21d9c10249c993922c0a319c6350c662c4a4c9c993032a065c59f4205840a28245148391073626da514c205071a1a243868378840b0814504d005149127be2f385eb047e08824c9cb8103522d12475c02f0bd617a404380e300451c8650a838514e5081610289d888b32eb45be8311175d09ce6198c1106222e32102c5e70bd6401411282730cfe1a24386867708b208143908c09181e0efc1bf88eb0512034c9b3879d182e1b3c58a48eb84e6302c1ee8b2704d6061c5af94d318321d444cd4721841a179c588420588b209cc80286890e1a179c39088eb041a08141d8837f1412264c4f74a0998622f640be947b284e2d9a4c9c5e70e1a1a241bf8273200a1bdc188834b14124a0c512942717162e040c08b1e8e43179c2f59005044a1a243868c110762303c1bf8bd7236e2d1c0ce8b8502fa28945af44599452179c2f59005044a11646089005075508162f385e515fa1a2438685eb222e49ec5048993040a1c82514c5e7200a290c4f781df1451290e2f385eb200a08941b383ab18211166534820d136d09ce87d827318ba116452183b321aa2fca0c8c1911581290e87d82730cee19fc36c942f162909ce87d867f0cee1b5c13949ef961e291c10689d688b343ec802915d211a09cc60e85e708b22c2c521820d13a5116622c90fb211a09cc344870d0c4e50ba22cd0fb211a09cc648900522ba30744f78c77288201c4039840b06ca322416f90c9180e00a462e8459285e0ecc5f98135019245ac1b9445994862c4c22c8abaa19309cc87d946716f63174864817d030e062c5e88bf3167a324c040950e93df43ec8468273192227bca338b7b09762b024f7d0fb211a09cc64886890cee27bc0a1918f050a0ecc9b7947117e5463e87d908d04e645e462e508da1f619fc33b86d698f3469c63c4be5a31e2f92139d08d0bca179c5898273161510768d4841f083a320a8d4d34d1921469e6448613182d463e5eb861317e5106620c841f18e145762f385eb281930ae2f385e90b3610224a5caf90aca2b0247ecb31166e12ec58e48eb91fa252c10688ea93df317438686f7060e4cec5bd84bb13dd2f56a228b5a96c72f545f94ab596c630aa514cab5041a28a287dc5e70bca195412790050cb610ac20586c721f617ac110867f0d121c3433b952f0dba1fdc1d983ad28760de48ae9179933a45ae1c38a72a2bb51cc5ee8c4f18962ff46078135019200e411491aaa293533c053513b885642861268852a10f17942f5908aa00b42841ab8a1515da401434485e5225e4b8c843512f8d1219dc89750fb8bca179c12790fa965f2cbc6228453189543ee214865a96832df45a0819d174d43a611f8892a143) (q (ReplayFast.packedGroup 6 0x2a52110c4810831012658f8049044208d40db8b1a846b03049fc8b22844306b45904049844202441e08b1f01822c8c02483cf16762cd40658b2921d22c9c20e82350b4a172c2e68b3911fa2cdc22884d107ad107658e8b1f01220f3c38686f7028e05245218b2b212223f4592830505ca276a11ac0c1164602dc0e74221963e0304591822109a6134459d8b370b9a08d420ccb1b017e2cd211ac4cb01822c8c05b86870e160aac59a81d1019615445948b5d0b45088604883c1163e0f3c343867708e62cd405f8b1b05562c8411081ad167508860658b2921d22c9c0608b23163e012405b809103a22ce480a8451166e17341d98b2b212216ec1888a1c83a30504a5140c1a8da2bf4516404d83a2013402587d10f9221cc10894950696191205cc40f2301024604894b5012217942f495170122138c2f285e928d6088405c822f046a030420c841d0442089c449441d883a321c5c28195175a06748db8b46883b2d345af817b164d08d611080c10832519c0a18bf526de45741948a0328ce2fd48ae8329046a2e0c0ca8baa8443030404884e3083217942f48221083a51ac0a18b3726de05a45e1441d8442024427185e50bd22dd41f5846915b62cda110c419038650ec04885e50bd21eb4271841d01822b3c1108419026a0d1c04885e50bd251041f5807108d251b42818055108e125459a816902f62d5a281c0270052009429d8b1c84432a7c5a6944a8173088405c8b3c8443024451484e28183024427185e50bd20884060850328d62cf2281c09109c60884060841914a610742f285e907d65054225846916662cdc59a8b2b00761d4c2e180c90a06282c58e802716b1140e599803b166e1bfc3858503163e1344492809884431a242f286770bce17ac1138221047608d41178bf9181632541004221844e179c2f58c3b046e08b41198c2d183a301c1108a4314164242060c0c101731064048817b02d22dec05c8bd0818318e420c8a53083a2b6c20c80c1004a02442f28169282a17942f4944107d601c42258b5716b200eca258a0b16e12d6602a88472a252d5e5b9936f177d2b6e0bd84188c73106431c817b28c52b3e56d80908c731064048944100e24dbc0b494868b7b093c8c2453b964a519c59544e3812217942f4867709c61a1c83244e38832138c0648c85030a312a271c0910a76510402f85e5282a138c20c8033285216f431c89299792059c5bb463982da05fc5ac45bd8f56520c385841d0b7a1bfc2f285e71102140ca258b57159e2b4449486390c6a02625abc7ab16ae05fc54547ab991a05fc5ba453b8f564dbc29d4ac5958a05b40b58c5296634cf4180453b8832138c598816d0a752cc620c8ac5979206145da47ab8f560242271c4e301212a8609a8127172d2a7e01d803918292a2e5988c7c94a704d40998c38945b03245454a05954218d454f49eb822a27aa501cbd1032a2e924fdcc91291a320222ccac5145a294c0aa84588fcb179c4fd8a050c6618f450147ad88960faa20cc7ad01221f9420c49df8d96277a5a7c24f2221277e3a78b128fcb02443f2809113be19fc34385e50b96505424349dfa96a17942f489df2a2e2d3a4efc0cf28fe277a5bec6c9285d277e33b868713bd14ee33b867f0dae3214649853b191928162f38a0513f52dbe1d7877296ab170457b436986d22bda5a8c13b039d2d3e5aa86770cfe1b5c5a8853b169d2d9e3a68b1296bb1bfc33f83b10ee52d36194915c93bf11d44ef4b31991a13445cd4b0b8d121c3433b86f7150e0a241d9830295db1b7432a4419a96a1062575cba7164605d45ee4adb8bca505255dc149022528f60989556945317942f4946a941319fc2f286770bce195485086dc93bf17942f483ea91ef31fc47b84cd099e2e4247bcc7b09a62e5a475c13b2609220601f80e9041d1f9e5ad8beb03122c8a3d6c0910bca50543d647e5a2de51023d6c6870cfe1f92271c5e50bd2545a20cd44108522fcc5f48be70cfe19dc3cb40b981c6510403880fe8123024463980b916de10640718bbd02f2311220cc0b916de282c5c7939908322f8a048c0b916de282c3d68bbd0122138c5f185cb18ea06b45c747ad89c62f8c05c94bb16dd1e5e36b853b8e9a1b2458941e18dfe1c2c01f80430a05043e01e92c6812302e45b784e317c6050408781e10a7615045de81cf01a6033c0488b4d03522e3a3bcc0d3039d14ee05c8b6f09c62f8c0f08687091d138e05c8b6f14162e3c20cc0b916de06540ce8bbd05562d321b4c5e50bce2baa0f0c41903c20da224cd5a5014d0da61b484198ae231ca1b4ccfb15b5043e0878c7306d22ef420c81771661106608786870cee106423794da88330da45de8c7503622d321b4c6870e16043c2a580b916de0da459891eb284d0da60878c7301722dbca5d818317c50aae01e88ea821f02e45b7810f17c60aaca5d8bbc85571bfc385870d0dee0534440857081230504017803f01c2024406781ce821f31d4087819b1779084e28b81e50a35043e05c8b6f005e06840d28b8f169a00fc82540b9821e0da41098c27017230d433f8677055631cc0c58c4486d328f459880d3017230d407a870d0bca17ac37b928d039e224c09d814918260c0c5c7935b18e2080c188875113bd0aae2e78c6f18e21b7436787511625084e05c8c35025e179c2f5810f11ee50ac609420f8bd6) (ReplayFast.packedGroup 6 0x10ce0bd816719bd0aae155903d05ce3962217c9db121225544a780610012245c305842f086624bc49087ac8c1725544a7802d0062182c45588da8c17276c484860b07aa1a6c4aa894f13fa239c35c875704a622643398813105642cc4778287120e23e4b2589008c17276c48488e70c2a236c129869f0c1518560188955129e00b4455460b806625544a7893f0d4200c4305863111fe251c4ac87270f5a27f447386b90eae2254441861507de280c4978a1d8d7e16449eb4a0392b21c9c4ed8909246a239a4fec5dd0bbe24fc47f894693b725544a7802d0066117a4aac77b12b124ee7208d1702f63e1a492d58f11b5182617382e51a410aae17082aa80af03e454b400f80ae002c004800f0c11248605a951a91ff1a8447f4907805e00c4482c0f7219523fe0188033215123b607c88ec91fb00c401986a70c1d1966017802d0cb2474470b802f005a56a2471c063005e00c4033852d03ca38b47ec82e31fa123563a8874f213d234e203865a8f5b25643be89368f2f09ac7e44659805e00b48f04657836206a475446399b4e06b46b646258b921dc2311cf7905ce3e4230fcf0d263a3a8a176c38902aa0bb22fdccb51c2e05a4700453b8e764d52281c8f911de0d2c4ac447d8e3648b21e1c74301ee0b34151428781ee0b34b074223807200d47798ec11afe088c23e8cd90c460a1c35186a7221618947598f030786187c76643c381a25882143c2231de60f0c35082871dee00e4760862304460f0c350910b1d6611f466c845311a6241413485ef1d9a1b5478143c39dee0f0c78185030a750f0e1e1862308fa336411180351afe00e476082430bf617f47788eb308a6234c1348ecd01a20af229dc62308fa336446a809d120d0f0e311847d19b200e47608ef3221618947598f030a0624ec48385ef0a760f0c778462388fa336411180391d823bcc35586a50d52189478186230a76140c483462384461aa43558ef307863bc477b8ef300723b0411186a50d52189478186ab08fa33642818453120d11f611180391d823bcc31186ab05021a943548eb30c4a3c0c281847d1275189612184250c421962311c035295e35fa29dc4211dee114c778447d8bde0a1e77884210785088e01a8d7f0a76033466c80d11d9a01ac01c8ec11de611f410e8223243a075c31186211d660a1c78186db0c3f09a428188d488fb00d46bf8ef317462e8423e80351afe14ec06880391d82187c0358ef30d0a075c10f86211e061b6c28188e307460e9c47f8955080e234439889208c3f14ec03580391d823bcc31c81d70c3e189410f4639806a35fc7798ba3174211f230fc0351afe14ec0688ecd1dda033466c806b00723b047798ba10d0a1a3c0eb8657043e188478186db0a06238c4aa83970c3e23fc87e88d5281609a4759453b806a35fc7798ba31742120c89245038d923bda271c025006a2bc222cc291054d107699b80f729990fde11f83b106750f5e0378073243603fc07b83f686d309dc93a42ab85ca399a11ac73526f908861d3895a813715dc95785708093026c0248221046a2cfca5782ab170e032c5c942ab8bca179c15a8654846b026c05f8b928443088404d8049172602fc0658b3f170e52bc5d285e50bce0ad471c83688443026c02480c1170208845d28091079e19fc3438677172602fc59f94db08de173c3cb8b968443030404d8b8101220f3c343870b0cee08842e785cd173611bc2a591f68443030404d8b81009202441e786ff0cfe1a1c38586770bce17a45c980bf167e536c23785cb0a021ec4243410f99f657fa04dc10f009202dc11083d7046a0aac04883cf0e161a2438686770136536c079961d075e19841bc816087af02dc04883cf0d0e1c2c33b846f29b64d9c2a891f7190a02fc5a94235821e012405b86870e1608d49b38577117a15d211ac221021e012438685e50bd61bdc11a933d060a0f5c2e785cb155627b41d884198dfe19fc3b8820501220f3ca2d876716f2323a1ebc10f016e073c11a80490442043c05b867f0cee01c403783d714121b5c15e43d78292016c038870d0dee00b437f870b0e0a179c0518571228e03cc2a08abb079223dc504943f15ad08d602480b728fe08d2110c10f0e1a1bdc110945906020124087822107ae038c05b8017014e5164abc86770d0e02441e780a908de050437f867f0e161c342f285e70bd64cf40fb88930682073c45e85cf0b961e742808655287e2c4c22c8b7d2692320a1ebc1410e1a17942f586f70136040459882348443043c024822101360aae1d98235a8ea2d2405f8c288443519c0878049016e1a2400b83b32169043e02480c117ce02fc57e8b44813700b42f585e9021d012604d8049018603140608be7172630a48748c17076630dc8488311186e320c3a88a448137012406180c501822f9c61483b30442108c02480c5018630a48748c17172619fc2f28677186e424418890a11912026c36b874f0c6628e2110c049018a03045f380c318520ecc89d80490186031461490e918f2026e02480c5018630a48748c17172602441e786870cee11cc2f38c3721220c4404d8a1e80932cd405f8b1b00922ccc1108091079e1bfc33f86870bca19dc2398b3501962ca411a84230ee208148508b3d0dae27f44e4423581220f3c59d8b1f0dfe1c2c2f385e9166e140426787b1167a06b459082ab11fa))) (q (ReplayFast.packedGroup 6 0x26aa4dbc9b720da16cc7cf49b78b5e171c7d249a7936e0e7c4d34b9382aa2d4a5c8ce99033a36525c7cfad1dda06547ae42ed81f20bb25c6c37706dd2e2e7ea903105ca396a46ec8dd1cb52e1e168820092630b144988157219a1fe2224c44708912e0e1d2890696f338640c08cb696e70924127830496e31924b154b5f8496091c1414b59969a00bc168821c89371b3c065849a964b0dfc9cd870d05ba2c925abc55b28412d4e375857d24c92d36166802e945b0e5c98f48ef848a00ba375c77f256a15f4463877d11de29bc5a687690dd6205497489d491df15f4463877d16ae2b5c5a98a4505aa1d8435a8b0d0e7e179c4ae9605157a1c8c58188ef0e2228b4af08a8e96a715f4463877d0e662d4a5abc57d118e1df43988b538ed22d3635c89d491770b1445d487fa44215ca35ac6b510fd2d264ed86dc888b1d0436195c91ee2086c2ae8a39088a49ba2aec7410d8657242ae4b478d421b725a2c0ad015e005c97d4b3f8102057259dc58d021a458c5984b3781aa0af2599c2c12561018e3508595238a475c3288063279e276a598c58d21c500260048bc68893002422442fd80120bf2595c0092a711576004855c8dc300243704b27801247f2580c00916012b7e0048ade964b00248964b218012565258fc009229d2c7600495ae96370024a934b058012565a57ec0092bbd2bc600495d895bb0024aaa4adb8012454a567c00922112afe00490fe957700248d24ab180124dea551c00927e92a7e00494288a7b002429e4a9980124ca24dfc009137d2a56004934694a700249834a398012482a516c009241928a60049216943f00248da4a1380124662501c009214d27f6004912a93b700248d1499b8012460a4b1c00922c1256e004915092b300248a649558012451a4a7c0092149251e00490f8927f002487740238012008a03ac00900e924de35c88e6925f09ac1338d0a8c8f0a2412e825b02b90e76323839d072e2862495c70b0e021c1c37c8e7087af1b0410f41fb87ae01bc03980ff2436007c0fd83e88f770e443dd48f581ee23d205cc03b01711c761cd918a85db1c741764925859e2a62490c70f19150dce014837291df155c56e4587822a161a473c73123611a3639b88ee8ce71a3447344c18aca19ca046c08d0981245e383803084431cec11042998d720a621e8c22907a124362c4929e90b30e3c42c48998e3e2262484c40d27a51676167802e8a77167429d49078e76256a356c73d0d5912ae25591908923167c248490181ee4a0a47fc0f72015209e07b8826860f03dc183430381ee0c0a391c0f70e45088e01b822291fb03dc9ba48f9872a3ea247ac2cd222523ce8ab90f290b71a8c42d48ef894e45ea476c0212a95239e33e925091c71cfc94248db870e2ac2455c0f71f7d22661619638912b1c7c98d48838cf651e2434c719278120ae004842b049a46d23d6c62107911e4607b94a08eaf09ec90340b9819202e2371ca13157e266cae58b048da34c04adc469f9a862bda34dc345067a03b4a9546738e3e492232cc14f10d114ae0cb8d7c8a331dec57b44598456490422c45038346067c6bf44c98b7e16ec7d944c18012097c8604485a26a488412686bf0872121c7e1842510a50cbe1978710860b03dc182442f89ce4a6a20ec13d29364dac08c811f09f24eaa1a7c48518490c5e03f950286032b9c2b08a8e85e304bc172834e850f091c38882f126ea180432f94c10d7621d20b2c025018a1e52033c0ff003e01ac03981fb2466569a032c06d00d61972031c0090396468a030c33b25d60cfa019ce6f1abe06dc6f94031828a1072017c0f7060100b626486e30981003e351800d8d76193436b400b8cea1a14145400980c6241c00680671212239c4808257006623e401691cd10261f64ac788db2b1a0034ac788db11ce240401988f9005a4734409888700ce10bc4b18063054a253c007893f00121ce44a3950512b10026006958f11b6239c2178963054a253c8e1802d00c600bc005800900620bfc1d7815d0cb100b6480800d005a00c4141838711b500ce1438062801b018c019800d0542019c48488e7085e258c031806100ca0af446d89072c3e240447c8253070e56343c891cc801b49fc00682b5129d019e03180f711fa00344a7842f12c6241cb0f890111f2256428c8916801b239c00682a1062d003649f86c700ca019c32f88e70d6610bc4b18063001a019448382871202087447c8257071e566c8f2894680c710bc4b1816500c60a844738317854a24920b2c673129d018e031800b0012019c4738317068e1a6ca76892b02362564281873d067e489cb0682d5126e14ac49781651202143c0ab92ee8d370e9c28143178ce6253c47386b30d8a23bc8f7892b0d3e0e341d383a511f224041608737021a1a6c18b89470ff21ce485b95f525d224ba34fc8e700c600340328773232a1cf410f894706ca1b4447c469b8e6a54b2339c95911de019403186732c3e0d9401680311156019c34d93cd0a521a7c3d6834b0ead1eb601788f311ea23b4aee47578016018c08d802f1c9a3b4407c88f3021a243234fcaa311b51a6e34d806300ce14b40328365005e140c48b88e303ca0b9c72a469b80ca018c1b280670a5a140c01780332066393481b84bb122d19ce21789628c2b18542e085c51c39185673a85c71c3d182e39e83a70ee5) (q (ReplayFast.packedGroup 6 0x3b2c0d48f34977b2ef46134d019e6634047d14d1f8d9e347a6a9c16b02ce399a68ccd1919de060c7ba4d1982d205b46a94c719a321b2c6384e138d963be2647c781148931be64786cb18dd377e6ef8e12977b2ef47d48e1c9bbf1b3c73b4bbd977a309a6dbcdb70d96377a73bc6c92059384e81286cb2131374e1249260984f3d9c73b81671f612ef60bf816d1c0914ae6138bbd0a5647b2614c1ab1ba52df6a178b7d0d9630a26a4ce771a9205bc7b34cfb9f6a33ea6f2c17f030a05b47004bb9a24a02d433d801b1771360675381b51b4933ce78f8f5f032a3bba658ccf31f0e32c40c08e3e99e73e1467981871c2531e663c8de51b013f46a8f914a9f0f05ec0be8d1488cf52d42334f71859e1faa799cf331ee234d40b48f509ef305e40c68cda9e6705ac0c28f329c1f3de470744339f0e10cc0b48cb09a733d54733816f1a713f3e80e8f8503423b12673c16702f6339a7e6c6770d0e11ba7e3c6770d0e11da5c3cb8706053b067608fa6970f2e1c17f4fc38a8215ca7dfc4270cc20582079c70d0e1603ca7dec1711e2d3ea60b98f12959f2b3c1814f8f81c256827c6c34309193e2e36282eb081137960d08de49d5f01cc7574f8980da01a42944eaf80de14a2613cbbd1d2d0f5e0e983d691673abc7d845fb916617ec61395eb1bf53e1e2198dfc9ef355b469c817b1ccd3dc60c1816d19c53dae1268baa9e6706046754d019a0205d478b4f1f8332067c74d4f03a04e36dc0db8ec89de70064101428b8cee1a24145427784ee09fc3484ed58cee1a241444d059a0a3b5469c81851aa53b560c0818320f134166828fa7031a3ef2763c33501513a1672f81671e99392e7258ec702fa06147424ec7a0f205fc7334ec19f0a1b347cf4e4b9f4e38940c58fbc9c5719ec9504caf8cea58b2337ce4b1c5619bc657818d1c41392e725818102fa061465f4e4bab1205fc0c18cb48cdf062c3378d009c5733dc3378e169c1f3e9c71281871a0929fe31e863b14fd32e60b78cfc985b1aac23a4c239da240c41898fea8a4f0a0429346238c46383c70a82e11c2d305e6118c171cbe0b947eb4c23982e0b8c1708e2a85570aac7ef4afba03255c457d4c179f9e394c173903497ef10ac8bf4bc1804e00ac0128cb8912754549bb8e4a863f0c7c4498710881310245e043d186220f42594c4890846305a4c7c09105062ca46118c2d131e2fda739c4232455368e6d1903f1dce0c447fe4da39b463b541868eba9b470c3c1898fee983b0c3c1898ff08c3f307430f4d0d9a1a368a4aac027005639ca320c67d0c81018639e806081e703cc4aa4eb383563c2a757cf8b0d9a3ef26b7c0371add3ab60d28d6a982f1b1424684890882102230fc61f182e360c0da8e869c83390470e4ea5832a067c0d08f5c9cf7093463f4e4b8bd61c42720ce130d9a38926b7c039006a35ba716c7c303d1387e020823f00e9386670c8ead05ce3b42311c62305c60b947bd4e1985c60b947574d9b8d6618fa6b0c0351af9356e6ad8f31036a3a2a6adc1af03523b1a5d1c5b31745352e4ea87811389350e20a83da975700f45d54c1d982e30740d1819f1ad534960fb836105fd347e3648ece9a3b091412582fe9a33347c3648d189a1b3a940db8fb29a1706740d08dba819b00f4066807499f73e243648f8e991f392c3648e429917366c74e81b71f192b764ae877b12cd0f3616882d3159e2b741e64c8786225272640c237025e48dc1534c7f8cba0fb403a4c7b8086108403a4c79834a06747814c77834a06746fc4c75833a3362639c28f0526356a638c6cf1a9514663638d61186a1462637c6cf1cf531b6351918698bf1d743af85a2989719dc3438472988b33fc0ba8f149877340c78c81751f490cbe86e80f7065d30e661c900d04623f4a61cc233046e3f1a61bc2e305ce3f3261ac5a50efe35820f5c23303d52bf616a8afc96771cc459d4c338a1e24325a9c4a116a522ce2fd8181116530c66cf8f0b03523a82613c17102ea32ba2fdd1d10bf530767488f0d033a363260bcc17035e06640d58d6c982f187c0cb81951aed0cbe270832e8caf18e432b8195033635fa5dacbb5258918e660b86570c71305e6c18e87036e3c6260ad59b14d1304e0868eb898231c7c985495992b2451229ac4a70b1214d2605c5e50d521a422b6c68f0d0a164c2b640fb8252036c17180fa981311a49b34c07882a56fc24a4c0183a6487c02084290c06442c13a8959298d2fe69d593ee97cf48741218b5897c729041a58b128caf065c32b4bd980de493a23ec49f08f92f5e6fa8e1d033a358a5e8d4ef217220f25e3cfe120820b947364bc38e62163441c447d8ad211f25dfce031e1a05ec6724bbd820e47b40ca819d1b252ed62d785b31e252ebe7a18e0b05ca3c7a5d6c16f02d238625d5c0d100e92e960d58ea894af053c0a88a56897f00fc020833a84ab095416184be942f01041218074898f072426381511a4a21c211ac2c1046924be4978a169403061c0c08e228e371c6c38f8a008f2f3f743cb826704da34723cbc7971a192de68ac8e6e91bb23749b68cf891bb23740be8b789747171c2e29092974334dc732817b1f49263e13685ef131d2e6e036807305792e5e0dc8e8e946f28dc36786cb1ed528de79986c91e71285e7eb82691a61271e3659026935726ac53189c7146d26ae50b83970726) (ReplayFast.packedGroup 6 0x9465a4d91848e07fa683c70d210e0c1a304ccb50c12341a6c4cd891bae3bac0d48f5a9b1336246c981ab1af935ee6c88d7b1dd206a46ea4d7b835606bc6bd4faf81220f3c7e34ba397463eba836d0e11bb206ac6bf4fb99ed241b40b88e789f67171485c4ba397463eca7d7cba31f7216bc7d7506b84923f5a3f6c99d0efa2662154c7ed0551194e329865100e939d68358f6502e239d27acd0df1edd36466c88f59036a3a52870c1af1bb1437e73f817120e542ce88683089ddb19ec34186da974b42cc5d24dd99bb23d740d48eeca1ab493424450cb8852285a864c2cd06053fe680e8dcf05223fe2467d0c90332233a864cf5d03463652859d0b31d4a3a640d38e909f6717042d58fb2a18306b40d98ea2a173170478950b38332065477650a9832e06546ba50a78b8e3d92852c6bf05764934a07509d98ee35a25ccc25b173131d66818c751951426e6ec8eed033a3eb256dcadb060526462df8aa68d3b1a744c84aa795ee045455350998302335a805c98d070e29827d5c879077d36068058d811f55424e67b81771e154236a16866ea0fb26341c489f694fb29f42b48aa4a0f327dc4c6838314c11a7634e84b709723972723ce4720f93f7e13a8fdea0cb09ec7ef4ba5974a3c62825c6fd0e120cfa803cefb0626401a720c77d15ad279690383ba92f30e5c8d0496f92de25e41c489e493a7062c0c28e4092ff159455c429780da0a5a4bbc977072225fa4d8c9b113a5411e07b93be8323064458b504586be0d7403a4a4d949a2a3c0848a20a0670e64817c3a113693edeae089b49c3709a47bd45bf8b7e386a2d9d02f206616ac2d98fb6a07f096401145bf8b7616fc2db8faea05f169c81750358ebe4592819d09d0b8a3eea817c5b70b7e3ee27f1ce6f20860b947f14ea99b4e06d475443cd81ee12a41e6502d93b246e453950279eba39bc0b78d3e8be31afc2f84f7da95e02b4042848c90b31df442c4ead874e465403090470675094639f82509b0b16cc75649b1873226c24e3cd85138e0a3c1498c9e938f271c6514d8598e605bc6afcd5f051e0a4c6c24d5f9b1a0a447934c7398e638dc1488d5e9137226c7be5025946a0d2c4fb44319ffa10c259acabd0efa2b0222bc09108ae114459a501f8cfe19dc50486d6a0331af4a86500d9dfe57347b94d89835e06d474b4d459d1a36240ce8f08954f3514553500ba016067c0ce8dd6a0173bac0d18d7ca00b0514afe4ffd88561b7a7f8c42708f121665398a1513b22924588834b10b13fae01e80430911378e6f181971ee53ef633d86830db93ec685c8a2c9e07006492143d387a600b244ac2c1112926c61d089b093a729b41ca89d29d5b16bc7d84e13a9023ef477f819d1bc535c685d85709ab706c46d044a59ab635c21e6c3cd09492e4633c868b08e5195e1e0840d07e918e632b8639172206847564d1f98ca15c2685c16f146d32965f8839d1a1632947814d0b8d9e342a5f8cd1f1c252f867f58bf1175206cc5f04fefac2205827f0c4a9218d2c7658e833e8d371c3c34d48e3a35a56122aec55d11c52d4e9478fe08aaf155c5a94657829a195a61ac6c7186907ae09781ea85e308cc17844c98b4e13221fbc35d07ed3b3e092939e9b6b034c767491782821de221dc43b2c5112ae380891687af08f41eb4441888212aa578c01d15e1116601c84589ae336d46b881ab1b0d3fae7f5819b034e2eea7f5cc6903322f3a4d3c3a10732269a7dec1a1034a35f27d1c19b034a364a69dd26d29e2141a2c3caf70b0e34ea7bec48909be3446343867f091929fe67c82691ef9291e187830d1d7d271e1488d10873b40bc4e3909a871f0e7453f8a71071e291a53fc39d13ad27fe53f89fe9e3f536c5e694ae9a47348c22a845720893886a059261067937967d18f1f1bca38840b58e089bcb37940bc8dfa9e3f3e8c78f817d1f793e8e7d18e171bca398a7d1cf1f1f46059c7a84c55a1a249d41c04bb7976e05ac0c28bca976f31540b68bb69fc3487411282d1005d3f7e1228fd69fbb481c3374e2f9cc6395c1708e2e953f2a7c5f94fd7970e081a653cd67194e05bc6c94f0582e63c120ebc01903ae42d27d4d0d124ea0df2795cd9705223caa66dccdb198e06b46814f89848e5482541c14f02a229724ffc9ff15053b3ea2993989b7b377c6388177146d36de51494089b5310ac8cf4d0d98de377c0b98a369a1706dc6db4ce79f5249ac5dcd1770dfe1b143ae8b291f122ee265dcc7118de06246ef4c7998f236a265cc5611465322e6458d0b2aee3b32652c6c90d9e40bc76781b71b7910ce65286cf086532966528e0519ce3c4a652cca519ce05a465d4ca5997238725ebcbd71a1a05ec6524edf9b92067476f4fb585ee4fc2764c3a524f5334e35590fd02c13296669819d194933ee7da8cfa9c27384c7644fb598e205ec6374fa98b32148a7c3c6c90d9e407a779c6a91de53d7e16d80229eaf15043374f1f831637940b98f0a9683043c29544338866477a4c9c99316813c160c4818b19c53be60b7817302e234d26c7cd971b1e3d7a677ce0d030e33ba749c6ab0511363e14a8f2a9af308b47fd4c2998523a4c6c781b51ead30a677c8c291af13be60d781a91dcd39ee530878114dd37d66b18df50352381273bc0d51cf5323e6478a3491f3129c47c4e679e0a09b47854db9a8d228a4ab14c279b72)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5b60b6817719fd0a261418c630511118ea2c83be81e703cc8ac8e5502c2118c1f3875d077637941d3876f0cce49d4057939d12e222c2231c75d077e0edc9469501074e1dbc00c821d251a540400c81ff01a649d499891b3295e25c42b882f918a6118c55649a182e23c5246acf871b910f460a8814f14b103ce07983d107cf034cb0e43d1a2b2058413cc5711bc903ce13291591caa1d740b083bf076e4a348b780d3074e1dbc8d98b51275203cc2b985590152340400c80850106087460582032cb20f42079c3bf01a6073c02d8e55076e4ea45a891b30ede0e9c8b7928d04ca45643ae8161014603cc2b88d0120320be413c90b507ce0f460b08c2711aa19743088f67252a2f8c1e84279a752058413c921d08c6309c4d08f678d9e2a0c7b349a1a52a2f8c4d048d591aa377c5895159922e50cc1df4e55a2b245848ae933090b339543a88858a2c359bc450515982c245648b08de522ba15ca8b0c7bf22bb4884450515982c245646f28573282622828acc3bf247e005c4508ef3a3f648840544a87950e0a0c05a8ef3224944ce6f291592265317e13f80d518be55a421c8276a2b315c48a6c10f1251451608d811f003a03ac9ec50e183ae0872659ccb321c145062b9855912e234d2899c3690ae5429e7c3906f0d96405a147c28f2265424e17e8500a0cf39bc0bd8fac938b0a4c4d5d067138921164d5838f0efa40b2154c6cf05522112423c8470935395672a874d1cb1385670a914c9a0334048a28179031637fa28dc7510a35351e72d8f4702e64172611c25b24e917168498c231db60c447f941698b8e17146a38169214d06463bd819088b7116c589429b8d720a6a881d07d0fda0e247e4499f85ca267a42cc74f1d01042608488591f920e3c5e350cf8cfa450280dd65912e21fb4aeb901aa1671afc57786dca0cf27543be89d89f271b7436f86bb2c7d3d962e385c502ce3d926bcc23b1af1349e06a906699c33e4c0c18d26996732cc0ba81871bfd32ce659817119c133be677817102ea330a849cc23061e0c3475b4e879d0e06040b58cc49d0f331c0ba8e86a0cf0da4ab44f8d8d4a42cc14246218c42440a7bcd21b020601a4a914e4d9a5a062472d4109821226ac5e34c1d983a291c76b4d219c9a34840c490389e13495cadb82249b63276483389b4937f140470e870f137d32b60c68179195933d67848db119e93c260b5818119c138ce6f78e330626393a70ace1502fa55ea6d8c1751e110a3e1478db09cc304dc0978e609e6700d472b4f1f82f637ca72bc293247136de34390b8876b36dc1da4aad9cc640e47a289a09473008c51c8aac952b13fc0218a949c7f11e4ab08f1f23e5387637986f90a0134d669a8e3f1ea1340681c8e5702e23d02488ca270abe28ca487cd011e663de4849479995ee045448789110f31137e27484de9be338740c2817f1be138768678ee29baf375c310806493bb38744ee4e85a2723e32713c0270052389a714cfa11c523d3a667cccf1d4124be497901693c73d3c699816f1cc127767428f9e82132bdc4fc89dd0212278a8a9d47d17b93e168a9927a999f37c40bd8cce9c5305a46994e1b99ee386c7c24e159bfe05ac70a4c37986e38a41708e4e9b630a4c6d84d319e9a397c0b78d30a2af182413493fc99fb05d467e41d783a6075a8a9c1d52a31454612481fe9c3b38740b5817d1c09387678981711c3938367a28e629aa738346a9514f937626bc0ef89b488b7116c55c49eb93d62bda7fbcff720ba0a546e6479988361e628a6cf3b1c9a059c7c84113a436040c99b8112a28f106c28d49a18d3a255c4d04459817a11627ecce6105ca3f628a2d0391e7605cc7265135a0e613447725133a80e36ca69bcf531cca05bc69b436981aa0da49ce4e3f82de398a0ecc73d06760cfc0ec88429a2b38fc68a816f1e5d403ea1681030962431a720ce4115b13f2650a877d14213e560c390729dc316944504e49a01e3f241728e4892e33b844b889e69dc30e241c2897c899b13342698ee08f7f02b43df80ae9e0f3e54783818302da3382783cf0902ee33d266fcf0702d6060466f4f7d8d7e52bc8fa8f7ca25b595c5084a8f951a1dec547512b8d4611d2687cd0f1a5927ce50a8389133926264f9838913111f5e07c87d7109a2a5a889c8130fb25592888c1771e8d10de56b843715350f4677190391fee0f447ed510b859a0c1257dcafb2ae944264ec89d10ef627524b8c385070e25c287fcabd0212289a834c75b05861c7c9a75067935e04244ea4edda0d2419c2678edca1fb1dec56b50fb870a0e5a1ebc3d706093ec633695a29f4f554c1a24e2581361532706ce0d02d605c47124e0d9c1a05f478d4d539eaa354c7d34e73828a39ca681c737058a2292494c92917d522c6a378bdc872f0e5c7d888b0977f0514ad24bad8c0a51a25d0cbbf175a33e40b38cb6940303e463742db97422804681817d1981097e12f82db03b543e635f8feb21de0bac37050f3a0f61d3c81d50ef8cf61a0c36b468b8d021a2c24650e99e8e396c0b78d2ca1c33484726816f1e75342e6378d0b18e1437e4e3958aa1731d7c33d8683087a55a25d2cf0b035a3a825c7cba5171d3f1e8608f0d03723a1a58ec4bf163939c607b90471ce1375e21294a5142d312e04883cf189514f629e85508a27375c289925e9baf4b6455e4dd5804e) (ReplayFast.packedGroup 6 0x19f41a78b8d996632d46bd453f96ce0ec49108061173215dc29f4b678b6e17eca1985b70bf64cdc0b589e916471d440b48af693d333d44f44aada04a2bda52bcd4514ae36740d48e9e94af065c0ca8d72934351945918bdd030e2d6a422cfa7067d023e047854902bd1f9ea1887e68dab2e347e145b7a9ae0184846928d0b6e1b5442280d711420af412d889d8d8a42aa422c0610daa4a341db88a1028e4b9c1b246d5874a22822dbd08d251a23340308b990b6e500c36a82bb236e0ecc5a891b30c520874422901305f2273444e88f39dc606d46e6489da0fa144c8038513144e22744f0484580c22e64466853e8dab16dc846861500c118a619d9405043d185694683b7028e0d9486792e28b6f01845cc908d119a0e9429fd10314ad0ade36986d511e5098e5568c631d663a820c1c9dd2412060c30a85c1134107fe35286bd056e55a20f2c6cb16cd01860ff85b703ca2114030862903fe16dc7bc81e5057658cc487853f266e1d7c4b89153020615dc00e80170d46098c34886bd148f05a4553499f92aa1d4481e49558e9e1d3481b45b783ca0ad42db416982d648240b48fb30b8233f23a3c7471f2118a6a1681fe88c708cca4e41ff80c2167c45080610c52079406b81ff275245bc15a9563087a49d423141ff80c2167c45081e5056a18a41d981ff01ae46cc4b8895483ff01842cf81e503fe481c497c2b5114107fe907862903ca035c5a881ff0b6f24bc03041ff9e06035c8d983b307624a3415a91b712e207fc6908c2b0b6e587c8ca822505f2291c7ed8ff7133e398a2dbccef1f923f642db8e0c8c5301842cf806103ca0d7c6b188a11bca1d7c15a95630d4627744b888b11a4e1af45538b351f92171c3144d6383ca01841af9207056a24be2cf88a086bf3d5c2fd41e5925e07941f380610b3e0d7cb324d4980e201cc1b24cff8df650740ea435f877607941af83a719fe228436f89712742482434f4d0b9d1e06746c54cff874e4582631c19f03323a3a556cf991db606547a3492f925e167c030492f925e22824e2d0330e4124be49781e5155a58741d780cf219e589ca19897121d234544e28c62955b0794a1985fb125f079403090f10a823c0c4508aad219e589c6c89103185633bc497901a99df26ac1ca8a609857393482e4aad875e19ba4aaccb313c62d5469841e580c2167c0f245118dbe4e2436e41e591420efc55681e524424cc2231c75f259e30ac88341e5955a0efc06981cf08c6048c5a893a9236645bc94681e485f7371c76d81a91e8d07961db90cf0dbe5434b1d86bb05f60eac32d830b0c0207cc7c68d6f19d22a9c7e48b350b8203e428881e512aa390c7298d63017a4892674c9ab154e3f2459a80f91c8a35941488e3a93fb1d7c8c690b90aa21afc52786a32bc227f493a4cb596aa30a2556caad077e118c659846b12e234c465a80cf2366278c5aac75116a932d64b88d151a62032c65982371baa1b1c6318cb5006a39844f1841b1cae43a41d5830b0ea2448265ac97118be53a469a4c639aba32840b78d8a98bf3c1465a81771c012ab61df8aad07ba02047794c458d46578a526ca4d1521309ea6491b2925f1fb42dd892e955b0efc030854108c611ac4b88a5785f22a9c59a8e6301f23f222d0c6dd08ef1b7c35d865a88d732bca9742798a4626420c1cf650c29042611b82311f9503ce0718b3e80c303cc03083b302c250cc13c406188ee03cc06b8b51251a2ab4235919500c204242d08a5702c2060c8748a831c06061c67245a181e611dc06b928d02120af423b80f3155a2d742d04c0b9af6170461445a18d8a168462f4aad8212228252bc0f308ee25be06b963288ef0ee4235c0f308d604240b085f1076222843ae876f226511ae07983b102c211dc235484597b2486a0b5ce29188a06040b58ce888ef437407983b102124ea44508ead266e43742b881610b7e2bdc52b90251a89042607982b508ee042460585712be117c61d885fa821311dc35f80f3057605842f883b916a20ad44b881090eba412c4228c4082130ad415d80a700324e5405786a3297215c42f38b5d21220be408445f1876209e222fc45f0872465c2f8447781e60aecb1982b51ef20584235c571121d060e0b68c8f072239ea0b6d299148103ce235818302da03cc0b085fb2c3a0ebc33394e70e8622848ca877300ca32bc6858b1312de34e43a694c913c511ae0c1816d01e605842fd928d2c3a051c23b961f06c9060ea19816d81e605b40c1846b02c20edc65988a1074e2ab2235c18308d605b407983bf076e302c23b876f0f39060e0c1846a91a712943678c2888ef1b7c7de80cf00d601b42d191d7259e1a84469446b88d611dc0b680f3181705848a0446ba4420efc8d9846b08ee05b40798161076e32cc1d3816112e234544f182890ea2352c1528998955b05844b88d151a621b3c144446b81e605b423b83bf236605844b88cb313c622843a89221060215cc69a416d81e605848b0816d0ae61564235818301e605b42ac857322c2058423b846b88d640646a486cf252a34d223bd633077d0a265f18a0c82db05b407986ab02c20efc6578e2b05f215c42358d3508ee0a249298cef14b31b2c94a416d82da060e034921a82db437435591610eba03cc0b09633077a1dbc2b88faf1e0e449499b852b02da1d442db8af682db05b467481831e29)) (q (ReplayFast.packedGroup 6 0x22c2024c373284e184c2d286ff0cfe1c3438285e50cee179c2f586f700920bd42b7933d0286424401789ef056e16dc36b943f24363de4038826503ce132c1e48afb13f516de50480712435050e1b994270ade19fc33b81430dae17942f5933d01220f3c37f867f0bce0eb43b9820513922bec6798b6282870dcca13856f01aa050c2f2867f0bce1954a9784988adf1a2433b88b128ce0a14a57899286e70dcc44081fe86e707fc02485b70c2619fc344870d0bca19dc2f385eb0bb215042b7933d240e0c1c132865f0dae27a45558c950fca24d41b949e9a40e1c341d6927b02c1197e38683070bca179c32f86548adf02441e7867f0bca19dc2f386dd0caa2df44f489fd0ade2ad40f28c4f02fa2dd24fec5e50bce2aa24f4c5e70bca19fc33b86dd0caa317449acbf302fa2dea45bc5410ae922c633f85e50cee179c36e865516fa414a43fc05b00b2073a429c5cf236513de27b80908bdf02445fe85ef18b91eae116822b183d13de25b84bd16e9047e27b811e8dab02441e786770bd6091c96841e7812200ac5fa879301321f0c6018c1903ce32421b9cbfd06e6303a17acaa105e9184e0488415082e320a2dbd483150915be04883cf17a91546124802e89df30143b38bfe88931eac5f442f597d204ac5c042b7807200dc5c241ff916251bc5d3817116b5060ea3e8aea811f01840418183011e07fc27c88b722d1023e03081830106023c0ffc0f70eba282c20e8de506061c0c38793131ce1023e17a808e8307020c03080f703061d84505841d1201060e04181ff069e0adc03080f70106107450590c9085e07fc1a781830b0d0d3e0748b3e83ff023c50585fa811f483c505866e8107023c04186bd0eba07fc06a8a4f0d4659720ffc083011e0d3c35e879d0eba15dc6f281ff16890d3e35e85b7056a481a17ac0810d7a057407982d3060e1d5c2db427995ee0454502426380262ab2041c263011e018415b8279059e55e41bf80832812433a15bc75f0ae20ada13cc08f04f215dc17a80d5056a49d488342f596da09e6131808f1bca09e406a82b524ea441c5a24279811e09e4131806127522d047f0835b095221fca3495910aa227f42248eed00da01ac39f865a856f2edc5f68ba902f22f7a131c08f04c61d849d48061059e03dc15b85410b4615bc2778465259d0ade03082cf0ec203dc13c84dd1321098e0478061241e05849d482790786161c1d5834f1b0105ae6ac8187193905a6309891e811f018449a82b5011e05ac48792ad1ae2148c0b4900b04c505ae429808f2afa0ee2047c93510a6018407b83ad011e1d743b69119056e27a4a4b816a856f0e942cf8160811f24d41d6885300c203dc047890f13d20adc17a816b200a579c5c8857682d72c8c0b542b780c224d41d68827005e0b3c1d5408f875a0aec071924d0daa058c04782b71a0a2c942df8af70e9e1d34670904c926b0eec590890f10a615dc2b886a3087a1d7c49a8473200a291a49ac76d26f20efa499caf7126618d449a4b259ce64b3a590c8532afa0efa429c5fb29ae19ba36ac6d5241d0dbe429888114160dba429ca0b0fcd09ce02f805d10a5089652085e70bd608940b68272955b016c07f4a578d7a14424a5c61d0ca9227600e80fe90ff12a4863961a8c9f1ec4327893e8f4f3ef496747138d7e309436e44f989f213c447f46d38da649c236dc6bd168d0ed6524877d14890d3e4a5856521fe2942050cc8f148101861a780a10e1a1a24030837f0e2619fc33b92070bce17941e2806b00da196c36d83b516fa0702389c0a100c21c343448379074a228432fc67f225e0ad4a239252876b02441e78fcd2a610dbe8c6914c81430dbc1a78061262a0ed41d290d11f5202849ed43b586de01841a783b511423de448b825b056a0dfc16e923f077d0ed645087a7069e0dbc030939b076a03549ca8fa907620eb44ee8aa70b8e188c7e443b58f4e197c1a783b508da11a41b78061262a4ea48678f930dba1b7c1bf86bb1ba61bec553860f0e2645bc946865a8f4f22841b78061262a0d3c553939b056a3c249d48713184e2f7459a8ce91f9203e42e08df48e2726ac59a8fc9039203e438943b58aee197a050c06d00b201a405080d30cce0ed232fc36f00c24c6432f836f069e01843d380d51846584c45047a7a2ba197e1b7806126320d3c1b7806128d21d849d4865f1142096c3528b248cbf4cc43df80af015a2ef4034801704c24624333811914ae14ac2dd8aac8b6f1b74a8686a32a610dbea6b8061069e16dc1ee962f0d56034c61187790292016c946916f01020dbc43f83a5280649ec0778a1302be441459082f90f4e1b0432f869f1c72144c84f487f91420dbe030834f0b6e034c611836f2c5d16de43f834f00c216dc1d283b90cce308c44e487f869e018441883a313c916de4508061069e16dc43f8271a40e09c41e2487f869e020415a8ef28b6f20c4a98920724410d3e1a7870d0b6e0184344837e8c2b337caad434f8b6e018498c834f114114fe06b82bc869f0d3c2db931900c10d3e2db806116ce0d3c4b7814102020b74867837e869f14fc03085b716ce4c54943876110fe0df430a867d05760d3c5a891b317192f7609d90cf262e046243fc5b700c22e641d890bb0b6e21fc9108559220634d229fcb6728b216dc030931516ce4cbc8b79383250e1d8429f837d0c2a) (q (ReplayFast.packedGroup 6 0x25544cf907488af1354588445194de2b5c522929313a9112684e8de88833162caf943c9820650b425892d482d705ac16d438f93ae0e5453843738ec6269a1b7c67d25a10c7e6a986c913b90c565d2819b03423a3a0f3cb8f03ce3f1c7528e9082d7069c0dd816b1b3d0c1e04e8cbc860b069c7e342f585ea0c140d981a70376360a182c2f5119e3c640d78da685eb0bd41828d5b1e190c160cd81a51b190bd64678fac85d70d5c86442b7962e561c560428b8742442213cd0671a7d09ce13f956284e315d4112c5910bb1083e0a6906c840b14f48b941ff88c2119a0f3c19b218107862d38d848307160c95141698e021a6a037c241063d0026167800880cf01bc033414385c6320208acfdd1bc903062ad8b92814b0e645e840918ab6131a024c11500920be40604049814a045406080910dfe19fc2f286770bce01242e6820f0ee21b5c1028a8f08a22bec644404980920454060868723ee4634247962f09ee115c53b411583ce012404883cf041e3f340248091022a2ce464284530092045459c80c1028652ec5e4817518a5050e0248c8d01222ddc25d8a76822b01240608db52c5e2ddc5e481710092314a060c5e7018201040218273022a2f944a441158182098c060805b00be050c024852d02d213dc22485b9122503060248091079e3f3408a80c1028601248ce41158092030404883cf1f9a050c02494c917d6060ca6980491589030602481430bce1794060943704f103060608049153d03060248091079e17942f3865518da01240a1943714fa050c02494370c26179c2f285e917d6323464280c1026a04543d884250faa132c85094c118361eac3cc4115809202440a18af7022a2fac646813518fa078428b885d101e125a0f0c14300920dbc545416983c209cc0218041007e01242f38c93183631f45458168828701242eb82710cfe19dc0a186d7044a012404883cf1f9a07fc6448451151e08142cb8ce684e3083c0a142258286083c0f3c67f0cee1b5c0f3420f8cfe179433b85e722762bb20c1c049030624a20ffc5e50bce2bea0f3c5e70bca19540248afb1925060e9b387e6828701242ed40a5809202441e78fcc8093012402c805b02861f1c052814310fe0122052c1430092017c37f867f0b961dc480f8add0149050e0248143030609cc0218041007e1bfc38585e50bce34bc29288f7124e246c48e891f0c6a16b45f2418382860124139805f030651dc0ff81e6830709cc021803f0bca179c0f0943b123624cc4fd41438092050c38586ff1a5e016c02f92188287012402f85c9203e029401e803f0dfe19fc56e93c523d6264a052c1e104e6010c01f85e50bce248c49e89430c6627ea024c143014a01240c14143844a083c0a180a500924284212827112de2fba138c6ff0e1613f419388f7159908960a180a500921bfc385852328ee108c50585068287089410780a500921bfc33f870d0766290c182877115563f240a14225809202941078225030719fc33b86d70305089637f867f22762fbc3b88aa6841f0294024867f0cee1b740c1c67f0dfe1dc445041438e1a290c1818aab13d50296052804900c10296052814300920ecc386802f210e2d744974143809201841078143014a1c342f285eb044a060c99e802f0dfe19fc33b86d7062a2282107c049014a07fe38685e50bd601844d0933d060d050e0528049214245bc2f385e5014a4284038806d0caa01240a18225056a12640c14143a9ae07fa052c143014a083c024827122de51da138c6770cfe1b645be8b130dfe50fc5b788a0844b0124a138c4b1f85083e024867f0cee083c29185710dba456c450420f828619dc33f86d916fa50ec57a41e78cfe19dc36c81ff077622841d2920e814b19dc0248091079e1a1c386857729ae01840ff8303252e5872024c6ff0cfe179433b85e70092189410280a5041e1bfc33f8625040a179433b85e70dba19540f3420fa2761b5c0f3cafb0cfe19dc36b8c4b0122322459e8453151d029633f80490b921a1c38685e50bd60294a69933703ce4cf406a802f05d6506a0f3c6890e1a0dfc33b867f0b9e17942f386dd0caa2df415b83be814b012433b86ff0cfe1894102870d0bca17ac052933d22760c1c36b81e7155644b20f3c049014a17942f5933d0e1a0c1c2e7824b075a548437f85e703fe443c10740a58092173c37f867f0c4a19dc36e83bf0bce179432a8b7d040a1a2438680a50daa0c1c1e4929506fe4b8c13840a58092173c33b83bf029617243448285048e07fc10781e70cfe172434380a505d653420f3d4db1a21050e33f85e50cee179c57640498092282c17a404980920bd4a5d80490b96050c17a86890e1a0dfc11281e7210e0ec41d9802f12e219fc37f877106e608120f3c67f0dfe1dc410285e50cee179c36e88b10caa519c1d7898f16fa079c277826713290896344870d06fe1bfc33f87710bca179c76a828b28ce4244a9783b10caa0894a1f838f18d61b2463042f5828601242e58b0b05ea341c84383b10766106455589ec85eb19fc37f8771040a19dc36e88b1075e0bd21e4c5e50bde27221b9cc590ece30fa17ac41914e90ade1ab845a828701242e593a91a2101260248c4b0bb222dc0a141e7989602441e785e50bce2cbc2f78c5d13fe2a020a1c18300930dcc2f285eb009243745128143267a209a0a1d0dd06ae) (ReplayFast.packedGroup 6 0x4a04997873b0ced0da61b484ed253519b633693f28cff03a494046178276289408c82d306050476070811d2726185a334c2f72815185e270867e8b4f4fe4244459782c2564c47b45138a82038c99244d7839e15ac0af816101de49ea0aac24f127d03060aa80c10dd61ba4377878d16ae19c4334965287270e4c39986eb0f1a2d5c3388669102e22ea26ac1cd039601d213fc73504fd114635184390d7e48843438277281110de13885da86330fa400d9500853b12e428b427f8d6e08343764083a3de020a0efd0cd10a9020e18c829d01060e9c1d283b1086e1cdc086935304fe155426a869f0a26160c26b845110aa077c8a79155216e42bc54e44d58b324f2c5dc827084ff0ec413f83b10d3e148c2df44718b1223e21b4c67722510c662cf83ad07621b1468d84431162123214ec319053a167c8528d1a853b0c6415d83a707620a742d293cd08e2169c9e584d516510a761d883a701060e945198a3502ae15fc14e876d02c24b1214ec3b1053a0c661d8831904ff47bc2cc827e86330e9c0504083874e0e940418a1a853b023c8ba427f99ce174a139c23f124d020e1d280830e7229a439d8725075a0ec41c68273056a25f453789b514aa094c10686b7021a25543f087fb110a0c643a7861684e70e94041873914d20e9c41683ad07621d8c1c68273054229bc4da8a6b0f0618ec058829c84e7020c3b5873b074e0e941d8875d071a28948b4827e810745dc041876f074e28941d2875d04e6483c7f7916884e70ec46f285f10ee60da4139427f9bca17c43b9827f01aa29ac4da8a6f17362f644be8e771c3e0b4460a4083874a29bc1d2878f14d2020c9358a6b0fbe165c52e47df8b261f7a2cbd26b0b2e2954a2a8a508b2f29ac2cb87df8f022982041c3b1074a1e3c534926b244e020a3c7c3a5136a0e94537820d074e184441683ad074a0ec43b182a1071a1e0c05891b7053a1e3c3a78eb5032a3c8a3c7c74f1efd1e0e35b820d0c220a84470834b0ea21d3c14e91e70fbe22243c7895504a61e0c7c08da9056a25f23c1c19d1d6e3af475d838b1b52171c40d86c7111e1e0a470cf7f1b5e067475a47df841a1f7a18dc3a50636240a3efc29d1f060674761431b875a0e9c1d8838d11f60fb43ef831b11ca077c47047df928a077c48a431b84ae0b1439a820d0d6e25543f087df0ff642dc18d91a1008200f4b2d81a91b31174e13885d2881f103c2299269121125ae2e585c892b303dc57e92e292ab0ee41df838d23b1250e01f91fe927b018428249358736304a356c32721910f5e356873d074e182c90082cd06ae0c9c1eb4881824203ac440493380c2054a14fc88927621e3c0d4829e85a30834357913f2b8d07c616881f0925f0a447f9492994de1df45394927a43a2d62491c18d030a55fa12ec25d207d065e0cb8e231ab206c46fd4197924635a40cb8e0a924706940cd8d56923f147c29089da923b4ea42fd491b829e054452f4913827e50642948537085643ba2e4c5c904e123fe35f848c91ef503c24486c3173d233e05a8488862b0c547a98ee5032a3e92458d1b7077d135605a801b01163e2a182c30509a922a65d58638860b162c2c68ac283cf2e3c18281e6910328949f28302837f258c0df802290ff1a84a54864923ae19445584875a10a420425d8e6e83e307c401744ad8d8649bc9ef840710ea12b44b147e78e5a4c0a2dbc7370b6d1f9616180f928ad1f567b18e9909a23dba266cedd099a44d23e3d593088d1eae551918889f33dbc3a88f428093012427c46d380921b4a22fc04908bd1e6602495e481070124041408f8092023a26fc04909bd0da602483688ee701246934771809248ea13bc04904ed1c4e02490348e230124823470d80923f7a385c04929c91c160248cd28a4f0124293432f80920cba37fc04912b11bde0248bf88db30124600441d8092107213ac04904e90a1e02482868da3012436844ab809212aa1e1c049078500c602480308547012415146d7809256f236ac04915e11a6e0248c24896b012425a46918092441a344c04911fd1a1e02494b88c37012430d431d80920c7233fc049297d13ee02484fa8cef01249d5465f80924c02319c049275d189602493ac8c27012489245ef8092446207ec04901f9137602484dc8bd7012434845e980921c422f3c6b10ef6438c52245e584b61bd22dcc257245d16de2ef92d70e3916b61a58b3284e309c42d3c5990bb115be08b8a948ab70544b1b428b87820fd2138c5d90b2a09c42b585d90af215542ad828b153a2b1c573849f0e6214343bd8ae32826262c4e186b926422cec5e188c314662974426935700ae27d2145c5d90ab6155414585790aaa05442b78a9b15ae4b7c393878d289e27022b7c1510af2155439888a910d621c43c6884d2326231c990856f282627544b589bb28aa015c86289af134a4be44da456f8f1a231c2bc8d4116250a2e0a890fd0d621b1c14588e68ab715ac2aa82b7162e2ba456c8ac10d1a1c5c9a98151149214d4435884d098603d41758e1089df012435f867d0d1e13ba29ec67d0d0a1b5a292c06519f5141e02483bb077e0c741d5444780360084223894e82d705ac46e44f787422752277c7130915123e20c848e89ab2b942c48ad4898f03a492a93e3023511462288ae6892f0e641d089b2891f2b642c48ae888cf29bc1c3899888c3)))) (q (q (ReplayFast.packedGroup 6 0x1774a628c5b2a42190c12586f092ab013c3e1943312a7178c2ee8952929f013c2f185df0bba0c2c4a78c4d026204ac09b8b69171230bc1948c0d04221f3c3e190dd12a70b7c17b8952929f0c2c0238045009e178c2f085df129e2e24092812916d230bc4ac8c0d04221f3c3e189551766037c4b3c00712c701f403d895d9696256e9d48b2c92ab178c2ee88cd10f225524acc94f171204a4617812516d22c64195803092ab0b7c4a9c1e917f5253e1858047008a013c2f185e10bbe253c5a5895301b203a40708bb316d201f40978007185e1f3c19482111819254e1858051009e048c58c85e30bc2177c9f79371222a132c2708c470e220fd441a87d10422254a4a7c051009e048c58c85e10bbe033c08893ef26e2445426584e1188e1c441fa88350fa2253c4a9cc0d065230bc86e812f16d1253e2f185df04220c2c05a8017225125267378e0b035637e24a1d05f1db606dc6e3486790ce250c0d081a519a24ea46bb4943a1364ea469f48679f5a3a8c67c81b7275236823d9d043036e370238dce0319ca061c7a345ed9be605bc66844db9bb211de23b81b1035a35da23bcd8d036e3a42164c2c920a90bb64e68ca71a6a06bc67581871c110b863ec896b00b509be265810d22d238646f782e11bd5024604889490bda09bc03084da84df17b44a4809109b6504c4b58b94846b11dc3ce4193a66e516421b4091962a02445398949158228542f6871b0a32442458b863d032612843ac9455046a2b649698b1083272924418899d13e609ba049cee114c502460488ac1142a0bb44ce40919582157c1b3809115f21c844a486ab02ae12842f6871b142a384416188670f6621240c9818f0986024c0e1850904e24b6a433c86721b256b44a1409186ce1c84708809092932b0454883d5142a2524435884d12892526a9f8a90928b12842af8c10928712842af95d2859716241654941867624d692a833c925b1dfc55249279a9e3e5473f4925a7f212323eac5890fa9247e9b783028c63056c318491982e23e9248ac61b167d13f627e825d08bd13f636192dc85af165427e425984b20b5cae1828486b30d640fb8b4c92171d0c38848f186ae480419d8743064d003600686bb11e1242639e9200895b165430784ac920712a42c78fbd0aa5183e2ca84070c1d03beaa894b1096238d2008c01101dd135600884d491f700444ac425d802209720dfc011037d21fe008887e91f3004448f47c780221f1a478c01116911eae00887aa888f004422348e980222b6a472c0111471238600889be8ca700443294205802208121e6c0110799237e00890449177004456746ff80221bfa031c01100c516f600885bc811b0044046488f80225492415c011105522160088b4e80130044004488380222caa370c0110dc1206e0088b26902f004458047df80222b7a1a6c01106991f660088b1e8cb70044441465980222c6a31ac011160918c60088abe8c0b004455d45eb80222ac2277c01129590a36008828c894b004449244658022461222fc01115310fb60088a528637004451442638022287a03ac0111425017e0088a0280bb00444ed405b8022266a02cc01112c5010e008895a807f00444a740238022008a01ec01100e9005661193908027114422f4011894a00441d2801300b6016427781cf0775004e252805b00b213bc0e78043007a00fc18d861f092247aa008c0130022057401e805b00b213bc0e7803f0bd6187c7f5801500ba017c03080f7094a1d741f6876f18fe098c2fd8d5328d24524232935f15f517ae02d805909de073c009801102ba17aa277c4ef094917ae1318de489df16647f544bf9ed21b3c79b44a5802a2b744a94435836a3a621cbc031060509460d08da080831af42f54015872e00545d68b98802b0e5c4748041007e00541f6961f27da0e9440b88fb0e7624d4496401592ba259c1cb88e90d72237c3b08043008200fc1d0801507461f7c16a8345097e25243a18357125a23c441e88c510fa1e2c4a086a123ae13bc313401592ce23a41d0895d0d72010c00a88fb086a0944496883d1186215ca7d8918886b237c02c8011014e016c020803d007e205c302890b013a327c66481a9033a06dc66e8cf11a2647ac2c881ce872f01040098011007a017402f890312ba23a432c88df056a05740a784a5086a0eac3ef8949072e23c49fd89410cb618d47958f38872f25744b38727008600f41c283970af2477221ac3ed0d7a587c4a4843511f618c48dd44a5808200f401f84a48cb323a40088903070e095c009815d029e196440987d910361814485481b80b2004413280a7008200f404e958d19360a4466e481791d2252410688fa8ff703dc18e8b4c8fbf010c02086bb27cd1e3e1d893f9195e38ac24640ef81de3d7c0ae460f8e7e1b0c8af92c92b92090c215878f0a42183c03a91dd090e03447de478f8f1e599c09f93a125911e3e96493a10e0e1b0c0348487091219ec309460f888a4b248af82430d8648c49318487151219ec2ae921d0df2183a256c94309591e0e27584888ee74acc93f89cb06c242c23b5c1a51ab91cd635c883c8e4b1e442f446ef858a1ccc53d46ed90f61afc34d91d688d311a46da46eb836606b476d437386e640b2374c0cf2c65065e31c8a0b032d1a1e78c8f5302fa06047058ced14161a1a252cd5f09491a1e9d4863889db) (ReplayFast.packedGroup 6 0x2cb4a878c50809700e45d98021144a2da40b38bda807300845128b69004e012c6108c490196011433f924b293245a45ed8c2f189a132c2e182370836038443188610f9221cc05c9181024e02ec623803917f6316c60681d3248904cea4c842f1766066c62b411da2d22eca070c509008a084c14e827118a1012e0258bdb14162da40bd816702fe2cb45d98c5101aa3022025c04b185e00840708c4d084e20ac131841318b635e41228c0d17f64a6c01485df0bba0474099804d1069038606b813b009630bc62480450836038470f803d181a089c12682450072316c5fd80bb00522244439805502ca02fc596947f1695038620d813b004217842ef84290842316c62380bb29fe222a025c04b07662f6a025c13d004247541d68bb3033230f2023c42f18ad00860258c0d004204f41928c3d03d2310c0238227045e08ac62d8c2108ca035c0688bdb03462d2a023c047189a038420d8c4881c30c2c2f185df0096303410885dd004203843e988910fa22da401381e9188604f401c8047189a01143ca80b70b7a316c3a6864481c300840258c0d0616178c2ef85dd01c243749c682df17f608a49b141e983d2282c5b441e9808e313420b8021064a30f409e804b181a0c2c2f185e10bbe013c41488210fa2203c1088215045e08ac14a8c5b18422d2c7b5842502730fcc6234021809630340238c4d0616178c2ef8c2f045a08443e7882314162da40108c430257105c0274021861630bc0258c0d045a178c2ef82110f9e011c62687d3112202ec62d8a0b16d243243e1812717f610a4301927900420fa2093c5e30bba0b940f440c9849a119205dc5df0bba1d4c11d841f0c89012e1948c2f008e313418580450bbe17740258c5b0ea608ec20f86451122202c1a9404f8bc2177425d83da80970ca4617833906620c2c58c85e30bba012c09c833906622c6437c80c9024e02ec610804b065230bc0238c4d0616011401d84111892032c0278c43078e4da45a68bfb21ba00a45b482e5112d032605d8c2100960ca46178047189a0c2c02285e10bbe132c2798c47007610441fa8835101e202487a82df21ba2da4013937f189102ee0648117189204ac2798c47017602fc062895c825703240258329185e0ce4198830b1632178c2ee890b025617a2064c04b065230bc19c833106162c642f185dd019204e62f4871102571e4486e8bfb16d20b940f487c310060bc2064c33906622c6437c80ed019202ec093cc47084a1eb2064c3391632312406486f717b502ee0238c4d082200ec0258329185e011458c85e30bba013c62186d9169a2fec86e802916d21e4c1728e2c809f011c626841100760c2c02285e10bbe1774015949300aa201c41b881d07ea0f6c28684bb06a22da416f90dc8097090c1948c2f0662011c6268b190096049c119823701da2fec61081d30db2487c621812b0176430c1008139009e01b432882bc825703b437c8047189a011458c85e1099613c427d8c57188e31241f890150b5212ec628869f16d2048e9cc8270817709d432d83ca809f17842ee803d1892035c06a8bdb165a170c2298c06808f04fc023804f181a0ca4617812704761384a848c5a809f011c58c822d045208bc0278c2f17f6316c3a184e109d60c842158286809f08b41178c2f2a0e316a023c04716d2009c09f830b008a178c2ef804f181a00e410887cd02462f6c09583f9169602ec3c3840b0a510fe6095830b0bc6177c0278c0d04221f3c01c804716d2009c2f094b117660374003832d80f6256a095c30b0bc6177c0278c0d04221f4c41b85e10255048e18585e30bbe013c60682110fa620dc2f081230257132c27583f9188d048e18585e30bbe013c60682110f9e00e40238b69004e17844758bb301ba259a027c04716d204fc19c812b17b6013ca6e8c4311d62c6409186f90ded048e5d985230b9e1734628854d18ae12f42988a9c809f04ac5ed8329185e0ce4198804716d2009c1858045163217842ef84cb09c213ac2f48c4700760cb4621840d07ea20bc40788230f0e013c05b84bd02450cb6213832d18b6090c2ff92590f46223c42d95e8882708fc131432d804e04fc08e8133106a02dc404803d05e208f45fd413389d6311c01d8045023a104c216412b827e0ccc61e812b03324c145d9412b89ce069c62b4127963208b411d8233181a316c5fd833106721c92091d1b30b9e314208ec5e10bbe132c2758c4708260fd2028c22b045e30844158c5a809f17842ee8d431891011e0278047185e2c641168050809f43741858b190bc6177c02787cd0422014660683390061013e02382df185e0c2c0228800808f2c641968030808b178c2ef804f008a2f6c0968133024e2da46178b89008e0c2c19490dd181a4d844a94047808a2f6c0938b89025a2da40998c2f026a31340918b19023901164a780450cfe2e2409294bb16d101164a78045185e04bc0948b69144a2e22022cbb3008e01142f185e100a22da409880dd189a04ac321888b03f7258c3c2412b824a2e240988c4d129e2c6407b836880a3253c0288b190bc2177c4aa882f02562e247c790dd099603dc17983f509f6311a095c047008a014402781230bc617842ee812b01be313437889530f821f2c3c2881d00fa01ec5a58b2d019e536c22583d91886109c1ef81fb00791bc64aa888d0c87253c028804f0bbe)) (q (ReplayFast.packedGroup 6 0x6d413e84fd034506d63878703212624820d1c3730e8a067c2478a831eb9067e07b875f0c6623a20bfc17f05fe347483281fd057906661d889608267195426d81330366083a0b2d1f71b11022e1d981cb076225ac0b292ad0116258430b80d70331022e4b580d7275202d4028808b0b22005c8fb80ff225630b468e82bc83330dcc6c4812b031606340bc8e0319ca05fe07f849904f601120b2c3b303964dbc480813d8b22058209cc151029e296a099c4db185205b43648f771b2e06dc74d412b86e60bea093c0511ea206bc6e6411f80a2362208ec77b22f1042650886e30c122e2c4c1839912f6292c8728a6481c329d456040df8ece037682d90591cb6415c82a813105920f041f840db81b63b947a981ab20bd036e3758b971e8d036694489f30ef628441c48998818f2c4c50888cd01b2500c06340d9919a3c0c063d395182e1b2415540bf970e03fc00e908b008902ee51b81791bbd02e65e587610ebe2a0a05bc1f7277a18ca028d3a900a1025e3a8917c80a301444874095828a5372028c05100fb033c088939880f7400460e8eeb0622410203ccd3d02ea417203bcd4d02ea41c202ac42b142d01460268d351df205d465f404f9bee05bc66b404d9c1233ac0c38d3480970a449fc8d7c808f108c0108b9e808b0b4c017403b8bfa1fda01cc3612cda00ba012c24504c5008639f8528800f001c596803b00422f6c0128c4d29a605ec5b440078076001c04393a6800f00845ed800700722e2201dc02117b6001c0258b88804300846218025189a109c01d8bb3029201142e6852c808b001c5c481ad18ad00ee0108c43004a313421387a318a200ec0038b8918ae06dc9fc8b4a8077009462694bb16d205242e6877903122cb2012c0071712011c5ed802501b6037c02a8b68804b011c5ed80251892106c0038b89006e178c2f0803b009a2da40228bb300a22d2c05f81b718ae1704027885d10c21e144198079092a2cb4225962e80a331240238bdb007601149fc8bb2808b01345b48025000e2e240d58c3d008a05cc6284045883600846218007171200dc02285e30bc20ebc61785c10a3621743c2807700f60142026c0071712013462894bb176606b40d48c571696033c0e8404d804a106c0108c43000e2e2402285b529762ecc0d48b4b00fa21748a3851b009901f60038b89006e178c2f0832d0f0900960038b89004e00945b48b2d27522d2c0d480548077011c5ed8c49000e2e2426584cf09a200ec62b8c47169611fc23d81a9036a2ecc61e902318a20254013807d16d102562da80bf0836001c5c48037008a2c64a5d8b6903122cb4b1783dd075e112c29382772aae0424610403b800e2e24267803b18ad01f60238bdb004a2cb4069802917f605040108c43000e2e242688c4718f6042c1228c5b0dbe07946104055a9762eca028d50f1659013e0228213053a172c628404d8e9a30bc1ef8c5a808f312420d80071712170c0268b69009e001c5c48027038601140238865033a2d2c01d829d18a21424022886504e2084a026cc490b86106c0038b89032a06740d08bb31696315c28991b718a230849d48b2d004a115442380468077001c5c484d10902311a010c007171217842ee80210076313420b812b07b22da42258c4908a62cb4a6d8db5169606745ed403b989200ec5b480210bc2177420a8d4307b212f4225845318a22cb4028804d17b501460698852809f068462b404d800e2e24a6d8038807731242ee85e1004200ec1ec844b028a001c5c48453165a36d49b78bdb009706545d94021807600845ed881d0056011e0038b89006e01140ca819d033e2ecc5a58c3d236e30840638055046e08ac11c8231185e303462d8bfb03a60c8c92b4039833a2d2a010c02b007600e40238c4d09762da40a0936f00422eca023c03b104a1e8440e88210056001c5c48037008a178c2f08c49008e02dc06b80cf01a601546108b4b165a014411b8231296601e46068c2f17f609943c2866901b62da2023cc49029200ec410880f005617842ef8139103a20a40038b89006e01142ef85dd08460bf41138055017e032c5a58c211ed6387c302824518b63034617804d17f500ee20a8c488073208c41f8821101e00ac0038b89006e178c2f085df00722da406d878500762cb403c8097012a2d2c06783f3188e120462b8c49092a16942d491b3189900ee01c881d0f52001c5c48b690bc200ac41080370bc6036c3c28ecf00762ecc02293a907ba2d2c0238147185e0b945fd827b184208dc05e8054808f00ec5d9962f08964ea45a585e10bba1de42d28c49017e301a01dcb6902de01f44ae4039904200ac0038b89006e178c2f0939901b2038c3c28963176500864108007171200dc2f185e101be07ea003c047000e2c3c5b440078042011c0258c570072310c02285df265e132c003882f10be195c62384eb189a105c25d85170b523122003c021008e19fc5d980dd0072310c01585e30bc21774411812b189a13ac623803b081a001c1ec807d00f6112c5a583171659012e023813b0072310c01085df023e2894997842f188e2da42658c4d08220a2ca55804e808f2f6c010804702663132023c047004228945b480391886011420b84bb009e208c42f851702ce132c08e4047989200842e185b1008e313201cc02100964a0400b8039176628945b4816f02e6) (q (ReplayFast.packedGroup 6 0xecc727800b01ae46cc735875100c22bdc2d58e6e802b0ec41d980df06160ec400a9403223900561d8882d232a0dca006c3b304e5002e06b83b30762072c045800d2436002c4b580592806236488e80150cfe02cc06e818b018e037e71980df1c6e0c446f940df861e0c346f640dd87620ecc06b81cb01160034005805911b225aca01911d002a19fc90d807b13c226bc51380f91cda359c14a8e3c80f7307403d40b392d6171405980c78b222442059c8f320b900561bd837d10360b7400a928102c901661d8896104ee002c2e6896b0396022c90d800d0b4a0ecc1d8805920b241748188e5b20b6106c73084b90ea21474431880903d605cc7ea8f47243a19fc2e294e11fe5016600683b112c20dca005c1cb0116486c00683b30762002c0648059055e091411f80b30369016600580c900b2035c1d884d501ba147c67380df11b2031a06fc08b001a0ec41b9827520b24184364845a81bb002c2e840c990561742063c0d7102e1742059c3b10766035c045800d00b244dc13181cb24360364070910904220e841cd8a4880b3002c0e585d1105643e2005c059001603241d889610396022c90d800d07660ec413a813880b3072c045921b01ae0ecc12280590cea19e433d827d0e1a1a8415e40598016072c045921b001a0ecc1d88059120e02cc940801d272a0ad413d82148167091426a85cf07fa13fa02cc00b0192173c0e5808b24360ecc1d8805927f24ea44b091c50165016600580591e06003499782450762031c8ca916d0a7e07cc09940c7801600341d8837309b5016600581cb0116486c1d983b1272a0ad413d80590de61dd410a40598116091406481cb01ae545463d8488801703242e7800d0116035c1d887612806236488e80dd01be08a414386fb05ba4a0428094bd15de181c00582451125002e1d89403050e0b7402c80d711b21234342837d15de072c06395670516002a063c3b101ae2364a0185cf01920374114828705ba016447f800d2502140489b81cb0116486c1d982630332031a145c08109ad0a1e1d880d711b20de4342868f091908a61d89137280603242e781cb0116486c00683b30e0649ec1bc93950a7a08a20ccc9f3131200cc2c6904f140d037e1d880d7050d037637c870f0e020fb406f40c98b9e00340e580d70762093449f80dd0e1e1c048e980c901bf0dec2a193088193093406e83b10e021dd406b81cb127e03242e7808b2436003414540dd849a135406b81cb127e03242e7808b243600341d880df232a193432582bd053a0dcc0cc80dc853b500c868927b043a080c38182dd0c5e002c47680810045066606f83b1232a09da06fc0d7049a072c49f80c90b9e022c90d800d0762066406f932f0cfe13941bd828b86e609d406ec0dd20bd037e0cc800d105a035c12681cb127e03242e7808b24360ecc1d884ff051617142668a31144626a41d080df10e90a2e0cc80d7049a072c49f83b104ee0a1e46c848884ef022c13ac971056a07ea131c3dd1f5108a606389f3251244243bd83a1001e2842063c461018e036c0e8c37b05ba4a020dac9710272241c99785c519ce118450889ad14320e54007413986e6003c818906102131d3c50840b3996607ec131400f986e2e2a006c1d10396022c90d800d01ae0ecc1d8810901660ad402e82b907ba540499892750032005c21f800f12e2087c19d911527de0cf447c93d50e121b4c2308a1102723c7470082e51e7502ce0068109275207440e5808b24360c2c1d983b10452135420581b52212084c0fd8e271b8e396c5c58fd5006a02cc818812f08c508ce6a38f4712d608be0d8905e83d307a494a41b58e7a06d2109c213221108a69d4800d0116072c1d88073055e08fc1fb8db907ba540400b897127de241c9ea910915063c946c582951e8d00360e583b3076253f416a837b001a14fcb11893507ed0036971867d07620b541bd940303960ecc15c800d0466573c19e410983a2072c045921b01ae0ecc1d88229056a017415c961f045e25ac2e78109196625c4131cd3721d2278c3b38751071d04264b5921b02c23c0c2b589710466098c10f864d27a20422131c16124360cec19e84c70df624fc3068108845f08a4b0f82b90396017415a81d10116486c1d983b112e2089c781822f046749543a09542845f05846228f03243608bc10f935d0c9a4f441ff925b021108be19d833d11d603a4387858f0cb108a60e8808b07660ec4114422b892e0e3a084c461021108a60e5921b042a182c0a9800b12d6164c4b88161044f317c69a41d18396022c90d83b3076209140e88e21056a09ec41881b5042b07ec07091090422084e1ca83a114e5084672d90311a5a03e40c48a11139a1d442e7905a83f74a5439081e98ef628441c28a6e836b241c8ca914503b1068e0da896b02a62a4c0d141d18116072c06b83b307621d0c3a0873d23360cec92a93ef262a00740889395056a09ec0d1896b036b0bb47828cad18bd068e05f90e9204e4a54390858d21f902fe4e28d37037606cc6c5408b87660ec4045882711ea0bac8e588f08117072c1d983b10c2e022c05f91b726de0bfc3ab890106061c0c3ba83730067250c01981871a7e328c0db8cd0817f072c1d981a3056a0ae443f80be834706641d892ad01160ecc0e580d70c2e0dcc26d80b50032005c07f830305fe34743848703057a) (ReplayFast.packedGroup 6 0x4d6005807b236e04b2081c00b04e223e403d82b50206481c8db94d302d504b60b1848510f615d2081c91303cd01ee4b5808e80970584984865e805304d402d8b9d0096040c014807b24f649dc75386fb0e061b5c6f841038096002c6c0404b8096040c005821c8207012c02d837502b23b8c0968cd70eae0eb40178102809700a40a18df700b63b8c6f88ea700960a3a0a1c14300b6090ea5d90f1077d050e0a18901075e08766f88ea68287016ca5d8ea7028608747d5845c843b016ca71936682874264771413580b63b8c9d48cd7025b061c0c08df729763a9a014c05b1d963b8c014826b19ae0f7475382671d623eac6f8402980b6056c77181431d4e00a409a812d1df6534c6fb40299dc63b2c02d815b02863a9c13b802900b6056c77183bf028752eca80828f1bed00a66f888791d6200a41188ef50d9e513420d94d31df5012e7658d7d017a09dc0138ee304ca034c1d7962f1dae04bc17182370096050ca4e84590616438475f41438816223c77d841b1de9012e35580f51dc63b2c9468d250286012c75f8243113e1b7c52c8f0082873b8c7658d7d017a09940a187510e9e3bec78085cd04923a1203dcee304ca3b2c6be80bd297637dc7758293053a034cb1782910d560a7c76b812f05c608dc15387e9100a43d4185807b03ae087444f8fb6853f3b8c7758d7d0526099405e814707ce0a7c158824f048e3c0475886cb05ce268a14fc5a5089613bc2058ef50552126a148d4bb1bee0a7477592772b260a4400b80f11176051c93b81612c5e1de4b3d89cf06e50a761478ee285233b8c59f828f830e335a03bc0771ed90a2e5478a90806700cc0458947051d0a1e01e8361120109de01b8d6084eb0ebc88b42739522098e5608ad908fa2c1a12ac017003a1d0c2b7423f894e24c2009c6a3002508ee0e581cd0016194c36f42298d7e184a10ac215017a0d2210acdb301863282108cff5202e0a446e441f3858a095c35b820d23ce0a7c8dd41eb870a1f920ecc75b1a0507463af86ec837b031420741b580a2329a023c4e9008d010e0218630818315f406041998afa0e4a0b9c38304a905963ae84ec827325aca6b405f80be22fa084c3a71211022e04583b680df0cac03740fb89ba226a06fc1630da1037600b86d481af0cdc19740918aee2642045c00b07710096583809115d10036351846e8017009406e800b0762035c04580250572003400583b30762031c02c931505aa04ec4759255067a01741ff95ce81170094006800b011626acb0f89ae8117009415a80dd00160ecc1d8808b027204247e487ed12520e0c1ca903101f624a41ca8fc90fda0e0c161836b2326232458b85850d72037c41e859b15ad04e601280dd00160ec406b408b804a037400583b10116035e030916c81170ec400580dd004a0ad415c800d01ae0ecc06381091f921fb449483950266022c2d187431c4258cc00741338b0a15fc574410995ee41e45308395206203ee3a7875120c220ac82d40df9f921fb4494808b872a0e0c82f40258016035c5a883b10016003401280a10766022a06ec00b01ae0ecc06e963321910376006800b01ae0ecc1d880dd018e470c381963306050376006800b0141031e1da8a3481170fdc0ec4059a80618a200ac51514350036006814100b100361d8800d28060c2c88e800d07660054045890107620c2c05983b30b8a031c76983b10016035c1d988d900c21eca063c2e314221d3c3a880c706223ba44158eee816719fc0e8400d8166022c18583b30762003406e9195105a3fb410680df20264cbc769810d15a1037e1d8919501be2c243c08b0c81bf002c57940dd81160ecc1d8800d01660c2c06e882d1fda083422b8b0c81bb022c1d983b1001a40c4185800b004a037c06e858681bf0ae415a83b30e7e25c407b827305fe2e1c8e0860316e10376185932f0fea3902012c00b11410036059808b0616002c1d983b10542009400680dd058a0dac40987e301f6037c104921d227a003c35c8fc913f1037e06b80de81f70c2c06b9195105a037e5a885c481bb0c2c06e9195105a478c53440dd8616035c4f3800f048a4874450830b0b8a3fcc09d932f041a00f41ff8a68804b02cc04580150616002c1d983b1004a037c139861706060bfc68e870301ba3ae41068a69232a228415a91c10c923f5a06fc2e313cd009600580d716a202cc01282c5002a022c1d880df06220b8c1508171234225c440982b51b36283206fc2e301be042477740df85c620ac774875114210096162808b002a0c2c00583b3076209cc30b82ff01ba3ae411680251dde20ac7748b551dcd0096171812f03861d3c1aa880702e24684748881527f21ef46bb80df1dd2052401287790816138c66840df95ee16ac0de40dd85c604bc18880c715ee0374801823b06aa200c3d280fb02e215940c38f27184e01ec3ab94d7117103764158fff16aa368a063c74f0ea2400c4158ffe8167005406e80b3018e0b8c4d240b381160c2c00583b30762003406f8a11001e48742e29281003a4e5415a80b281bf0d2c4d240dd81160ecc1d890311f6e031e00583b307620c0c38189ab238602ca045c3b10766002c0458901073e0e6c4ec8061226d02ce6a589d0801b0c2c1d983b10c2e00342e2408b87220e6c4da4015802a04ec02cc00b237d00561d883b301be0c2c00a82730762))))) (q (q (q (ReplayFast.packedGroup 6 0x371c49790e681fb357c79840d980160ebc05d80d3017e02240198fa90eba46541b2865501b2054c3009295083a234a06cc3af01760f9c8ca875d01a602fc2de808900660d9432a81530c161cf4300896b0b2603f46a3956123ee049a05fc0bb011200cc06983af1f520f9c00580bf022a03648ca890702da02a40428101233622f40b4836481b34ea406983af1f520f9c08a90a71362371c0828232817f0ebc05d83e70112034c7d4800b01b20454853816d13623d1c541856b201e02fa0b6c0d3075e3ea41f3938702010456a19816c82030ebc853811507a2054c7978f5503ca17347a740d98176034c1f383af011200cc2778fa900164cc4a6d80a92272005c08080d90313182c6a440d982da02fc2e580d882db4a546378171146d036685389b11e8e08bc6e340bf9a1a4a544d88d468113002c36f80bb07ce002c069824f0ca616f40aa8fbd043a034c763808900324cc410196588177002c05f966b006602fc1b2403380660d7405d4033849e002c06c90a706ba036433f8241251a091c03583af001629040b6803307ba58bca6a93a90102135c1a191390e0a096c2b68213221224bc6e3403380160ebc120835d0cfe0364520816d048e3f04466824f00d601cc5af8d0f27f20624134803312d106269fc88cd0cfe528c8538a411a1e3f040b6826912d231cc0c4895682db404476283131fcd0366466824f251a091c03583af001603945af89712512036489b94a31975039600583dd2c5e535404084d7068644e4382825b0ada07ea05dc24f251a091c03583af001603947d4816d12e24a5489c80bb03f625ac3bb416da75205b46db88bd0e0212a44958563025505b608a8a83146d04560b683d11e8d03961b2824f0cce0ebc0058b5f01ca07b491f90dd022a005c00080b5034605b417d41a39f0e1b2c83740e592e24a2405988d911a502fe0fc83af017e1cf48ca815300c225ac113923f21ba039400e8844817f02fc0fb931506ba0ebc45084d52866068a05fc00b2c3e07e40fb83af017e26ac03080db21ba4e5c4e38d14817f07e4b0f81f7075e4c54a19822721d225ac05f41f9a62a002c0fc846b12e107e698a800b03f232bc30581fa83f34c544b841f7875e033c0e781f903ee4c54146929d12e10a3698a81fa83f31cf475541f783f20d740679315075e002c0fb8caf150e084c62041f9819e073c00586df1f7a05540fc821d8b9614da0fcd433044d07de0679433039e0ebc00582271a2a43a40f688530b9616f40aa8d3113c634dc06586cf0ece29b44cb814f19c63d247a5809d284907b61138d1510a6278c0f28d3881e3058404390bd01e20572099cf451fa60b9c81c40a3962602ac827401381f620c4048825b02660df41bf87d927520e9438182dd25022384009857523ee123c806401381f6096c099837f0e0620c416e928111c255e43b086fb0fb21c3c1be83af074a4e6c04886ab01461bfca8c802303da080c1f0843b283a109430c80130cb907b612486df091e09da099c09101a6096ca6a813303ee233412481ed01f64b3436f80e103f2216407c81e7141907e65898a01142104ce04880d304b653540f6962f0ec220c433f80fb01160e9490e94bb120207e400e8159040604cc34f81cb09aa0f8c11d821d091e09dc47e864b0e8a186a13bd04f073a2c4a10ece1d09fe24fca8a41338cfe169417c85710b4a031c09981d483f30244069825b29aa07b4040962f01160e9407d815f03f215ac2e841f98e2622820f6c831028e0ebc123927706c903ee418809101a6096c07d83af21a249dc7c494d481f70244069825b01f642d403f8e8481f70524418809101a6096c3b0821d01f655e41bf88530df61c0c36f87711a1a0a2468040fb811602449d488310cfe087406983a506ea52ec42986df03da03ec6ef8bf118de062c0db88d481f705243bc876127520d9c05583050a3e13bc0fc872301f507b6048821d0dbe034c4298fd1106248741d293a90cfe0e7452081d5102e07b40218ae30abe038210ec2490519075677f9009062241420a1cc71030e31ba048c091077e050c381825b06f21e3c1bf41c781560c120a1c1c70bca050a0e3c1432af20244a5d83be828720c414193dd195e096cb13809112020c240e3865502862bec695903d030e39620a1c0911202096cb1382890122240414193dd195e096cb138309038e2bec048890105064f74657825b2c4e0c240e38655028607540f3ca110ef628520eac1d51f0e41ba0eac2e318dd0246418814305064f74657825b1d26589c5af81d506f20dfc43c80910caa0ebc1b3866f1962383c16d85750d9602aa048d21d075e071c39f80910296498ca0b862a8123174c0484143995e0e940a14197a49a01b4204416b9c26248c47141679bd231dc6aa81a10891050eb03927a822b43c491f80e506f5040e3518472811355841a640418eba010202ec10301120ad40058115028a0174213842b21de050c00695628287040c00582b501120454a69890e8207022400581030bb6023a081c089001617542d9869e81130224081800b00f64292081c1030ae10226005807b011218e4505800b00f6022417a82b51efa17c209ac687032e059c48c408982060aec05a80890d7e15dc25a85708207002c03d82bb04e223e40818135028618e49d480b5177e17ea0a1c2b50576282caa895230be1) (ReplayFast.packedGroup 6 0x1548858a0b068104f605185950ef602a457486c70e52095407085d927320bac3a58a14815347bc0518599015104b638c82c308e102a667380a301520d9c0a9926b0ba6073499781cb025a28fc517863b029e04f451981610b121f5427c81551eed04f69358196825b054c0518ce70ba64cbc0e1926b01520d9c0cb8367029e058409689c103f2270a096c391058a593c8d08ae115a220542c493b88153028c0548961074e0e9450d40a9814602a44b289b48153028c9e580a30152259453440a987360c2c05186c70c760834b1e82d111121ffc4b2897d0b5a279c5a980a90dca0afc163877314ce1954a4590031ff6020c1c58fe910321f1445340a98e3a47bc52a40a38f021a7a046c2cb0f1220f2031c2191629010e2c78063043a04b42c784ff011a010c00285d30116002c0e681cb02aa1b7c22d408d80c604b42c785d3043a02a402183aa80c7010c09680050b1e12a488d855304e219ec341800b0dba116a021c58f0fb242fc0ac858f025a09c49cc821d039a072c27f804312020a1c1fd808d04e9010e2c7812d043a13fc138800b06ce001401980a3084a04f486780630802010a09ec12d0b1e09c410e84ff000a0d9c0058033014610949ea94f10952140470e964302b2056c4a593ff0cea19f403181be81471b7c05140638b1e4d14254850109fe072c0e684d500c604f43708a170216076a09ec94b0145018e2c7806303de028c6eb81da825b04b42c787d9217e173c09694d303ea13a4002858f27aa08cc09e822e84670d9c05582db29b612220fac12d0a3e163c25486890466056c0fa82a300220dd47e8808b0b9e199c30283ba8467163c3ec41f58b1e04b439184a90ebe00c41b38521000a4f5410e815902b642f443f88e50b9e02ac0fa953105b508be290851f11f21b84a6283be825b47c42c787c70a4212a4117823311f2240c85e887f025a1c8c0438011054508ce002845a845f0014379845b09521d7c47c8fbd239e173c28340a98a76173cb08402183423c7a002c233045e163c9ea875f004219d433d91cf046a147c2e794d301522bbc0028487010e110400884df0e4617e48db8cfa81531b1ca6d8637194a54c404080a90d520a5a11ac2330b1e008433d91cf04e219d44924021846608bc363858f27aa12a401082352c86387428084ff0966252c9fc800b194908d601085cf217d0086119858f0ba6534c290851f045e1b1c9ea85d70a8a08d4a6d86372a6202040548167194a0194010926b03ce03e407040218472019493f80211a7508e6af483cd0ca908d62c782330ba6534c11786c70952157411a8bd70d921b3c63c8da9191508d6363875f010e08d4241869b19f6019405a42358d8e43548db8524846712a471a422f8b1e12a471a821d8cfe52642e94201840222747eb420f841e136c21a8d94842b06b40d88d7c840737140d48ed883f304342c48e9883ef0c9c175888083db138448541e58066022a0ebc5670aca29da0e9c1a1198906d60058b9b17b214a41384197a3de1b142218d1b0f8e065ca0741a38f32503a0c4cd5f1e420a546c3416d82da0a4c724416d9b8a35a41728dac82d3074c11e919b261e080203cc16900f23d6a0b4c1691a5a05e46724169831a44420a3c38925f9041609e8437020a16fc34f4105827a017486782cf06fe10dc34f8105174501ce039806b16e600f44428550828737dc0ce8d66827b017416790cf06fe1b7c7de80f70ec2534c181950709ba137c29b413186c60d8401e412784c2008a08dc24f0aa1045612588ee82031b2c36790948067051c01940e5a7aa1644029c4430ad61a9c8c384752752014a05fd663046902ee20d91aa8113473c8fb407588ee06e40dd81b31ad5013e6c981b71d2d01360da804d0352013a037cdb30d9e3722019c00b075e022405f83dd01a658bc3bc808109ae01d401985bd0dbd00ce0058089017e0f74b17803309de0ebc3bc80d30102135c03a83e30d563e147818203022a05842c985470176058c1b2872300de039408040758d5619844c2864102c201d41bc41158d56004c7df85d0820b488445b40bf817e002c36f8105022a093c7de90cf075e11ac04488cd06ca0184b0f92e5039a25ac2de912b12e21a7453b8ac12066434a08ac5cd00c1041605f80bb001642ca06ccc6f18e2061c85340bf817e00cc044836501b201840e681050ce64b8a082c13d00c1036605d8489017f036405f81cd0cce054c45040d9817e073403040bf806602ec04488cd0016073c01e82fd18f624fc20580d9294602fa06cc5a5119a03640a1928900264a5206ccbc1075e085485380d9020a06ec6e88dcb03ca36ca082cbc1075e371c873905920c2434c82d8e5b006a08e451e40d9842a249c80e905f1cca41ec6e7823902623cca05fc3af08f232ec06c8283195e33fc0c4927b017d0366944869d157102fe0fd821321a60a2a05dd3f9011302ec9d480bb01a602fc2de8089006613bc1d78fa907ce002c06c8105120e06243429139216a4cc44b880172ac2046c2e580da820b002c1d7810501b202ec06980bf02aa02247d4810112e244e41a1848a82030ebc08041058176034c0448033075e3ea400581d7108607ec06983af1f524e5c10982fa81b302ec05f8089006613bc06c940b0612074c3c882810c96443206cc0bb01a602241d78fa901b207ec080d1090426)) (q (ReplayFast.packedGroup 6 0x1d0c508811301c203e485d84ad215a2c340118a6f03f61f1c1618e5f07ca275472e814d089a517a011c75f10620b541d192e322621fac46e867d0345002600386b1000a14642b081510b1626043c688c70bce13dc47386b515ae12b45864007962e001605480a30ef61b1c003830b005a2ba40028ad9021a002450a80e11c220adc01187f901fe1f9a011c49f142a0d2c38c884b0fe2015c26288950aaa15a41e789f3179a2a42004c00701520c2c0c8877b01521b1c88480070736028c185802d15d2001456c810d03ee00244ce82d116220a9407082b70e2e008c07280e105163dc42b4809d199606d4014402384a61a64583863d04e610f42b5805f115607742f988770fba008a004c2cf22e200142bd9579160e056431e80090e020adc55b8272805b001c054877b0d8e00b456c945501c100b6025877b015200b453980712af2001c18580a30072012410e40398ef602a4025802d14e601c42bd8b070c7a1b1c051811d054200e42ca8100807315ec16780f70ec2137407d809100724ea49318c78823b1654080851f0a420c6c04880132752322a080c5d30016004a038c0070ef602a4363802d14e6012c884839b059e03dc18580a3133a0b4458880710c6a16543078407043a13fa038c77b01521b1c0168a73009644244ce82a500e20b3c29780070146123c56c81f7021a0544080800b022a2cdc21b85090d1a06140c68cc682033a2c766896b1d9606140c68e9d07ba332a038c77b015200b4539804b059e001c185852f2a222034363910901460384a2a8ad900e221b4443963d22be2c42038c77b28aa2b642979677094205441cd92670a722a4433892d3162218ec106827f0d9e3fd2025c52f000e1cb4054877b0d8e2854160834b02a203842509677009601c444a404b8d8e1dec05480070e5a00b45398a1505820d2c0a8811d01c21c64297967718ce22bc2508e110202012c3ac80a313e6096c09686f50a12147c290875509860c6c365884916c221a208ec52f01c259dc708800b0066516408e959d1bfe27cc09c8012825b16542e9411d806628540708e1128b22d943cd410181521dec00380ff87362762038c79b1f621fba025c52f091e2b6416087190eb21cb408684a70fce1fe48aa866d114500b6003830b01520d9c0c840078152028c3bd8a49005a2c4425686c701521dec070800715d2292456c804b14e64d5c0a880fe80971dec0548ad90d8e03840038ae902ae012cb3b853480971dec054800715d2055c1b38ad90e560adc363848f01c21c5c524802d16221d04051886b10ae449c1f79109042601c437381e7152203dc36189752462012cb3b896b00a101c63bd80a914e6001c574802d1622292405186c7221212b456c872b0259001e3af80a90ef629240168b110e82028c00380f7059a0d5c17583970c660892011c7af0162164465540078ef602a436380e10e2e00b45888a49142a38440118a730e42053c00391092846204442687f311321d440388ad9093e015c26285550ad20f3c548843d1309001e3bd80a9142a29cc161875b0e421c5c0168b11149226740b9800710221fcc44c8749114a127c0388ad880471dec0548a150d8e0384524802d16221d0405183a310620b544ce89f3221201c456c8101152210f42b5820502b60564875821b004612bc55b41018ad21f5cab24071895a028a016c0a90ef6292405186c70c2218ec0168a7307464d5c418899d00e22ba470881010b1e1d0c9ea811311060a2ca98809d196e330c66080650376493464b4101a6ae1dec0548e110d8e20c44ce8a150c76184405182b702022c1c32a827303c615ac8078e811c623abc103410181521dec15b8ad926ae384436380e1142a1c64418899d07461ca431d80a30202213c4288887116a1abc3aa8209068e1644072833b11060a2ca9890dd01de0c1a080c49f0e32015c2628569079e2a44353866080e31dec054935710620b541d1852f02a201c44f981010e861dec05486c701c23844b3b83bb038600cc0c7833d21ae1ed2080c0a90ef61b1c0808ad880e31dec05481510c761844363807115b205449ab810181c203fe2978e112cee2a5c908853480e302a436387430a5e20c41d1910917362f648cf807100d6034407f84f5043d03fe3a182d507460d1419e8d8f022e4d94313407185aa0e8c46f8e1f067900b6054877b149201c407f877b0152285416187190d8e442412b836704261ca42ef80a301c207ec708814f29de41a4408849d109a1fcc55b90bd05d20a2c2aa87510d2e0dc4016844f28bd03fe05486c7221201c431d80ff0ef602a436383c306ce028ca6f828b056e098c9fd899d023a444c33540ff8ef602a403883c306ce18ec30880a3001607340e585910f8e0adc07f8489282e1ec4080902881ff02d400b80ff05d501c63bd836701521b1c88487290c222ba40ab813d15b204b40f382cd02c201c400581550ee6195451b41558ef6267408e960280e30d9c3bd80a915d2055c3639109027a1ca456c812d03ce05841ab848f0c7618440518071077e0d5c166919f1eee3c6c4b58d19169a00e40a9c27b166d01c6363806d00e210dc2158f77146e3c6c4b5817f1a3104f63a180a301521b1c09e851f0a4203843bd80a915d20d9c394863b0c2205843a581e7059a0d5c0a985eb17a60e5a0a9c357059a1b1c51b806517ee) (q (ReplayFast.packedGroup 6 0x277c8154045804a019c02a80430a3e135400580fb039a17342e781310292534c24c804523ee01fa012c06700aa010c28f84d5039a17342e78131004a4e6450594d3008a005c8fb80b5009d009603380550086002c07d85cd0b9e04c448080a30dbe08ec09c915112ca240401289f5019254cc8fb40258b160092051c06700aa010c4b2800502aa162c58a405580ce147c26a800b12ca1d840e685cd0b9e04c40a483a305aa1d0c0189357042e0cf419f80a300aa13ac27086590dbe066c0cb41a395c6157c55c419b800a055407081510b16157c73e85a71c11065e36f839d22120554070855f041642241d08a0e827307340a4842b142e1354124825e80cf04c40338901001603ec4b28367039a17342e781490a5210ac7fe813901b303641e28d0c8273071c589928921e504c6613800b039a0ebc019835706c204c409c851f084e3ff403380a901f6445ca01836f1209065602e81cb0c9e1b7a0c9c105114105fe0bf89f6832324041d792ac831f03b49f740df808612a443d81d121761d0c04386a10e46037a08ac08b00660eea07dc5cd01f5035e28f8521022a2eac59b890f12d602a417a896b0c721a2c06b418d8a42147c07b8761059e137400594d326ae04541b488a8831330c48548d0a830b13247dd85c7212d060ea78874309fe109c69d403b8dbe00ec36e417f941a1dfc50a417380ba0af2027d00d042a013a0adc15b1e2e36940d88fba82b73e8c6f14159873e45e207fc0ff0681017e116805e822f165403040b982161e5a05bc10521ed02861d28961074a4b2c00280b70e722c2439e80a1074a02e439d8061255a45a45a9916713a102e639d87030172045c4b28ec9130d045e05c873d0e721cec4b28a2b15ee2b244de839b05a22b2c28280b7816e018205cc5a50e7602e4002893d15a502e639d80b7000a2b4a05bc3a5222e433c00581048147007c00b81171639019e03381cd21b501fe83b8f7302ea3542033d6330282002c05185cf00ce022c01982f70262109c55980b880cf173c0518067012a01fa033c141075e028c2e780b7017200f4022d39928b2019c02240b989323fc205bc5cd102e02dc1ac9458816f002c2e680fb075e0eac3ae945901ee02da051d1b310a61734255814126de4e642a6801f23ee02e402880a3008e122203fc43908f201fc19a407380e624fa0aac00515c5051e0db8250827b1af404186dc827310ac0a5803c8267336c099819b03a504ce66c819519d904b6096813320fe12e47344133897612dc736412d9c8e420a094cde5122a19ba093c127034e06cc78541279f32066c7a3411d8282245c8df962681ff4d2c35640fda14e118458940e582920152064c1331c5d02a6002845a814b014429540a383264e6407b85ee80e301c40518d1704ce3422051c26d04d63f12038cfd5202209a4696405f806e04a4643405ba9f2057c0748a9480af097493a40538fb6049c1c0404b831203f2024d5f50b3e1ce40cb403f85860e641b6403986ae022a016c5d71f7a032487740299a4634a48244009acde4c8a003c01d002e186c01f4005800e00140048a6f074a00a456b8b830e764fac2528060805300144ea8005000e002453783a50d8a507c4cc83a9148a258457b9195161a0e6cae387e110ae060c55e4009800a2754002804b15ae00e45868049005a001c1eb8009148a0b14014404ba3de001a01cc007000a1b0430589d5148a00e41629195071a49ac2bc86c10e721cdc086967515ce4ba411f84a71022082442b93390c5d012600286b313a900b60028a11005a2af2014c71d03e6083401487fc805b001400382c30e3e00b424f8038805b0014003802d007347bc56b402d800a001c0168a4509262b9c3ad89d50b6e59d4586402da5e6001a004c39513a9001e0048519000e4f542b595bb0b223f4402985d116d638fa003c0070d8e29d40028007005a2b5c3588ae702a2157c27b88e6805b0014363802d000e1464358800900722664573858b009229bc9ab8a1102a230d4265874325a61654586811301c2157c98880f910da21ac4388e79110e21343dc86c9128a051c0de88ac809320e45e1872f155e2b5a01cc0050a320024003802d0d8e20c45378399029e01245738039095a275456b89370abe29d2024d3d50ad656ec2c880f10b2e174201cc005161a1cbc4188a6f07321ac4363858b247a1ad40f488c51182209c9fd887d216e07744ea8b0315f64ba434a86e50be500b600280090a3200b40a68151029e2b9c537856b00b500b60028519000e1ac4004802d148a2b5c59889f10386230c42b8a4529be2b9c21b8509121900b600380050d8e29141cf873300121ac428c93d515ce05442c58769118245549888a7480531b2c31f40238786010a004c0050d8e0a2c28c800915ce164400380050d8e008c56b858d0e620a2c0048ae70d6200b40fb802914de1f1c0a78399107220f44cc88c5118621f453a875f0ad2127cac88b0307d6177420283d5094607648478f612102077452285430ff500a600380050d8e002457386b10a324d5c3ec8a45029a038408689f10ad2127c0e1802916761424138402d800e0014363800915ce1ac450880a514de1f64070942d01f2001400386b1014a29bc2c685191cca0e244cc8831148a08740868df88047001400386c70516002457386970a32163c02183c309ee) (ReplayFast.packedGroup 6 0xcec1a3835d21e200cc06486a72a6209e40e0866e819328345898719251254ec0ee82ef015303e455c408381062b4a035c2d510620e8c3b087db231219f4342953700d60d7462a861306760c9c5d0800b21bd00b6051861113a21ae4569873100ae29049ab9321005a29ac462814f107229ec43e89950dca209c9fd81dd15fe2bec32a8b130be61c543be85f51eee1a4c5468af5079e25ac8c3402d829a015c520835701461844569873113a24c849ab88c5118229ac43e90b7218a29ec4ca86e52192209c9fd80e301e623c40ee8aff15f600b42f986930c8d028e02b8a4116121d0405182cd06ae03fc90040a380ae29045848741012229ac4e88ad30e6243ec506409193a22b4c39893211186215c02b8a4107460b541a28b130107041c041405795a60c2c0488b1500ce2bd42c18057013f02841d292f080af019c57a8a6b00ae2c4a04dcae30127068c2ad409195a62c4c4e8858d0e6e4c84461810d10ae020e9608ab880af2904162836715a6143c041806315c6053c162810d0e6e015c26c83ef13a2095c3dd80b10921015e1c88855216e015a041c3910b06129c619815703bd019e4b2845a80af46844e8405380ba00b604188a1001610dc016803d075a002c02980a921920b345ec8b9b0a52534c06b4053805a00f41d6890117b22e6c0c68528808f432448083aa805b020c4508057007a020c005800522122c4c5208b150e4e209c016827d008e174c1388579264223048aa859525b61644569828b02aa4d4c8f48532808f020c884800500ae29041d18a6b04ae00f41d690c901ea209c0168b1527f62c4c39382b3055e0e3400582a1028a014c02380e10636147c569858d0e6a448c4618209109a18b454b8afb0aaa341202bc03d075a07c4041800b06160eac3b0859d120215ecabc825b04fa038c450800522122bfca698005162a1ae458985d30af2438c46288872a0a117c5844055925a2b02022c067012500f6022803d285a015c002805d008a00f48db83ad001602441d1805505123e5a02ac05d000a02441d18a41008a015c01e91b7075a002c2e485950cde1d5c02a8a0d04de2b4a02ac0551419024602e804500ae00f48db800500164a540b0859111c5015e02e8045007a46dc00283ad00164374048813f293252dca5883a30a3e4a54781834f06364e5416d80571419024607482710ba619bc2ca834f07460482022c083008900f604890dd000a0eb4005805d0be2379470a8b1301aa09c43a7813f1aa60934215803c8123002c0489337086d024600585f11bca4ea44b5863880af188c304817b0ed5015631187470eca0b9470c819d1b55014e0a282fc808f10ac0a2831a805b09140a9400988a2002485940199846445a003c00714160064016869f0b5e16ac73a402d800e04ec0e780cf0f0600b200cc00714163ee434f8c270b823d62003c007013e026c2b88d1f0aee1be4383870f0e0218cc02387d9075e00b4946916f0016014c02a801911421aec3ce40198606440432e851107560d0488f801904b254044b88d3680ab49ac8ba865c808f011c04f8d1f005a026c37c8007075e1c0434f85710fb21c1c319870f060612c4223857722de002c02a846d01a6015c312848880ab028c4b885ab13c5011e04f809b0e021c1c37c86330ae21f642bb843d088e001c1d7928d22de002c0678055008e4ea4239809107d1001e003809f85f2027a062cd471cda05c47ad409f80a2013a003cd1f0ae21f6404d86f90e0e1c0431986f7005a15dc21e8007088e002c04f80c501a6028c06d8c0b20150316b0e808a81470974749409f8fb21c1c38086f90dee1c3c00580cf27520154b0e8047060632bc4b880da81231a1406784390e0e4ea423988530e1e1be47498303045225c407e93730d8654ea02ac7010d4645dc45040478e0e184a018d3a9062a000c2fd401f9d1233141348e8a800701f49d48003121e021c071815d236e02442eb805520fa4af40c9400380fa000c04380e329a6057413888b121e2028c0c9400380fa4ea40728bb501ce060478993a900fa060461d80c9000609c434f4003818a06049d48145292e00c400f80471e22134c0de8f0f2a9a112ca658841107e207c3cf94eb0006027c132826b1cce185412280d102e5039e505813281cb01f450593a902ea04ca064c07d0191036637494bb2732039c71a40c994164ea474394e3249902d62c289f28147021c0718513259a0572044c2d9003a1d0c222884480ff033c08893ee80a71b7c13b401b819e02d400d801700a60b54940406794c21dfc535405583c20612022c05d114100b699680258b9e0094098800b005a011402a81490a5210ac6ef806706b617342a780f111ed019e0b083d11e6a3d044ef8f7480ab011400581491ffa14a2022c02d004a17342e790bf02c201443c1804e805b17342e7800b029201540168ffd0dbe433c26a85290492022402286a30509015601285cf0b9a015400580670a9e03c41ad88f680cf05840d18ce7091e2a0c25f40558b9e01fc9ea9611051615a407040258b9a173c00580fb00ce147c02a8043004a47dc022807f800a068a022c02d047644ac18c800c804b002c07d8131008a24042e785cd039a019c02a8043004a01fc09c915101ca1d8474190511fca0b94051823b0e460da40ea89e081470014506407f8dbe03640d190a320a2)))) (q (q (ReplayFast.packedGroup 6 0x389c9d4866f05b6333c01b81a119ee385c7bd8e1b0186049411882ad1f3e042420d9143082a3e847ce8f9b0296531424181ff03065372021c16102c61be43808543025100f602b81a7037635b201ac03d006a04d4021857100dd00f609a80cf006a01bc0b68271029600f400280fb00e6093ca6280cd0c720c9417a403d806a03bc01e8127025d05b601a802c8107001404141358af204ba067c035019e17ea097c03501de04bc0378fa512d60182097c06f006a072406785fb275204d44b5869e819f01bc01a80ef21ba4cdc18a827100c101be01a80ef121e379486e93a9031100d600580ef02da00cc0378035036206dc79d8f2f1d1e08dc05e90dd1c02009c0978f4d0b5e1b3c8d5841b030a3d3a037c0ef019e05ec037811082db05ec0778f53019e06040bd803301de053c6e7903b03523b9486e8d3701a6214c839875114dd033e067817b01de4ea4083c07d1a6d033e005816d0302033c429803301de4ea403e8dd513c632cc68a85ab0ea204dc11b8af71422042403981531a62041c06580bb20d6455c46b416da75203bc005807d02d906060bd818102f617440bd8006830b05ec0c0c025000d05fe7a88f4f0ea20c020bdc06101de25ac0b99459044d05ce00281cd001625ac0ab815301fe01cc05795012bf600320b6cd310d9e34520a3ced11e7606a46df40ef92e20196002815680870f240218c65123a18e417a934b0059010e1e4891d079218e417a80530ba603bc25484eb0086051c2a98333063e10cc3418db727ce019206fc05d0151006606f80188013002400c416b832a0062022c6c70089017602e8018807700ec00c400d801a006205bc0b7003104f609e8018823b047400c41698b42006205fc0bf0031010602080188207040c00c415d82d20062082c105003101ee03d801882af4a7400c4155acde00620a9c23b00310546363817e828f240c00c413983a20062099c7a7003104c6b308018824714dc00c412194ae006201fc03f0031044e2888018811f023c00c4111a1660062084d0cf0031041eb13801882033df400c40ff9f7a006207ec431003103ee7fe801881f3543400c40f1943a0062032c6c700c9039eb39801881cb199400c40e38dc20062070c7df0031035e9e6801881ab596400c40d1ac3e0062064d5f10031030643d801881731a4400c40b1a3860062055d1d7003102a69108018814745b400c40a1a2ea006204ec6bf0031026e35e801881271a9400c40918d460062046c6a10031020e36e801880e71b7c00c405b814228ec02d406b80ba016a033c1d714f9018e7668f37035236ea02dc0050031015e0dc8146807f017436d402d8116014c1df4019805a00fc00c94ed162900663b18019114100fe1c68019007e2bd4571815100ae29ac1d28b150aae2ae202bc01915ea00fc5718057148200b40cc806a80af0e3400c8af5007e2b8c1d183a714d6030458a4019805a006402d88fb00322c4c02b803f15c600b45358221162a1c9c1cc815713a24c8414c88c122aa58dc2ca80830aaa174202dcb13141a1c6400c803f15c600b41108b1500b6142455c84a1034603e426192110135016e0168a0d162600643a18057007e2b8c2ca85d302a2044c019800b209e13e40b094f900b60e8c4189151010e3f8c0b689d08033290402b803f15c600b45898067162a018c2ca839f0106174c080800b039a072c4ca81510032413c04684f917c619fc50684ff268a01ca046cf430cfe0f7405c84fe8033073400583af0066408400c905f04d634fa041c02d00ae00fc571860f15722c2425086b51182455404d4057807e2b8c016858b00d500fe016894d12a2015c2bc80ab06ce020c57a802300864f541108a0d151a2c541cc90bb217e05342aa89d1252a2ae401f82570fca0dc407c88131022070c0d281c5013a1f8c42687f30ba60a6c44c850907a626e2041c057005a1614035d1ef1629015e016859b13a201ac016805700862282035c02d2176053402b8b1509521574584872f2642230485b806b14d60e843a183c30746283408980a91cdd01ae02b8b15074200b437785b914820f0c5064057a3de00b604889d100d62c5435c8ad30b1a1cc41d08769118242dc8aa88c510fa020c57a802d00ae29040498a0d059a0d5c9ab8a6b218a053c4bc8299132a1b94864882727f607748cd8aff0e82028c571808d2516156c3318a8d0aaa17dc1e78bcc814703dc3af95bb072e17bc0914093812227440358b150d722b4c2c6873107421da4460915501062bd402b8a4121f629ac04985910f55024e57184a7012502464e8806b162a1ae4569858d0e620e843b488c122aa020c57a80571482024453583a326ae28342c68ab9285a127c07c809b0b2239ba048c9d100d62c54569858d0e62020c57a802d0412015c520836721f623440b08a0d01620d5c86481f70b22534c07994bb04e205aa041c057148227440358b1515a61604398808314d643ec5068357145a230485b88c3109a053c864897901ea1b9455c897f0a15020e0358b1515a6160439889d100ae29049ab8a0d2642230c42684c1157101ae02b92f4805b015c520802d162a0e9c4b08109126500b6569858d15a61cc44e880571482028c308802d141a43ec99083a114d623144618831012221f43f98857132a2c4c379878b15fe015c52089d100d620c458983a30106) (q (ReplayFast.packedGroup 6 0x23341ee800b00b6027c9718071001e4d944b9801100c225b42c28b7880bf282c1d1883100b6279446e405b800a0e3402bc05d022a042488b401d80ba0414084837f2976007488b40558bb6541c039404f80ba0ef2025c06b0779012603283c48033014c000876106ee02e42ca896b22960554a9882430cde07349fc816b0265004600280c10092164400893f90ba5004600c80f10b220044a0b81490bad004602485430182021c078875f027200640468eaf0e46017403980fd0c3a100c00885e8809316440014047800a001a018c161006101160b080028073027c01c403d9972288201cc00702c2166400140298052051c180817f0ea205dc69940279ca2009a015ced71b8606a47a040299dc63d440d48dcc804f00a453b40078136001c9e2870300b6164c4b0802703960ebc001891f0001009e003859300ba49ac06b809b0ba603ec7578112804755fc63a81a1034a3262003c59f013624e471280070145006e01e8048800f1a7c00d809b00460384050870317460ebca5d80068047028402e870101fe152a00dc09b22b6148a009c3af0161001e18180008007004c00181ad03620114018800b000a006c0038d7502ea002464c4007803600140188013000606cc0d693a9000e1f6496a80d900021c042f680a1003b0ebc0234007800a00c400380250095006e0038031000a002c0018013008a282c00d8961003a03dc95680ff0046246c20c802712164a0407580dd0245009e0e580ed00720462011c031000e4b54011818e803b006c018800500160004084801c8037282c00280310016009c00083a3250203ac084837e800700c4001800b003600ac1d1928101d6024a015c01b0006282c0188001004f0bac03a401b8006004c003801b00022a0c01181f68037000c50580130062006c00e805704c2096c0b79501195206bc69f401dab8a0152001c013000601b49d4801d006205bc03e8948803b33640d58d3e8007004c0018ee50352373c9d481070061000e01883af0016001c00e80130006080c03182370ea204dc11185a5000a05d40b88179009e017c0d48027195235a401584691bb5017e1118d7f19b23bdc6fc80bd083611a4778802b2355009e11b81370352377420d80cb013204348314003802605d402293a9002605c40018cc0803b004c0188007004a007477e81a920e637849d481751a9d00765058007006200947ac4013804e004c00e806d00fa00c2025c0df10dd009e009801d00da4ea438d8013003a01b49d48027037233146f3818701b5009e009801d00da4ea46768949030e3d4a00ec0310026007400080b30026007400082d506f5007650582eb00620114505819101ee009c0038013265e4a0433b873f250200744b0800b0c2e50340258db0804f01145058007002600c40e6801b000203dc0fb82eb2502005c07580dd119d004e018800b000e0ebc00987d90002067c38088bd000a03fa009c0310026009c381800106fe002c04040518ea2119a013c005002600c41d793bd0016001c0e681cb00e603fc0858122802700c41d78045002603dc00280a10c66011a009c00700620ebc00581cb004a000490d83a50026009c7b78e071e7e3d3c17189f30b1627d2013c031075e002c000801307460e9400381cb243600942d2805f1e9a3cbc79d8e0100a2032c36781370ea208dc013895f0175017e01883af0016000400983a3074a001c0e5921b004a27cc03780511e6e3cb402f8dfc80df3da47028f3d00bf162c17189f480a34e6c065841b0d9e0424039837f24ae454416e9281268a10647058e991e523d0c5d7802700bd011633c8681008a1d843af875d00a231a45e7891b029e40ba028c7610ebe2a0c3b080010eba1c2438386fd0062001c5dd81b903762dfc5a18025178a01445d88373067a4e9403f82d7045618843a98bd280a31d743b0835706e500c6018868117c219e4022c053010500c600385d300620bd431c804500a20002022c13f01ee0114037836880a300c417a80530c720144049c37f01030014084406f866e1c2a018c91d141600c2028c6fb05aa0da2003c00700de15c4087805102b501d61d7861680df01bc2218553095224ac3d581f7000101be00386390ebe00c202bce6f1c1606bc6b4403d807a015c6bb81a51d4501b603a820e8093012484d40558cfe232c94040498a063aa2022c0f703da0da2021c00100ba024c8b7928d008601141f382ff03fa05a2022c05d195e03e2021c05d023a1a1407c40358fda2632009c01300590006000806d0086018401a93f900160442021c03502c20124000804300da0e340e18035029a054402282f903d60152036c005000200d49fc80c102c101a6002807280870794000c005000200de02e83ba800300d40b0803700020d7c878802c8003010c01a816302c200dc2a4854700a60004293876f00d20014029807280d33c0c0b1806e8087000400280d4800300d49d4834f01e62cfc0b080370a82014c021800100e5010e01a8081014e01a403680ad02c200dc016854700a6058c41d800500c20c7407285ff017d0006725800113a622cc0be81428003000476086cd1dbd00de029800500e600dc4db8053006a00b400290f100863c0c0b1897101ce030a01bc00502ae00da061c0d500df23f4283403780a600d40169583000a01cc8788f0302c625c48a88fcf11c6) (ReplayFast.packedGroup 5 0xc00580050019000600580050002000c00c800d80f63792005c00b0042002c0018029000a01ea005c005001a007c00580df000a034c0aa80ae801b007c01580030b2a0194017800500ba03fc21b8105012a00343df402f801e289400f802b00ca52bc30f800500720eaa015c005011e000a00fc0050192007c033801f001e289405280298032004a00fc00f144a007c0028039001e029408f80190755007e03580030b2a001401c800f144a243c2e68011005200f4180815501560234017800f144a007c3a8802a805f33540bb8e9480573a340bb8ccc803f0014084800f144a00cc7da83af05e60dfc03c8a83073e007c4bb4029801e00f40868a790ac22b1a013cd47018a05e40c58e02801f009c00793570025009e008800f004e4d5c0128173001e4d5c0b08027004a0d5c4b5800b05d6050441382cd0052046c002815302aa0802014cdbd00e5003e0078000804f0d5c016402580220112009c69f000a017405480071252004c002805d004a031c52688db006a010c1dd4013800e00941d54007800a009c047805d000e009400080f702c245bc94681650086004c045803b0eda1ba40a0891701c604f40908be7012243b42b985591ce600a4017802a807700040028027011e004c021928d007e2e1a017c05100ed004e946916f000a017400987390241009e0038044804b0014068800500020d5c0128035008604c2012c69f12520094000800302c209941c38003078639042c18357000a0174166802d005e4fe44d5815d1ff1009634f892900020d5c002805d059a023c181802f0386010c07a86e91356057401a866b029e0e1c10888150b761eda00ec0470016457200cc005004a0064029801d27f2044200ec003003300140138025075e00742ce80610022006200ec025004e0dd404f803b003a018201dc025004e0dd40328053013e054c039801d2785009e032802500a64e6c0138005013a00ea013c025075e167408b8005004a014c007932f075e1674032945900c225ac17080a9266247dc0264025800a015a010c96b0005003e00793148037001402e8108801f003c9ab83a3004a006c019928d00b1006e00283a3011601740079357004a01841d1801b2752016c4338831013e43c413c893b004200d453f93f1011a02aa012c00f26ae0e8c012803321e2001402e8027003601ec2ca8054804f0e8c02d809f010e4ea4337896b002209e40af8089091d00961d1804b10624d5c00783a30676502c2d2805b00160f7446681cb004a0734002806901fe285c865840b020600442ba91f7004e04b461c9083178e025a007c83126ae0e8c16a805f027603a401989412816))) (q (ReplayFast.packedGroup 3 0xeac0018001000a02dc0a284368007000c0008005001e01741df81050cde199c0244003800a01740128073086e1654a838005001e0eac02740018006001c0009579000a005c01c800b001e25ac1d58373004d001e00d80012572003c00683ab000a001a006c01b00024ae4002800d000f00e4003400d800600344b58016801b003400d80012572002c0078227004e056400a40178036000495c8012801b000c00d80012572002c002800f001a4cc4a808091010a010400b801522f20e7c00f802712d600742b8401f801e0eaa00bc0050036003499880912a020214020800f002e4a04a57800125720eac007812a801b) (q (ReplayFast.packedGroup 2 0xa002c019000300040b080110025000e032800500020414001800f00c200b402e82430cce492c9268003000a238c83e80b502020b6a001c003002225ac018800104e200140078105000e46dc03994c50059001e001896b000a003c000821d02c609c4a69816711c6061c011805d0011000e0028037001e) (ReplayFast.packedGroup 0 0x8005013e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35763 : (runProg 6 (evenMask 217) (s35763,get4 s35763 0) p35763).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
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
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 30] [48] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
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
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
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
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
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
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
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
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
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
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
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
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h62 h64 h78 h79 h87 h94 h96 h103 h104 h106 h124 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35763 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3581,Z7601,(R u1 Z7 1)⟩,⟨Z913,Z5407,Z913,Z913⟩,⟨(R u103 Z1802 103),Z6370,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2601,(R Z7058 u94 94),Z2601,Z2601⟩⟩,⟨⟨(R u65 Z206 65),Z3784,Z7773,(R u65 Z206 65)⟩,⟨Z1121,Z5694,Z1121,Z1121⟩,⟨(R u103 Z2021 103),Z6646,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2743 117),Z7165,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4414 u62 62) u126 126),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1336 u94 94),Z5859,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2238,Z6789,Z2238,Z2238⟩,⟨(R u121 Z2937 121),Z7288,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u14 Z666 14),(R (R Z5136 u62 62) u126 126),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1499,Z6174,Z1499,Z1499⟩,⟨Z2407,Z6915,Z2407,Z2407⟩,⟨(R u64 Z3281 64),Z7418,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3632,Z7657,(R u65 Z33 65)⟩,⟨Z967,(R (R Z5452 u62 62) u126 126),Z967,Z967⟩,⟨(R u68 Z1848 68),(R Z6453 u94 94),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2649,Z7078,Z2649,Z2649⟩⟩,⟨⟨Z258,Z3833,Z7846,Z258⟩,⟨Z1182,(R Z5769 u106 106),Z1182,Z1182⟩,⟨(R u57 Z2089 57),(R Z6721 u94 94),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2780 117),(R Z7192 u94 94),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z545 u79 79),Z4607,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1370,Z5966,Z1370,Z1370⟩,⟨Z2275,(R Z6829 u94 94),Z2275,Z2275⟩,⟨(R u121 Z2981 121),Z7320,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u15 Z712 15),(R (R Z5198 u87 87) u106 106),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u15 Z1573 15),Z6222,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u103 Z2444 103),Z6937,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3375,(R Z7448 u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3691,Z7701,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1004 68),(R (R Z5504 u62 62) u126 126),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z6536 u94 94),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2681,Z7109,Z2681,Z2681⟩⟩,⟨⟨(R u4 Z345 4),Z3882,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1239 57),(R (R (R Z5788 u62 62) u106 106) u126 126),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2158,Z6745,Z2158,Z2158⟩,⟨(R u117 Z2843 117),Z7224,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4688 u62 62) u126 126),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1391,Z6038,Z1391,Z1391⟩,⟨Z2325,(R Z6857 u104 104),Z2325,Z2325⟩,⟨(R u121 Z3040 121),Z7349,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5283 u62 62) u87 87) u126 126),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u1 Z1663 1),Z6273,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u64 Z2471 64),Z6983,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3488,(R Z7491 u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3729,(R Z7739 u94 94),(R u68 Z164 68)⟩,⟨(R u117 Z1069 117),(R (R Z5570 u62 62) u126 126),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1955,(R Z6578 u104 104),Z1955,Z1955⟩,⟨(R u53 Z2721 53),(R Z7132 u94 94),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4216 u87 87) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1299,(R (R Z5830 u62 62) u126 126),Z1299,Z1299⟩,⟨Z2219,Z6768,Z2219,Z2219⟩,⟨(R (R Z2911 u104 104) u128 128),(R Z7252 u94 94),(R (R Z2911 u104 104) u128 128),(R (R Z2911 u104 104) u128 128)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R Z4729 u62 62) u126 126),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u96 Z1431 96),Z6121,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u14 Z2357 14),Z6893,(R u14 Z2357 14),(R u14 Z2357 14)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7374,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z879,(R (R Z5325 u62 62) u126 126),Z879,Z879⟩,⟨Z1744,Z6316,Z1744,Z1744⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7028,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3539,Z7535,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3586,Z7627,(R u65 Z20 65)⟩,⟨Z917,Z5411,Z917,Z917⟩,⟨Z1815,Z6402,Z1815,Z1815⟩,⟨Z2608,Z7064,Z2608,Z2608⟩⟩,⟨⟨(R u65 Z213 65),Z3792,Z7791,(R u65 Z213 65)⟩,⟨(R Z1126 u94 94),(R (R Z5700 u62 62) u126 126),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z6666 u104 104),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u117 Z2748 117),Z7174,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u15 Z499 15),(R (R Z4506 u62 62) u126 126),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R Z1340 u94 94),(R (R Z5864 u62 62) u126 126),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2242,Z6797,Z2242,Z2242⟩,⟨(R u121 Z2941 121),Z7296,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u14 Z670 14),(R (R Z5163 u62 62) u126 126),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨(R u14 Z1517 14),(R Z6193 u94 94),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u15 Z2414 15),Z6921,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3331,(R Z7428 u104 104),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3639,Z7680,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z973 4),(R Z5472 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1860 68),(R Z6470 u104 104),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2661,Z7086,Z2661,Z2661⟩⟩,⟨⟨(R Z276 u78 78),Z3840,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1206 u32 32),(R Z5775 u106 106),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u121 Z2121 121),Z6728,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2786 117),Z7199,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4613 u62 62) u126 126),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1375,Z5982,Z1375,Z1375⟩,⟨(R (R Z2292 u106 106) u124 124),Z6835,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u57 Z3001 57),Z7329,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u15 Z716 15),(R Z5213 u87 87),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1592,Z6236,Z1592,Z1592⟩,⟨Z2459,Z6944,Z2459,Z2459⟩,⟨Z3420,Z7456,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3707,Z7708,(R u4 Z152 4)⟩,⟨(R u68 Z1012 68),(R (R Z5508 u62 62) u126 126),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1917 117),(R (R Z6545 u94 94) u104 104),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2693,Z7115,Z2693,Z2693⟩⟩,⟨⟨(R u4 Z352 4),Z3886,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 Z1253 57),Z5797,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2162,Z6751,Z2162,Z2162⟩,⟨(R u64 Z2876 64),(R Z7232 u104 104),(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4704 u62 62) u126 126),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1396,Z6054,Z1396,Z1396⟩,⟨Z2336,(R Z6870 u104 104),Z2336,Z2336⟩,⟨(R u64 Z3059 64),(R Z7354 u94 94),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),(R (R (R Z5301 u62 62) u87 87) u126 126),(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨(R u65 Z1700 65),Z6278,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2481,(R (R Z6995 u94 94) u104 104),Z2481,Z2481⟩,⟨Z3495,Z7509,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3735,(R Z7751 u94 94),(R u68 Z168 68)⟩,⟨Z1088,(R (R Z5579 u62 62) u126 126),Z1088,Z1088⟩,⟨Z1968,Z6592,Z1968,Z1968⟩,⟨(R u53 Z2728 53),Z7137,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4248 u62 62) u87 87) u126 126),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1311,(R (R Z5837 u62 62) u126 126),Z1311,Z1311⟩,⟨Z2223,Z6774,Z2223,Z2223⟩,⟨(R u57 Z2921 57),Z7260,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u14 Z654 14),(R Z5069 u87 87),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1450,(R Z6129 u94 94),Z1450,Z1450⟩,⟨(R u14 Z2366 14),Z6898,(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨Z3237,(R Z7385 u104 104),Z3237,Z3237⟩⟩,⟨⟨Z888,(R (R Z5361 u62 62) u126 126),Z888,Z888⟩,⟨(R Z1762 u106 106),Z6330,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7038,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3547,Z7576,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3593,(R Z7643 u94 94),(R u65 Z24 65)⟩,⟨Z941,(R (R (R Z5415 u62 62) u124 124) u126 126),Z941,Z941⟩,⟨(R u4 Z1827 4),Z6414,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2613,Z7069,Z2613,Z2613⟩⟩,⟨⟨Z225,Z3800,(R Z7833 u104 104),Z225⟩,⟨Z1135,(R (R Z5707 u62 62) u126 126),Z1135,Z1135⟩,⟨(R u103 Z2029 103),Z6682,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 Z2752 117),Z7179,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z522,(R Z4563 u106 106),Z522,Z522⟩,⟨Z1349,(R (R Z5868 u62 62) u126 126),Z1349,Z1349⟩,⟨Z2253,Z6809,Z2253,Z2253⟩,⟨(R u121 Z2945 121),Z7300,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u14 Z676 14),(R (R Z5185 u62 62) u126 126),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R u15 Z1565 15),Z6206,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u103 Z2429 103),Z6927,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3341,(R Z7434 u94 94),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3645,(R Z7688 u94 94),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z982 4),Z5480,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1877 53),(R Z6494 u94 94),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2666,Z7093,Z2666,Z2666⟩⟩,⟨⟨Z281,Z3860,Z281,Z281⟩,⟨Z1221,(R (R Z5780 u106 106) u124 124),Z1221,Z1221⟩,⟨(R u121 Z2128 121),Z6736,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2808 53),Z7211,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4644 u62 62) u126 126),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1381,Z5998,Z1381,Z1381⟩,⟨Z2299,(R (R Z6842 u94 94) u104 104),Z2299,Z2299⟩,⟨(R u57 Z3011 57),Z7334,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u15 Z720 15),(R Z5231 u87 87),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u96 Z1640 96),Z6252,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2463,(R Z6961 u94 94),Z2463,Z2463⟩,⟨Z3430,(R Z7475 u104 104),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3713,Z7727,(R u4 Z156 4)⟩,⟨Z1023,(R (R (R Z5549 u62 62) u106 106) u126 126),Z1023,Z1023⟩,⟨Z1935,(R Z6553 u94 94),Z1935,Z1935⟩,⟨Z2704,Z7120,Z2704,Z2704⟩⟩,⟨⟨(R u68 Z366 68),Z3892,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1270 121),(R (R Z5809 u62 62) u126 126),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2198,Z6755,Z2198,Z2198⟩,⟨Z2882,(R Z7238 u94 94),Z2882,Z2882⟩⟩,⟨⟨(R u15 (R u14 Z603 14) 15),(R (R Z4715 u62 62) u126 126),(R u15 (R u14 Z603 14) 15),(R u15 (R u14 Z603 14) 15)⟩,⟨Z1418,Z6082,Z1418,Z1418⟩,⟨Z2346,Z6878,Z2346,Z2346⟩,⟨(R u64 Z3071 64),(R Z7358 u94 94),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5308 u62 62) u87 87) u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1720,Z6286,Z1720,Z1720⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z6999 u94 94),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3505,Z7517,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3741,(R Z7759 u94 94),(R u68 Z172 68)⟩,⟨Z1100,(R Z5585 u124 124),Z1100,Z1100⟩,⟨(R Z1972 u104 104),Z6610,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u53 Z2735 53),Z7143,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4308 u62 62) u126 126),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1316,Z5843,Z1316,Z1316⟩,⟨Z2228,Z6780,Z2228,Z2228⟩,⟨(R u57 Z2929 57),Z7269,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u14 Z658 14),(R (R Z5086 u62 62) u126 126),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1472,Z6142,Z1472,Z1472⟩,⟨(R (R (R Z2397 u78 78) u106 106) u126 126),Z6905,(R (R (R Z2397 u78 78) u106 106) u126 126),(R (R (R Z2397 u78 78) u106 106) u126 126)⟩,⟨(R Z3258 u128 128),Z7390,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z895,(R Z5387 u124 124),Z895,Z895⟩,⟨(R Z1787 u39 39),Z6340,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2581,(R Z7043 u94 94),Z2581,Z2581⟩,⟨Z3564,Z7584,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3601,(R Z7647 u94 94),(R u65 Z29 65)⟩,⟨Z952,(R Z5428 u124 124),Z952,Z952⟩,⟨(R u4 Z1834 4),Z6430,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2645,Z7073,Z2645,Z2645⟩⟩,⟨⟨(R u14 Z242 14),Z3806,(R Z7838 u104 104),(R u14 Z242 14)⟩,⟨Z1152,(R (R Z5758 u106 106) u124 124),Z1152,Z1152⟩,⟨(R Z2055 u39 39),Z6714,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u53 Z2757 53),Z7185,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z540 u79 79),(R (R (R Z4584 u62 62) u106 106) u126 126),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1366,(R Z5914 u94 94),Z1366,Z1366⟩,⟨Z2266,(R Z6823 u104 104),Z2266,Z2266⟩,⟨(R u57 Z2950 57),Z7304,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u15 Z708 15),(R (R (R Z5190 u62 62) u124 124) u126 126),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u15 Z1569 15),Z6217,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u103 Z2435 103),Z6933,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3355,(R Z7444 u94 94),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3674,(R Z7693 u94 94),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z989 4),(R Z5496 u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6514,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2670,Z7099,Z2670,Z2670⟩⟩,⟨⟨(R u4 Z335 4),Z3868,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1226 96),(R (R (R Z5784 u62 62) u106 106) u126 126),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2149,Z6740,Z2149,Z2149⟩,⟨(R u53 Z2821 53),Z7218,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4668 u62 62) u126 126),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1387,Z6014,Z1387,Z1387⟩,⟨Z2320,(R Z6846 u94 94),Z2320,Z2320⟩,⟨(R u121 Z3036 121),Z7341,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 Z724 15),(R (R (R Z5256 u62 62) u87 87) u126 126),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z6257,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨Z2467,Z6978,Z2467,Z2467⟩,⟨Z3458,Z7480,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3722,(R (R Z7735 u94 94) u104 104),(R u68 Z160 68)⟩,⟨(R u117 Z1056 117),Z5562,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1945,(R Z6558 u94 94),Z1945,Z1945⟩,⟨Z2715,Z7126,Z2715,Z2715⟩⟩,⟨⟨Z387,(R (R Z4181 u62 62) u126 126),Z387,Z387⟩,⟨(R u121 Z1277 121),(R (R Z5816 u62 62) u126 126),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2214,Z6761,Z2214,Z2214⟩,⟨(R Z2907 u128 128),Z7245,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z644,(R (R (R Z4722 u62 62) u124 124) u126 126),Z644,Z644⟩,⟨Z1422,Z6106,Z1422,Z1422⟩,⟨Z2350,Z6886,Z2350,Z2350⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7365,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5312 u62 62) u87 87) u126 126),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1735,Z6306,Z1735,Z1735⟩,⟨(R (R Z2505 u104 104) u128 128),Z7006,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3531,(R Z7526 u94 94),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3776,(R Z7764 u94 94),(R u1 Z176 1)⟩,⟨Z1108,(R (R Z5678 u62 62) u126 126),Z1108,Z1108⟩,⟨(R Z1976 u104 104),(R Z6630 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u117 Z2739 117),(R Z7160 u104 104),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u14 Z459 14),(R (R Z4362 u62 62) u126 126),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1329,(R (R Z5852 u62 62) u126 126),Z1329,Z1329⟩,⟨Z2234,Z6784,Z2234,Z2234⟩,⟨(R u121 Z2933 121),(R Z7281 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u14 Z662 14),Z5111,(R u14 Z662 14),(R u14 Z662 14)⟩,⟨(R Z1495 u94 94),Z6158,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2401,(R Z6911 u104 104),Z2401,Z2401⟩,⟨Z3263,Z7400,Z3263,Z3263⟩⟩,⟨⟨Z903,Z5402,Z903,Z903⟩,⟨(R Z1791 u39 39),Z6358,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2597,Z7050,Z2597,Z2597⟩,⟨Z3574,(R Z7594 u94 94),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3582,Z7603,(R u1 Z14 1)⟩,⟨Z914,Z5408,Z914,Z914⟩,⟨(R u103 Z1803 103),Z6382,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2602,Z7059,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z207 65),Z3786,Z7787,(R u65 Z207 65)⟩,⟨(R Z1123 u94 94),(R Z5695 u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u103 Z2022 103),(R Z6654 u104 104),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 Z2744 117),Z7167,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4416 u62 62) u126 126),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R Z1337 u94 94),(R (R (R Z5860 u62 62) u124 124) u126 126),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2239,Z6790,Z2239,Z2239⟩,⟨(R u121 Z2938 121),Z7290,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u14 Z667 14),(R (R Z5154 u106 106) u124 124),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1505,Z6178,Z1505,Z1505⟩,⟨(R u15 Z2408 15),Z6917,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R u64 (R (R Z3288 u32 32) u62 62) 64),Z7421,(R u64 (R (R Z3288 u32 32) u62 62) 64),(R u64 (R (R Z3288 u32 32) u62 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3633,Z7662,(R u65 Z34 65)⟩,⟨(R Z968 u87 87),(R Z5464 u106 106),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u68 Z1853 68),(R Z6454 u94 94),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2658,Z7079,Z2658,Z2658⟩⟩,⟨⟨Z264,Z3835,Z7849,Z264⟩,⟨Z1183,(R Z5770 u106 106),Z1183,Z1183⟩,⟨(R u57 Z2091 57),Z6722,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u117 Z2782 117),Z7193,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z546,Z4608,Z546,Z546⟩,⟨Z1372,Z5970,Z1372,Z1372⟩,⟨(R (R Z2289 u106 106) u124 124),Z6831,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z7321,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u15 Z713 15),(R Z5204 u87 87),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u96 Z1580 96),Z6224,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R Z2450 u79 79),(R Z6940 u104 104),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3412,(R Z7449 u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3692,Z7702,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1006 68),Z5505,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z6537 u94 94),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2689,(R Z7112 u104 104),Z2689,Z2689⟩⟩,⟨⟨(R u4 Z346 4),Z3883,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1242 57),Z5792,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2159,Z6746,Z2159,Z2159⟩,⟨(R u117 (R u103 Z2844 103) 117),Z7225,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u68 Z586 68),Z4696,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1392,Z6040,Z1392,Z1392⟩,⟨Z2328,Z6860,Z2328,Z2328⟩,⟨(R u121 Z3041 121),Z7350,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z758,(R (R (R Z5290 u62 62) u87 87) u126 126),Z758,Z758⟩,⟨(R u65 Z1689 65),Z6274,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2472,Z6988,Z2472,Z2472⟩,⟨Z3489,(R Z7502 u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3730,(R Z7743 u94 94),(R u68 Z165 68)⟩,⟨(R Z1070 u87 87),Z5571,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1957,Z6581,Z1957,Z1957⟩,⟨(R u53 Z2724 53),(R Z7133 u94 94),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4239 u87 87),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1300,(R (R Z5833 u62 62) u126 126),Z1300,Z1300⟩,⟨Z2220,(R Z6769 u94 94),Z2220,Z2220⟩,⟨(R u57 Z2917 57),(R Z7253 u94 94),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R Z4730 u62 62) u126 126),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u96 Z1432 96),Z6122,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2359,(R Z6895 u104 104),Z2359,Z2359⟩,⟨Z3211,Z7380,Z3211,Z3211⟩⟩,⟨⟨Z882,Z5333,Z882,Z882⟩,⟨Z1750,Z6318,Z1750,Z1750⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7031,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3540,Z7536,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3587,(R Z7633 u94 94),(R u65 Z21 65)⟩,⟨Z930,(R Z5412 u124 124),Z930,Z930⟩,⟨Z1818,Z6406,Z1818,Z1818⟩,⟨Z2609,Z7065,Z2609,Z2609⟩⟩,⟨⟨(R u65 Z214 65),Z3793,(R Z7806 u104 104),(R u65 Z214 65)⟩,⟨(R Z1127 u94 94),(R Z5702 u124 124),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R u103 Z2026 103) u104 104),Z6673,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u117 Z2749 117),Z7176,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u15 Z500 15),(R (R Z4508 u62 62) u126 126),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1341,Z5865,Z1341,Z1341⟩,⟨Z2243,(R Z6800 u104 104),Z2243,Z2243⟩,⟨(R u121 Z2942 121),(R Z7297 u94 94),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u14 Z671 14),(R (R Z5170 u62 62) u126 126),(R u14 Z671 14),(R u14 Z671 14)⟩,⟨(R (R Z1522 u32 32) u62 62),(R Z6194 u94 94),(R (R Z1522 u32 32) u62 62),(R (R Z1522 u32 32) u62 62)⟩,⟨(R u15 Z2417 15),(R Z6922 u94 94),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3333,Z7430,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3641,Z7682,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z976 4),Z5474,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1864 68),Z6474,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2662,(R Z7089 u104 104),Z2662,Z2662⟩⟩,⟨⟨Z277,Z3841,Z277,Z277⟩,⟨(R Z1207 u32 32),(R (R Z5776 u106 106) u124 124),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2123 121),Z6731,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2789 117),Z7200,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4614 u62 62) u126 126),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1376,Z5986,Z1376,Z1376⟩,⟨(R Z2293 u124 124),Z6837,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u57 Z3002 57),Z7330,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u15 Z717 15),(R Z5215 u87 87),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R (R Z1605 u79 79) u87 87),Z6238,(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨(R u64 Z2460 64),(R Z6949 u94 94),(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3422,Z7457,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3708,(R Z7719 u104 104),(R u4 Z153 4)⟩,⟨(R u68 Z1013 68),(R Z5529 u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1924,(R (R Z6546 u94 94) u104 104),Z1924,Z1924⟩,⟨Z2695,Z7116,Z2695,Z2695⟩⟩,⟨⟨(R u4 Z353 4),Z3887,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1254 57),Z5798,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2189,Z6752,Z2189,Z2189⟩,⟨(R u64 Z2877 64),Z7234,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u68 Z592 68),Z4708,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1398,(R Z6061 u94 94),Z1398,Z1398⟩,⟨Z2342,(R Z6872 u104 104),Z2342,Z2342⟩,⟨Z3062,(R Z7355 u94 94),Z3062,Z3062⟩⟩,⟨⟨(R u96 Z803 96),(R Z5303 u87 87),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u65 Z1703 65),Z6280,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2484,(R Z6996 u94 94),Z2484,Z2484⟩,⟨Z3496,(R Z7512 u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3737,(R (R Z7754 u94 94) u104 104),(R u68 Z169 68)⟩,⟨Z1090,(R (R Z5582 u62 62) u126 126),Z1090,Z1090⟩,⟨Z1969,Z6594,Z1969,Z1969⟩,⟨(R u53 Z2729 53),Z7140,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4252 u87 87),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1312,Z5838,Z1312,Z1312⟩,⟨Z2224,Z6775,Z2224,Z2224⟩,⟨(R u57 Z2922 57),Z7261,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u14 Z655 14),(R (R (R Z5071 u62 62) u87 87) u126 126),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨Z1469,(R Z6130 u94 94),Z1469,Z1469⟩,⟨Z2376,Z6901,Z2376,Z2376⟩,⟨Z3255,(R Z7386 u104 104),Z3255,Z3255⟩⟩,⟨⟨Z890,(R Z5375 u106 106),Z890,Z890⟩,⟨(R Z1763 u106 106),Z6334,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7039,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3548,(R Z7578 u94 94),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3594,(R Z7644 u94 94),(R u65 Z25 65)⟩,⟨Z942,(R Z5416 u124 124),Z942,Z942⟩,⟨(R u4 Z1828 4),Z6418,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2623,Z7070,Z2623,Z2623⟩⟩,⟨⟨Z228,Z3801,(R Z7834 u104 104),Z228⟩,⟨Z1137,(R Z5755 u106 106),Z1137,Z1137⟩,⟨Z2042,Z6694,Z2042,Z2042⟩,⟨Z2753,(R Z7182 u104 104),Z2753,Z2753⟩⟩,⟨⟨Z523,(R Z4564 u106 106),Z523,Z523⟩,⟨Z1358,(R (R (R Z5869 u62 62) u124 124) u126 126),Z1358,Z1358⟩,⟨Z2254,Z6815,Z2254,Z2254⟩,⟨Z2946,(R Z7301 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u14 Z677 14),Z5186,(R u14 Z677 14),(R u14 Z677 14)⟩,⟨Z1566,(R Z6210 u104 104),Z1566,Z1566⟩,⟨Z2430,Z6928,Z2430,Z2430⟩,⟨Z3351,Z7439,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3647,(R Z7689 u94 94),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z984 4),(R (R Z5486 u62 62) u126 126),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1879 53),Z6498,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2667,Z7096,Z2667,Z2667⟩⟩,⟨⟨(R u15 Z289 15),Z3861,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u96 Z1222 96),(R (R (R Z5781 u62 62) u106 106) u126 126),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2131 u106 106),Z6737,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u53 Z2810 53),Z7212,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z563 4),Z4652,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1384,Z6002,Z1384,Z1384⟩,⟨Z2316,(R Z6843 u94 94),Z2316,Z2316⟩,⟨(R u57 Z3012 57),(R Z7337 u104 104),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u15 Z721 15),(R (R Z5232 u87 87) u124 124),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u96 Z1649 96),(R Z6253 u94 94),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u64 Z2464 64),(R Z6972 u94 94),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3451,(R Z7476 u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3716,Z7730,(R u4 Z157 4)⟩,⟨(R u53 Z1027 53),(R Z5556 u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1937,(R Z6554 u94 94),Z1937,Z1937⟩,⟨Z2705,(R Z7122 u104 104),Z2705,Z2705⟩⟩,⟨⟨(R u68 Z371 68),Z4143,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1271 121),(R (R Z5812 u62 62) u126 126),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2207,(R Z6758 u104 104),Z2207,Z2207⟩,⟨Z2892,Z7239,Z2892,Z2892⟩⟩,⟨⟨(R u14 Z607 14),(R (R Z4716 u62 62) u126 126),(R u14 Z607 14),(R u14 Z607 14)⟩,⟨(R Z1419 u32 32),Z6086,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2347,Z6879,Z2347,Z2347⟩,⟨Z3072,(R Z7359 u94 94),Z3072,Z3072⟩⟩,⟨⟨(R u65 Z840 65),(R Z5309 u87 87),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1723,Z6288,Z1723,Z1723⟩,⟨(R Z2502 u104 104),(R Z7003 u104 104),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3506,Z7518,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3756,(R Z7760 u94 94),(R u68 Z173 68)⟩,⟨Z1101,(R (R Z5586 u62 62) u126 126),Z1101,Z1101⟩,⟨(R Z1973 u104 104),Z6614,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u53 Z2736 53),(R Z7146 u104 104),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z436,(R Z4330 u106 106),Z436,Z436⟩,⟨Z1317,(R (R Z5845 u62 62) u126 126),Z1317,Z1317⟩,⟨Z2230,Z6781,Z2230,Z2230⟩,⟨(R u121 Z2930 121),Z7275,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u14 Z659 14),Z5087,(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1473,(R Z6146 u104 104),Z1473,Z1473⟩,⟨(R (R Z2398 u78 78) u126 126),Z6906,(R (R Z2398 u78 78) u126 126),(R (R Z2398 u78 78) u126 126)⟩,⟨(R Z3259 u128 128),Z7392,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z897,(R (R Z5388 u62 62) u126 126),Z897,Z897⟩,⟨(R Z1788 u39 39),Z6342,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2582,Z7044,Z2582,Z2582⟩,⟨Z3566,(R Z7588 u94 94),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3604,(R Z7648 u94 94),(R u65 Z30 65)⟩,⟨Z958,(R (R Z5429 u62 62) u126 126),Z958,Z958⟩,⟨(R u4 Z1836 4),Z6434,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2646,Z7074,Z2646,Z2646⟩⟩,⟨⟨(R u14 Z243 14),Z3823,(R Z7840 u104 104),(R u14 Z243 14)⟩,⟨Z1153,(R (R (R Z5759 u62 62) u106 106) u126 126),Z1153,Z1153⟩,⟨Z2056,Z6715,Z2056,Z2056⟩,⟨(R u53 Z2759 53),Z7186,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z541 u79 79),Z4596,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1367,Z5954,Z1367,Z1367⟩,⟨Z2267,Z6825,Z2267,Z2267⟩,⟨(R u57 Z2954 57),Z7305,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u15 Z709 15),(R Z5191 u124 124),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u15 Z1570 15),Z6218,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u103 Z2438 103),Z6934,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3357,(R Z7445 u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3675,(R Z7694 u94 94),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z990 4),(R (R Z5497 u62 62) u126 126),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1903 117),Z6526,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2671,Z7102,Z2671,Z2671⟩⟩,⟨⟨(R u4 Z339 4),Z3875,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1228 96),(R Z5785 u106 106),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2151,(R Z6742 u104 104),Z2151,Z2151⟩,⟨(R u117 Z2833 117),(R Z7221 u104 104),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z577 68),Z4679,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1388,Z6018,Z1388,Z1388⟩,⟨Z2321,Z6851,Z2321,Z2321⟩,⟨(R u121 Z3037 121),(R Z7343 u94 94),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z725 15),(R (R (R (R Z5275 u62 62) u87 87) u106 106) u126 126),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z6260,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R u64 Z2468 64),Z6979,(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3462,Z7483,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3724,(R Z7736 u94 94),(R u68 Z161 68)⟩,⟨(R u117 Z1058 117),(R Z5563 u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1948,(R Z6561 u94 94),Z1948,Z1948⟩,⟨(R Z2716 u124 124),(R Z7128 u94 94),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4182 u62 62) u126 126),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),(R (R Z5821 u62 62) u126 126),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2215,Z6764,Z2215,Z2215⟩,⟨(R Z2908 u104 104),(R Z7248 u94 94),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z645,(R (R (R Z4723 u62 62) u124 124) u126 126),Z645,Z645⟩,⟨Z1423,Z6110,Z1423,Z1423⟩,⟨(R u14 Z2352 14),Z6888,(R u14 Z2352 14),(R u14 Z2352 14)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7366,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z859,(R Z5317 u106 106),Z859,Z859⟩,⟨Z1736,(R Z6309 u94 94),Z1736,Z1736⟩,⟨(R (R Z2506 u104 104) u128 128),Z7013,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3533,(R Z7527 u94 94),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3778,(R Z7766 u94 94),(R u1 Z180 1)⟩,⟨Z1114,(R (R Z5685 u62 62) u126 126),Z1114,Z1114⟩,⟨(R u103 Z2014 103),Z6634,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 Z2740 117),(R Z7161 u104 104),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z464,(R (R Z4364 u62 62) u126 126),Z464,Z464⟩,⟨Z1330,(R (R Z5855 u62 62) u126 126),Z1330,Z1330⟩,⟨Z2235,Z6785,Z2235,Z2235⟩,⟨(R u121 Z2934 121),Z7283,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u14 Z663 14),(R Z5112 u124 124),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R Z1496 u94 94),Z6162,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2402,Z6912,Z2402,Z2402⟩,⟨(R u64 Z3269 64),(R Z7401 u94 94),(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨Z905,Z5403,Z905,Z905⟩,⟨Z1793,(R Z6361 u94 94),Z1793,Z1793⟩,⟨Z2598,Z7053,Z2598,Z2598⟩,⟨Z3575,(R Z7595 u94 94),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3583,(R Z7621 u104 104),(R u1 Z17 1)⟩,⟨Z915,(R Z5409 u124 124),Z915,Z915⟩,⟨Z1805,Z6390,Z1805,Z1805⟩,⟨Z2606,(R Z7062 u104 104),Z2606,Z2606⟩⟩,⟨⟨(R u65 Z208 65),Z3787,Z7788,(R u65 Z208 65)⟩,⟨(R Z1124 u94 94),Z5698,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u103 Z2023 103),(R Z6658 u104 104),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 Z2745 117),Z7168,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4491,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1338,(R Z5861 u124 124),Z1338,Z1338⟩,⟨Z2240,Z6791,Z2240,Z2240⟩,⟨(R u121 Z2939 121),Z7293,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u14 Z668 14),(R (R (R Z5155 u62 62) u106 106) u126 126),(R u14 Z668 14),(R u14 Z668 14)⟩,⟨(R u14 Z1506 14),Z6182,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u15 Z2411 15),Z6919,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3317,(R Z7424 u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3635,(R Z7674 u104 104),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z969 u87 87),(R Z5466 u106 106),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u68 Z1854 68),(R Z6456 u94 94),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2659,Z7080,Z2659,Z2659⟩⟩,⟨⟨Z270,Z3837,Z270,Z270⟩,⟨Z1186,(R (R (R Z5772 u62 62) u106 106) u126 126),Z1186,Z1186⟩,⟨(R u57 Z2093 57),(R Z6725 u104 104),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u117 Z2783 117),(R Z7196 u104 104),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4609 u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1373,Z5974,Z1373,Z1373⟩,⟨(R Z2290 u106 106),(R Z6833 u104 104),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z2999,(R Z7322 u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u15 Z714 15),(R (R (R Z5206 u62 62) u87 87) u126 126),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u96 Z1583 96),Z6226,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2454,Z6942,Z2454,Z2454⟩,⟨Z3413,(R Z7450 u94 94),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3694,(R Z7706 u104 104),(R u4 Z145 4)⟩,⟨(R u68 Z1008 68),(R (R (R Z5506 u62 62) u124 124) u126 126),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z6538 u94 94),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2690,Z7113,Z2690,Z2690⟩⟩,⟨⟨(R u4 Z347 4),Z3884,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1248 57),(R Z5793 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2160,Z6748,Z2160,Z2160⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7228 u94 94),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4700 u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1393,Z6042,Z1393,Z1393⟩,⟨Z2330,Z6861,Z2330,Z2330⟩,⟨(R Z3050 u124 124),Z7351,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),(R (R (R Z5296 u62 62) u87 87) u126 126),(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨(R u65 Z1692 65),Z6276,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u64 Z2473 64),Z6989,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3491,Z7503,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3732,(R Z7744 u94 94),(R u68 Z166 68)⟩,⟨Z1076,(R Z5574 u124 124),Z1076,Z1076⟩,⟨Z1959,Z6582,Z1959,Z1959⟩,⟨(R u53 Z2725 53),(R Z7134 u94 94),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4244 u87 87) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1302,Z5834,Z1302,Z1302⟩,⟨Z2221,Z6770,Z2221,Z2221⟩,⟨(R u57 Z2918 57),(R Z7254 u94 94),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4731 u62 62) u126 126),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1444 u124 124),Z6125,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R u14 Z2361 14),Z6896,(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨(R u64 Z3219 64),(R Z7383 u104 104),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z885,Z5336,Z885,Z885⟩,⟨(R Z1760 u106 106),Z6322,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7034,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3543,Z7561,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,Z7639,(R u65 Z22 65)⟩,⟨Z935,(R (R Z5413 u62 62) u126 126),Z935,Z935⟩,⟨(R u4 Z1822 4),(R Z6409 u94 94),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2610,Z7066,Z2610,Z2610⟩⟩,⟨⟨(R u65 Z218 65),Z3794,Z7808,(R u65 Z218 65)⟩,⟨(R Z1128 u94 94),(R (R Z5703 u62 62) u126 126),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R u103 Z2027 103) u104 104),Z6674,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u117 Z2750 117),Z7177,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4554 u106 106),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1346,(R (R (R Z5866 u62 62) u124 124) u126 126),Z1346,Z1346⟩,⟨Z2245,Z6803,Z2245,Z2245⟩,⟨(R u121 Z2943 121),Z7298,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u14 Z672 14),(R (R Z5176 u62 62) u126 126),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨Z1553,Z6198,Z1553,Z1553⟩,⟨(R u15 Z2420 15),Z6923,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3337,Z7431,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3642,Z7683,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z978 4),(R Z5478 u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1865 u104 104),Z6486,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2663,Z7090,Z2663,Z2663⟩⟩,⟨⟨(R Z279 u78 78),Z3854,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R Z1208 u32 32),(R (R (R Z5777 u62 62) u106 106) u126 126),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 Z2125 121),Z6732,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2806,Z7204,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4616 u62 62) u126 126),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1377,(R Z5989 u94 94),Z1377,Z1377⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z6839 u94 94),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u57 Z3003 57),Z7332,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u15 Z718 15),(R (R Z5219 u87 87) u124 124),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u96 Z1637 96),Z6242,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2461,Z6956,Z2461,Z2461⟩,⟨Z3424,Z7458,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3710,Z7723,(R u4 Z154 4)⟩,⟨(R u68 Z1015 68),(R (R Z5530 u62 62) u126 126),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1925,(R Z6549 u94 94),Z1925,Z1925⟩,⟨Z2698,(R Z7118 u94 94),Z2698,Z2698⟩⟩,⟨⟨(R u68 Z361 68),Z3888,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1265 121),(R (R Z5800 u62 62) u126 126),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2194,Z6753,Z2194,Z2194⟩,⟨Z2878,Z7235,Z2878,Z2878⟩⟩,⟨⟨Z599,(R (R Z4713 u62 62) u126 126),Z599,Z599⟩,⟨Z1409,Z6070,Z1409,Z1409⟩,⟨Z2344,Z6874,Z2344,Z2344⟩,⟨(R u64 Z3069 64),(R (R Z7356 u94 94) u104 104),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u96 Z804 96),(R (R (R Z5305 u62 62) u87 87) u126 126),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1706,Z6282,Z1706,Z1706⟩,⟨Z2487,(R Z6997 u94 94),Z2487,Z2487⟩,⟨Z3498,Z7513,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3738,(R (R Z7756 u94 94) u104 104),(R u68 Z170 68)⟩,⟨Z1093,Z5583,Z1093,Z1093⟩,⟨Z1970,Z6602,Z1970,Z1970⟩,⟨(R u53 Z2731 53),Z7141,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z428 65),Z4254,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1313,Z5839,Z1313,Z1313⟩,⟨Z2225,Z6776,Z2225,Z2225⟩,⟨(R u57 Z2927 57),Z7262,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u14 Z656 14),Z5081,(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1470,Z6134,Z1470,Z1470⟩,⟨(R (R Z2395 u106 106) u126 126),Z6902,(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨Z3256,Z7388,Z3256,Z3256⟩⟩,⟨⟨Z891,(R (R (R Z5380 u62 62) u106 106) u126 126),Z891,Z891⟩,⟨(R Z1764 u106 106),Z6336,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2560,Z7040,Z2560,Z2560⟩,⟨Z3550,Z7579,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3595,(R Z7645 u94 94),(R u65 Z26 65)⟩,⟨Z943,(R (R Z5417 u62 62) u126 126),Z943,Z943⟩,⟨(R u4 Z1831 4),Z6422,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2634,Z7071,Z2634,Z2634⟩⟩,⟨⟨(R u14 Z230 14),Z3803,(R Z7835 u104 104),(R u14 Z230 14)⟩,⟨Z1146,(R Z5756 u106 106),Z1146,Z1146⟩,⟨(R Z2052 u39 39),Z6702,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u53 Z2754 53),Z7183,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z529,(R Z4572 u106 106),Z529,Z529⟩,⟨Z1363,(R (R Z5871 u62 62) u126 126),Z1363,Z1363⟩,⟨Z2258,(R Z6819 u94 94),Z2258,Z2258⟩,⟨(R u57 Z2948 57),Z7302,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z5188 u62 62) u126 126),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u15 Z1567 15),Z6213,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u103 Z2432 103),Z6929,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3352,Z7440,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3649,(R (R Z7691 u94 94) u104 104),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z986 4),(R (R Z5492 u62 62) u126 126),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1881 53),Z6502,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2668,(R Z7097 u94 94),Z2668,Z2668⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z3863,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨(R u96 Z1223 96),(R Z5782 u106 106),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2145,(R Z6738 u94 94),Z2145,Z2145⟩,⟨(R u53 Z2817 53),Z7216,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z564 4),Z4656,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1385,(R Z6006 u104 104),Z1385,Z1385⟩,⟨Z2318,(R Z6844 u94 94),Z2318,Z2318⟩,⟨(R u57 Z3014 57),Z7339,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z722 15),(R (R (R Z5233 u62 62) u87 87) u126 126),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z6254 u94 94),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2465,Z6973,Z2465,Z2465⟩,⟨Z3455,(R Z7477 u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3718,(R Z7733 u94 94),(R u4 Z158 4)⟩,⟨(R u53 Z1032 53),(R (R Z5557 u62 62) u126 126),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1939,(R Z6556 u94 94),Z1939,Z1939⟩,⟨(R Z2713 u124 124),Z7123,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u68 Z372 68),Z4175,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1274 121),Z5813,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2210,Z6759,Z2210,Z2210⟩,⟨Z2898,(R Z7242 u104 104),Z2898,Z2898⟩⟩,⟨⟨(R u14 Z609 14),Z4719,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R Z1420 u32 32),Z6094,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2348,Z6884,Z2348,Z2348⟩,⟨Z3076,(R Z7360 u94 94),Z3076,Z3076⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R (R Z5310 u62 62) u87 87) u124 124) u126 126),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1729,Z6294,Z1729,Z1729⟩,⟨(R Z2503 u128 128),Z7004,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3527,(R Z7522 u94 94),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3763,(R Z7761 u94 94),(R u68 Z174 68)⟩,⟨Z1103,(R (R Z5669 u106 106) u124 124),Z1103,Z1103⟩,⟨(R Z1974 u104 104),Z6618,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u117 Z2737 117),(R Z7158 u104 104),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z440,Z4334,Z440,Z440⟩,⟨Z1322,(R (R Z5848 u62 62) u126 126),Z1322,Z1322⟩,⟨Z2232,Z6782,Z2232,Z2232⟩,⟨(R u121 Z2931 121),(R Z7279 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u14 Z660 14),(R (R Z5100 u62 62) u126 126),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1485,Z6150,Z1485,Z1485⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),(R Z6907 u94 94),(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩,⟨(R Z3260 u128 128),Z7393,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z899,(R (R Z5395 u62 62) u126 126),Z899,Z899⟩,⟨Z1789,Z6350,Z1789,Z1789⟩,⟨Z2584,(R Z7047 u104 104),Z2584,Z2584⟩,⟨Z3569,(R (R Z7591 u94 94) u104 104),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3613,(R Z7649 u94 94),(R u65 Z31 65)⟩,⟨(R Z964 u87 87),Z5447,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u4 Z1837 4),Z6442,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2647,(R Z7076 u104 104),Z2647,Z2647⟩⟩,⟨⟨(R u14 Z248 14),Z3828,Z7843,(R u14 Z248 14)⟩,⟨Z1154,(R (R (R Z5766 u62 62) u106 106) u126 126),Z1154,Z1154⟩,⟨Z2083,Z6716,Z2083,Z2083⟩,⟨(R u53 Z2760 53),Z7190,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z543,Z4600,Z543,Z543⟩,⟨Z1368,Z5958,Z1368,Z1368⟩,⟨Z2268,Z6826,Z2268,Z2268⟩,⟨(R u57 Z2955 57),(R Z7310 u94 94),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z5192 u62 62) u126 126),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1571,Z6220,Z1571,Z1571⟩,⟨Z2439,Z6935,Z2439,Z2439⟩,⟨Z3359,(R Z7446 u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3689,(R Z7695 u94 94),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z999 68),(R Z5500 u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1905 117),(R Z6533 u94 94),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2677,Z7103,Z2677,Z2677⟩⟩,⟨⟨(R u4 Z340 4),Z3880,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1231 u87 87),(R (R (R (R Z5786 u62 62) u106 106) u124 124) u126 126),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2154,Z6743,Z2154,Z2154⟩,⟨(R u117 Z2834 117),Z7222,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z580 68),Z4680,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1389,Z6022,Z1389,Z1389⟩,⟨Z2322,Z6852,Z2322,Z2322⟩,⟨(R u121 Z3038 121),(R Z7347 u104 104),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u15 Z728 15),(R Z5278 u87 87),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R u96 Z1657 96) u128 128),Z6262,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2469,Z6980,Z2469,Z2469⟩,⟨Z3465,Z7484,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3725,(R Z7737 u94 94),(R u68 Z162 68)⟩,⟨(R u117 Z1059 117),(R (R Z5564 u62 62) u126 126),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1949,(R Z6562 u94 94),Z1949,Z1949⟩,⟨(R Z2717 u124 124),(R Z7129 u94 94),(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4183 u62 62) u126 126),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),Z5822,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2216,Z6766,Z2216,Z2216⟩,⟨(R (R Z2909 u104 104) u128 128),(R Z7250 u94 94),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R (R Z4724 u62 62) u124 124) u126 126),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 Z1425 96),Z6114,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2353,(R Z6891 u94 94),Z2353,Z2353⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7367,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z864,Z5320,Z864,Z864⟩,⟨Z1738,(R Z6310 u94 94),Z1738,Z1738⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7024 u104 104),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3536,(R Z7528 u94 94),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3780,Z7771,(R u1 Z186 1)⟩,⟨Z1115,(R (R Z5691 u62 62) u126 126),Z1115,Z1115⟩,⟨(R u103 Z2016 103),Z6638,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u117 Z2741 117),Z7163,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z487 u78 78),Z4368,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1334,Z5856,Z1334,Z1334⟩,⟨Z2236,(R Z6787 u104 104),Z2236,Z2236⟩,⟨(R u121 Z2935 121),Z7284,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u14 Z664 14),(R (R Z5113 u62 62) u126 126),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R Z1497 u94 94),Z6170,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2404,Z6913,Z2404,Z2404⟩,⟨(R u64 Z3270 64),Z7402,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z908,Z5404,Z908,Z908⟩,⟨(R u103 Z1796 103),(R Z6362 u94 94),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2599,Z7056,Z2599,Z2599⟩,⟨Z3577,(R Z7599 u104 104),Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3585,Z7623,(R u1 Z18 1)⟩,⟨Z916,(R (R Z5410 u62 62) u126 126),Z916,Z916⟩,⟨(R u103 Z1808 103),Z6394,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2607,Z7063,Z2607,Z2607⟩⟩,⟨⟨(R u65 Z212 65),Z3789,Z7789,(R u65 Z212 65)⟩,⟨Z1125,(R Z5699 u124 124),Z1125,Z1125⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z6662 u104 104),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u117 Z2747 117),Z7173,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z493,Z4499,Z493,Z493⟩,⟨(R Z1339 u94 94),(R (R Z5862 u62 62) u126 126),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2241,(R Z6796 u94 94),Z2241,Z2241⟩,⟨(R u121 Z2940 121),Z7295,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u14 Z669 14),Z5158,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u14 Z1508 14),Z6186,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2413,Z6920,Z2413,Z2413⟩,⟨Z3319,Z7425,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3637,(R Z7675 u104 104),(R u4 (R u1 Z37 1) 4)⟩,⟨Z970,(R (R (R Z5471 u62 62) u106 106) u126 126),Z970,Z970⟩,⟨(R u68 Z1859 68),Z6462,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2660,(R Z7085 u94 94),Z2660,Z2660⟩⟩,⟨⟨(R Z275 u78 78),Z3839,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R Z1203 u32 32),(R Z5773 u106 106),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 Z2095 57),Z6727,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2785 117),Z7198,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4612 u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1374,Z5978,Z1374,Z1374⟩,⟨(R (R Z2291 u106 106) u124 124),Z6834,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u57 Z3000 57),Z7323,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u15 Z715 15),(R Z5208 u87 87),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u96 Z1586 96),Z6234,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u64 Z2457 64),Z6943,(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3417,(R Z7451 u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3696,Z7707,(R u4 Z149 4)⟩,⟨(R u68 Z1010 68),(R Z5507 u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1914 117),(R Z6541 u94 94),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2691,Z7114,Z2691,Z2691⟩⟩,⟨⟨(R u4 Z351 4),Z3885,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 Z1250 57),(R (R Z5794 u62 62) u126 126),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2161,Z6749,Z2161,Z2161⟩,⟨Z2859,Z7229,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4702 u62 62) u126 126),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1394,Z6050,Z1394,Z1394⟩,⟨Z2334,(R Z6869 u104 104),Z2334,Z2334⟩,⟨(R u64 Z3058 64),(R Z7353 u94 94),(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),(R Z5297 u87 87),(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,⟨(R u65 Z1694 65),Z6277,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u64 Z2474 64),(R Z6992 u94 94),(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3493,Z7508,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3733,(R Z7749 u94 94),(R u68 Z167 68)⟩,⟨Z1087,(R (R Z5575 u62 62) u126 126),Z1087,Z1087⟩,⟨Z1967,Z6585,Z1967,Z1967⟩,⟨(R u53 Z2726 53),(R Z7135 u94 94),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4246 u62 62) u87 87) u126 126),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1305,(R (R (R Z5835 u62 62) u124 124) u126 126),Z1305,Z1305⟩,⟨Z2222,(R Z6773 u104 104),Z2222,Z2222⟩,⟨(R u57 Z2920 57),(R Z7259 u104 104),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u14 Z653 14),(R (R Z4732 u62 62) u126 126),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1447,Z6126,Z1447,Z1447⟩,⟨(R u14 Z2363 14),Z6897,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨(R u64 Z3221 64),(R Z7384 u104 104),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z887,(R (R Z5338 u62 62) u126 126),Z887,Z887⟩,⟨Z1761,(R Z6326 u104 104),Z1761,Z1761⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7037,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3546,(R Z7568 u94 94),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3591,Z7640,(R u65 Z23 65)⟩,⟨Z938,Z5414,Z938,Z938⟩,⟨(R u4 Z1825 4),(R Z6410 u94 94),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2611,Z7068,Z2611,Z2611⟩⟩,⟨⟨(R u65 Z219 65),Z3799,Z7812,(R u65 Z219 65)⟩,⟨Z1134,(R (R (R Z5705 u62 62) u124 124) u126 126),Z1134,Z1134⟩,⟨(R (R u103 Z2028 103) u104 104),Z6678,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u117 Z2751 117),(R Z7178 u94 94),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z517,(R Z4561 u106 106),Z517,Z517⟩,⟨Z1347,(R Z5867 u124 124),Z1347,Z1347⟩,⟨Z2248,(R Z6808 u94 94),Z2248,Z2248⟩,⟨(R u121 Z2944 121),Z7299,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u14 Z675 14),(R (R Z5181 u62 62) u126 126),(R u14 Z675 14),(R u14 Z675 14)⟩,⟨Z1564,Z6202,Z1564,Z1564⟩,⟨Z2428,(R Z6926 u104 104),Z2428,Z2428⟩,⟨Z3339,Z7432,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3644,Z7685,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z980 4),(R (R Z5479 u62 62) u126 126),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1871,(R Z6493 u94 94),Z1871,Z1871⟩,⟨Z2665,Z7091,Z2665,Z2665⟩⟩,⟨⟨(R Z280 u78 78),Z3859,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u96 Z1219 96),(R Z5779 u106 106),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u121 Z2126 121),Z6733,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2807 53),(R Z7205 u94 94),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4642 u62 62) u126 126),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1379,(R Z5990 u94 94),Z1379,Z1379⟩,⟨Z2295,(R Z6840 u94 94),Z2295,Z2295⟩,⟨(R u57 Z3010 57),(R Z7333 u94 94),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u15 Z719 15),(R (R (R Z5220 u62 62) u87 87) u126 126),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u96 Z1638 96),Z6250,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u64 Z2462 64),Z6960,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3427,(R Z7474 u104 104),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3712,Z7724,(R u4 Z155 4)⟩,⟨(R u68 Z1016 68),(R Z5544 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1931,(R Z6550 u94 94),Z1931,Z1931⟩,⟨Z2699,Z7119,Z2699,Z2699⟩⟩,⟨⟨(R u68 Z365 68),Z3890,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1268 121),(R (R Z5805 u62 62) u126 126),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2196,(R Z6754 u94 94),Z2196,Z2196⟩,⟨(R u64 Z2879 64),Z7236,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),(R (R Z4714 u62 62) u126 126),(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨(R Z1415 u32 32),(R Z6078 u104 104),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2345,Z6875,Z2345,Z2345⟩,⟨(R u64 Z3070 64),(R Z7357 u94 94),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z5307 u87 87) u124 124),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1712,Z6284,Z1712,Z1712⟩,⟨Z2493,(R Z6998 u94 94),Z2493,Z2493⟩,⟨Z3500,(R Z7516 u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3739,(R (R Z7757 u94 94) u104 104),(R u68 Z171 68)⟩,⟨Z1098,(R (R (R Z5584 u62 62) u124 124) u126 126),Z1098,Z1098⟩,⟨(R Z1971 u104 104),(R Z6606 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u53 Z2732 53),Z7142,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4306 u62 62) u126 126),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1314,(R (R Z5841 u62 62) u126 126),Z1314,Z1314⟩,⟨Z2226,Z6777,Z2226,Z2226⟩,⟨(R u57 Z2928 57),Z7263,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u14 Z657 14),Z5084,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1471,Z6138,Z1471,Z1471⟩,⟨(R (R Z2396 u78 78) u106 106),Z6904,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3257,Z7389,Z3257,Z3257⟩⟩,⟨⟨Z894,(R Z5381 u106 106),Z894,Z894⟩,⟨Z1765,Z6338,Z1765,Z1765⟩,⟨Z2576,Z7042,Z2576,Z2576⟩,⟨Z3563,(R Z7582 u104 104),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3596,(R (R Z7646 u94 94) u104 104),(R u65 Z28 65)⟩,⟨Z945,Z5424,Z945,Z945⟩,⟨(R u4 Z1833 4),(R Z6426 u104 104),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2635,(R Z7072 u94 94),Z2635,Z2635⟩⟩,⟨⟨(R u14 Z237 14),Z3805,(R Z7837 u104 104),(R u14 Z237 14)⟩,⟨Z1151,(R Z5757 u106 106),Z1151,Z1151⟩,⟨(R Z2053 u39 39),Z6713,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u53 Z2756 53),Z7184,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z535,(R (R (R Z4582 u62 62) u106 106) u126 126),Z535,Z535⟩,⟨Z1364,(R (R (R Z5872 u62 62) u124 124) u126 126),Z1364,Z1364⟩,⟨Z2264,Z6820,Z2264,Z2264⟩,⟨(R u57 Z2949 57),Z7303,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u15 Z707 15),Z5189,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1568,Z6214,Z1568,Z1568⟩,⟨Z2433,Z6930,Z2433,Z2433⟩,⟨Z3353,Z7441,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3651,(R Z7692 u94 94),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z987 4),Z5493,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1891 53),(R Z6510 u104 104),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2669,Z7098,Z2669,Z2669⟩⟩,⟨⟨Z334,Z3866,Z334,Z334⟩,⟨Z1224,(R (R Z5783 u106 106) u124 124),Z1224,Z1224⟩,⟨Z2147,Z6739,Z2147,Z2147⟩,⟨(R u53 Z2819 53),(R Z7217 u94 94),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4666 u62 62) u126 126),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1386,Z6010,Z1386,Z1386⟩,⟨Z2319,(R Z6845 u94 94),Z2319,Z2319⟩,⟨(R u57 Z3015 57),Z7340,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z723 15),(R Z5234 u87 87),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z6256 u94 94),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R u64 Z2466 64),(R Z6976 u104 104),(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3456,Z7479,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3719,(R Z7734 u94 94),(R u68 Z159 68)⟩,⟨(R u53 Z1038 53),Z5559,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1942,(R Z6557 u94 94),Z1942,Z1942⟩,⟨(R Z2714 u124 124),Z7124,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4179 u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1276 121),(R (R (R Z5814 u62 62) u124 124) u126 126),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2212,Z6760,Z2212,Z2212⟩,⟨(R (R Z2906 u104 104) u128 128),Z7244,(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩⟩,⟨⟨(R u15 Z615 15),(R (R (R Z4721 u62 62) u124 124) u126 126),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u96 Z1421 96),Z6102,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2349,Z6885,Z2349,Z2349⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7364 u104 104),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5311 u87 87) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1734,Z6298,Z1734,Z1734⟩,⟨(R (R Z2504 u104 104) u128 128),Z7005,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3530,(R (R Z7525 u94 94) u104 104),Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z175,Z3775,(R Z7763 u94 94),Z175⟩,⟨Z1105,(R (R (R Z5670 u62 62) u106 106) u126 126),Z1105,Z1105⟩,⟨Z1975,Z6622,Z1975,Z1975⟩,⟨(R u117 Z2738 117),(R Z7159 u104 104),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u14 Z453 14),Z4352,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1328,(R (R (R Z5850 u62 62) u124 124) u126 126),Z1328,Z1328⟩,⟨Z2233,(R Z6783 u94 94),Z2233,Z2233⟩,⟨(R u121 Z2932 121),(R Z7280 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u14 Z661 14),Z5101,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1487,Z6154,Z1487,Z1487⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),Z6908,(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,⟨(R Z3261 u128 128),Z7395,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z901,(R (R Z5401 u62 62) u126 126),Z901,Z901⟩,⟨(R Z1790 u39 39),Z6354,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2585,Z7049,Z2585,Z2585⟩,⟨Z3572,(R Z7593 u94 94),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3620,(R Z7650 u94 94),(R u65 Z32 65)⟩,⟨(R Z966 u87 87),Z5449,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u4 Z1838 4),Z6450,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2648,Z7077,Z2648,Z2648⟩⟩,⟨⟨Z251,Z3830,Z7844,Z251⟩,⟨Z1155,(R Z5768 u106 106),Z1155,Z1155⟩,⟨(R u57 Z2086 57),Z6718,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2763 53),Z7191,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z544 u79 79),Z4604,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1369,Z5962,Z1369,Z1369⟩,⟨Z2273,Z6827,Z2273,Z2273⟩,⟨(R u57 Z2956 57),Z7317,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u15 Z711 15),(R Z5193 u87 87),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u15 Z1572 15),Z6221,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u103 Z2441 103),(R Z6936 u94 94),(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3373,(R (R Z7447 u94 94) u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3690,(R Z7699 u104 104),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1002 68),(R (R Z5501 u62 62) u126 126),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1907 117),(R Z6534 u94 94),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2680,(R Z7108 u94 94),Z2680,Z2680⟩⟩,⟨⟨(R u4 Z341 4),Z3881,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1235,(R (R Z5787 u106 106) u124 124),Z1235,Z1235⟩,⟨Z2157,Z6744,Z2157,Z2157⟩,⟨(R u117 (R u103 Z2835 103) 117),Z7223,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4686 u62 62) u126 126),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1390,Z6034,Z1390,Z1390⟩,⟨Z2323,Z6853,Z2323,Z2323⟩,⟨(R u121 Z3039 121),Z7348,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z729 15),(R Z5281 u87 87),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z6270 u104 104),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R u64 Z2470 64),(R Z6982 u94 94),(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3467,Z7486,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3726,(R Z7738 u94 94),(R u68 Z163 68)⟩,⟨(R u117 Z1067 117),Z5565,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1950,Z6570,Z1950,Z1950⟩,⟨(R Z2718 u124 124),(R (R Z7131 u94 94) u104 104),(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4184 u62 62) u126 126),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1288,(R (R Z5826 u62 62) u126 126),Z1288,Z1288⟩,⟨Z2217,Z6767,Z2217,Z2217⟩,⟨(R (R Z2910 u104 104) u128 128),(R (R Z7251 u94 94) u104 104),(R (R Z2910 u104 104) u128 128),(R (R Z2910 u104 104) u128 128)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4727 u124 124),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u96 Z1426 96),Z6118,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u14 Z2355 14),Z6892,(R u14 Z2355 14),(R u14 Z2355 14)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7368,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z871,(R Z5324 u124 124),Z871,Z871⟩,⟨Z1741,(R Z6312 u94 94),Z1741,Z1741⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7025 u104 104),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3538,(R Z7529 u94 94),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3782,Z7772,(R u65 Z202 65)⟩,⟨Z1118,Z5693,Z1118,Z1118⟩,⟨(R u103 Z2020 103),Z6642,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u117 Z2742 117),Z7164,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4407,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R Z1335 u94 94),(R (R Z5858 u62 62) u126 126),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2237,Z6788,Z2237,Z2237⟩,⟨(R u121 Z2936 121),Z7287,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u14 Z665 14),Z5114,(R u14 Z665 14),(R u14 Z665 14)⟩,⟨(R Z1498 u94 94),Z6172,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u15 Z2405 15),Z6914,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R u64 Z3272 64),Z7412,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z911,(R Z5405 u124 124),Z911,Z911⟩,⟨Z1799,Z6366,Z1799,Z1799⟩,⟨Z2600,Z7057,Z2600,Z2600⟩,⟨Z3579,Z7600,Z3579,Z3579⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35763 ok35763)
