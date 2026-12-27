import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s25090 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 15033475168) (lf 90117) (lf 90117)) (node (lf 130304007577741) (lf 140752723230734) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232641372183) (lf 1044943972181000212) (lf 52232641372183) (lf 52232641372183)) (lf 140753999036600)) (node (node (lf 13758734477) (lf 1035951068523839584) (lf 13758734477) (lf 13758734477)) (node (lf 33538661720085) (lf 124806918438968) (lf 33538661720085) (lf 33538661720085)) (node (lf 6510338081) (lf 7305658338692754096160) (lf 6510338081) (lf 6510338081)) (lf 3326229)) (node (node (lf 1319063) (lf 9371909858729212428340) (lf 1319063) (lf 1319063)) (node (lf 69823216705583) (lf 6125039685380314759180) (lf 69823216705583) (lf 69823216705583)) (node (lf 16175145189) (lf 8560118003799113007142) (lf 16175145189) (lf 16175145189)) (lf 3260753)) (node (node (lf 88858040197222780681601030) (lf 15033172058) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663171) (lf 1153018271159943182) (lf 1663171) (lf 1663171)) (node (lf 1958063) (lf 140750776565830) (lf 1958063) (lf 1958063)) (lf 11543814188))) (node (node (node (lf 106663500628100) (lf 16912539772) (lf 106663500628100) (lf 106663500628100)) (node (lf 91277957943850287122169894) (lf 1022420479572934678) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1777753) (lf 720658409120333846) (lf 1777753) (lf 1777753)) (lf 140754468946108)) (node (node (lf 3288473613) (lf 117659287601196) (lf 3288473613) (lf 3288473613)) (node (lf 34638307581975) (lf 140750105829436) (lf 34638307581975) (lf 34638307581975)) (node (lf 1859683) (lf 846764696245076000) (lf 1859683) (lf 1859683)) (lf 3162407)) (node (node (lf 12819030159) (lf 125356540198966) (lf 12819030159) (lf 12819030159)) (node (lf 55531042086981) (lf 8560081960708442816524) (lf 55531042086981) (lf 55531042086981)) (node (lf 1941707) (lf 8560172052492199690288) (lf 1941707) (lf 1941707)) (lf 3424613)) (node (node (lf 8486322024707295297670) (lf 138553901154406) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129756131049612) (lf 792716001010696212) (lf 129756131049612) (lf 129756131049612)) (lf 958515) (lf 1035923580867362862))) (node (node (node (lf 1630343) (lf 1135019265344110668) (lf 1630343) (lf 1630343)) (node (lf 8781505959783715618958) (lf 846766896543399972) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15101272265) (lf 1153018271696814102) (lf 15101272265) (lf 15101272265)) (lf 141304359002353)) (node (node (lf 83418980840614172431630340) (lf 1080959575597203502) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9076653869361651826838) (lf 140754334302278) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 130307766132933) (lf 8191327234213792120864) (lf 130307766132933) (lf 130307766132933)) (lf 3375413)) (node (node (lf 2617548835) (lf 15033172026) (lf 2617548835) (lf 2617548835)) (node (lf 12027664485213765386246) (lf 1153043559793541132) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 8389501029) (lf 855785089639366712) (lf 8389501029) (lf 8389501029)) (lf 3539307)) (node (node (lf 11879653541) (lf 9372081008709192351820) (lf 11879653541) (lf 11879653541)) (node (lf 62128917192777) (lf 140748226035732) (lf 62128917192777) (lf 62128917192777)) (lf 1126035161941164210) (lf 918834388602028086))) (node (node (node (lf 1646725) (lf 1026938371710943318) (lf 1646725) (lf 1646725)) (node (lf 1080961229026328744) (lf 124805710479398) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 69825498701915) (lf 140747555340310) (lf 69825498701915) (lf 69825498701915)) (lf 3326217)) (node (node (lf 3825410069) (lf 9297978767246163886132) (lf 3825410069) (lf 3825410069)) (node (lf 11585104751533025091626) (lf 1152999579327774732) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 9076843046387410583718) (lf 8560136017098110894116) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3506491)) (node (node (lf 99517145063587) (lf 138552156323916) (lf 99517145063587) (lf 99517145063587)) (node (lf 5436416069) (lf 6125039686479826386958) (lf 5436416069) (lf 5436416069)) (node (lf 9298240007367613317292) (lf 140750105477180) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3375485)) (node (node (lf 1417261) (lf 9371981940512506298464) (lf 1417261) (lf 1417261)) (node (lf 46734814781461) (lf 140749299908628) (lf 46734814781461) (lf 46734814781461)) (lf 2023607) (lf 123154228576314)))) (node (node (node (node (lf 286727) (lf 15301910628) (lf 286727) (lf 286727)) (node (lf 8707709976289488486564) (lf 124805710135316) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 122610110882003) (lf 17180524564) (lf 122610110882003) (lf 122610110882003)) (lf 2056315)) (node (node (lf 9961448974183116652550) (lf 1144037459580928096) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 101716973740197) (lf 855787289937690684) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510288977) (lf 6936768493214165762080) (lf 6510288977) (lf 6510288977)) (lf 3277079)) (node (node (lf 10805764239) (lf 9298167918430513791028) (lf 10805764239) (lf 10805764239)) (node (lf 17114325175) (lf 720652911562194956) (lf 17114325175) (lf 17114325175)) (node (lf 8855486620552901755048) (lf 1153025969352065062) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3178841)) (node (node (lf 100616656707747) (lf 16912449626) (lf 100616656707747) (lf 100616656707747)) (node (lf 42336231399437) (lf 1153024868229808142) (lf 42336231399437) (lf 42336231399437)) (node (lf 13577312605488510992432) (lf 1044957166320730192) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 963864887183458348))) (node (node (node (lf 565253) (lf 17046757502) (lf 565253) (lf 565253)) (node (lf 97318524510351) (lf 140754333909014) (lf 97318524510351) (lf 97318524510351)) (node (lf 12691792317210438467608) (lf 6789140491931134230550) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 14093884496544902529118)) (node (node (lf 5436219409) (lf 126455380754476) (lf 5436219409) (lf 5436219409)) (node (lf 105015777091763) (lf 140750239850558) (lf 105015777091763) (lf 105015777091763)) (node (lf 811043) (lf 855771895499833376) (lf 811043) (lf 811043)) (lf 3326247)) (node (node (lf 1318945) (lf 139650191573046) (lf 1318945) (lf 1318945)) (node (lf 117111478853827) (lf 1153022669072302092) (lf 117111478853827) (lf 117111478853827)) (node (lf 1958091) (lf 972874282441506864) (lf 1958091) (lf 1958091)) (lf 3359079)) (node (node (lf 3825541159) (lf 139654889193596) (lf 3825541159) (lf 3825541159)) (node (lf 13624729743) (lf 972859988789870612) (lf 13624729743) (lf 13624729743)) (lf 679987) (lf 954862085975212084))) (node (node (node (lf 598033) (lf 116557292978260) (lf 598033) (lf 598033)) (node (lf 62125695672361) (lf 1022425978070679588) (lf 62125695672361) (lf 62125695672361)) (node (lf 6510305365) (lf 846759198686937110) (lf 6510305365) (lf 6510305365)) (lf 17249050849)) (node (node (lf 10256777027746147745798) (lf 11677679662) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 11511025036863824265240) (lf 17181728848) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1062977070778040484) (lf 7010510435711887654948) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3424567)) (node (node (lf 11476983971) (lf 16912449594) (lf 11476983971) (lf 11476983971)) (node (lf 12027736550504384708614) (lf 738668406630416398) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8389500973) (lf 8560172056890246201400) (lf 8389500973) (lf 8389500973)) (lf 3441009)) (node (node (lf 15637815465) (lf 8855446078252865290324) (lf 15637815465) (lf 15637815465)) (node (lf 12396716473473078722576) (lf 882795691481792532) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 7852564565) (lf 1008906381149601846))) (node (node (node (lf 1384601) (lf 123154362794074) (lf 1384601) (lf 1384601)) (node (lf 1466419) (lf 140754334040102) (lf 1466419) (lf 1466419)) (node (lf 15101321431) (lf 1153049058022850582) (lf 15101321431) (lf 15101321431)) (lf 3293453)) (node (node (lf 5973155865) (lf 117659824472116) (lf 5973155865) (lf 5973155865)) (node (lf 33539064504365) (lf 882782497342128140) (lf 33539064504365) (lf 33539064504365)) (node (lf 57731273498697) (lf 8560172045895129923620) (lf 57731273498697) (lf 57731273498697)) (lf 3195205)) (node (node (lf 125906229436579) (lf 123159530176596) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047094345) (lf 720654011073822734) (lf 7047094345) (lf 7047094345)) (node (lf 8523735143) (lf 1153043563014766652) (lf 8523735143) (lf 8523735143)) (lf 3473789)) (node (node (lf 33538124849165) (lf 138001326563388) (lf 33538124849165) (lf 33538124849165)) (node (lf 5704818709) (lf 1044936275599491092) (lf 5704818709) (lf 5704818709)) (lf 16577781975) (lf 13690830855)))) (node (node (node (node (lf 548875) (lf 15435874311) (lf 548875) (lf 548875)) (node (lf 8707709976289488437388) (lf 124807186710548) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 118211661586583) (lf 6051252714582900473878) (lf 118211661586583) (lf 118211661586583)) (lf 1007675)) (node (node (lf 11745239183) (lf 1080990363332509798) (lf 11745239183) (lf 11745239183)) (node (lf 103366442524850) (lf 891816086956720188) (lf 103366442524850) (lf 103366442524850)) (node (lf 141302345490649) (lf 7969786161343779700768) (lf 141302345490649) (lf 141302345490649)) (lf 3244321)) (node (node (lf 14966595727) (lf 12214288438) (lf 14966595727) (lf 14966595727)) (node (lf 4765294659) (lf 738667310071709708) (lf 4765294659) (lf 4765294659)) (node (lf 909387) (lf 7231952435987167510576) (lf 909387) (lf 909387)) (lf 3342681)) (node (node (lf 100617059360931) (lf 131956428636256) (lf 100617059360931) (lf 100617059360931)) (node (lf 5436448781) (lf 1044913185855504398) (lf 5436448781) (lf 5436448781)) (lf 141303419347121) (lf 1080958477495304236))) (node (node (node (lf 1105927) (lf 112159246467148) (lf 1105927) (lf 1105927)) (node (lf 105015240155279) (lf 1022424878290599968) (lf 105015240155279) (lf 105015240155279)) (node (lf 119311441764505) (lf 747680006884605974) (lf 119311441764505) (lf 119311441764505)) (lf 115457101795695841518534718)) (node (node (lf 10805715085) (lf 918828888023990316) (lf 10805715085) (lf 10805715085)) (node (lf 101717107859607) (lf 1022435875822960708) (lf 101717107859607) (lf 101717107859607)) (node (lf 1859747) (lf 882793493264105504) (lf 1859747) (lf 1859747)) (lf 3522861)) (node (node (lf 158336117121040) (lf 9371954895824997842998) (lf 158336117121040) (lf 158336117121040)) (node (lf 117111747322053) (lf 882782498147827724) (lf 117111747322053) (lf 117111747322053)) (node (lf 2056395) (lf 8191327243009885143088) (lf 2056395) (lf 2056395)) (lf 3178857)) (node (node (lf 7046766629) (lf 8855392030659290234956) (lf 7046766629) (lf 7046766629)) (node (lf 130855441318030) (lf 747685501624123412) (lf 130855441318030) (lf 130855441318030)) (lf 2023635) (lf 1008905279020367879))) (node (node (node (lf 1106053) (lf 1035944471454072916) (lf 1106053) (lf 1106053)) (node (lf 97318524526761) (lf 140752723410980) (lf 97318524526761) (lf 97318524526761)) (node (lf 8389353557) (lf 1153025968278323222) (lf 8389353557) (lf 8389353557)) (lf 3416479)) (node (node (lf 14429905047) (lf 138550143057966) (lf 14429905047) (lf 14429905047)) (node (lf 12416639157) (lf 140754334449752) (lf 12416639157) (lf 12416639157)) (node (lf 57731273252903) (lf 792723699739787300) (lf 57731273252903) (lf 57731273252903)) (lf 3227961)) (node (node (lf 1351717) (lf 1144037459110920250) (lf 1351717) (lf 1351717)) (node (lf 15503777987) (lf 1044913185855012878) (lf 15503777987) (lf 15503777987)) (node (lf 16175177933) (lf 855787288662622268) (lf 16175177933) (lf 16175177933)) (lf 3391859)) (node (node (lf 3154485291) (lf 1135024762163773526) (lf 3154485291) (lf 3154485291)) (node (lf 6107603027) (lf 855775192826560532) (lf 6107603027) (lf 6107603027)) (lf 8523800663) (lf 1080963975187660854))) (node (node (node (lf 1006739467) (lf 126452897726554) (lf 1006739467) (lf 1006739467)) (node (lf 12282405043) (lf 124806381568048) (lf 12282405043) (lf 12282405043)) (node (lf 17114603743) (lf 7231862355198526914592) (lf 17114603743) (lf 17114603743)) (lf 3244303)) (node (node (lf 12416458905) (lf 126455917625396) (lf 12416458905) (lf 12416458905)) (node (lf 12685058221) (lf 5903633720499123699724) (lf 12685058221) (lf 12685058221)) (node (lf 62129454227497) (lf 1044925280483409956) (lf 62129454227497) (lf 62129454227497)) (lf 3342661)) (node (node (lf 125906229502117) (lf 138552693194836) (lf 125906229502117) (lf 125906229502117)) (node (lf 15638012103) (lf 1153011674090078222) (lf 15638012103) (lf 15638012103)) (node (lf 17114734831) (lf 140750239694910) (lf 17114734831) (lf 17114734831)) (lf 3441023)) (node (node (lf 103915728511147) (lf 1022424876948422668) (lf 103915728511147) (lf 103915728511147)) (node (lf 118761551708356) (lf 1044938474622779412) (lf 118761551708356) (lf 118761551708356)) (lf 16577798361) (lf 14228185172)))) (node (node (node (node (lf 1597573) (lf 16107233392) (lf 1597573) (lf 1597573)) (node (lf 26941189316623) (lf 127558583386132) (lf 26941189316623) (lf 26941189316623)) (node (lf 9076798002144061571222) (lf 6936696430122569564182) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 14020088513050675347516)) (node (node (lf 2214731791) (lf 100067101294636) (lf 2214731791) (lf 2214731791)) (node (lf 1499191) (lf 999902478013808700) (lf 1499191) (lf 1499191)) (node (lf 123709958062240) (lf 6936804522011184791584) (lf 123709958062240) (lf 123709958062240)) (lf 3195173)) (node (node (lf 1826967) (lf 116560447045686) (lf 1826967) (lf 1826967)) (node (lf 14161600707) (lf 7010555458514021908492) (lf 14161600707) (lf 14161600707)) (node (lf 109412288176133264657432618) (lf 846773492338098224) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3318163)) (node (node (lf 6715398561535624495238) (lf 131956697071716) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 130305886822541) (lf 1153049057485979662) (lf 130305886822541) (lf 130305886822541)) (lf 1085498367919587504) (lf 11677319175))) (node (node (node (lf 581639) (lf 1035940073407561804) (lf 581639) (lf 581639)) (node (lf 7010555477762724118670) (lf 140752723378208) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15101272277) (lf 7231916392896497319958) (lf 15101272277) (lf 15101272277)) (lf 9445881521099734106302)) (node (node (lf 1543675923) (lf 100067235512366) (lf 1543675923) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 124807857963078) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 107598678076773038304280644) (lf 972865486348484640) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3244337)) (node (node (lf 1319057) (lf 13690830906) (lf 1319057) (lf 1319057)) (node (lf 8412670170696942895236) (lf 999876089399083020) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7584194661) (lf 7010609525898806263864) (lf 7584194661) (lf 7584194661)) (lf 3342697)) (node (node (lf 11342766245) (lf 1135019264605634636) (lf 11342766245) (lf 11342766245)) (node (lf 62127843418185) (lf 882793492458504212) (lf 62127843418185) (lf 62127843418185)) (lf 2056371) (lf 12214255621))) (node (node (node (lf 1646727) (lf 1135023663390621780) (lf 1646727) (lf 1646727)) (node (lf 132503030849681) (lf 1022421580158320678) (lf 132503030849681) (lf 132503030849681)) (node (lf 8389402701) (lf 891795194960723990) (lf 8389402701) (lf 8389402701)) (lf 3211529)) (node (node (lf 2214797335) (lf 9371954891426951331886) (lf 2214797335) (lf 2214797335)) (node (lf 12416622745) (lf 639588114242846732) (lf 12416622745) (lf 12416622745)) (node (lf 131407277777063) (lf 828752496758816804) (lf 131407277777063) (lf 131407277777063)) (lf 3359035)) (node (node (lf 88255274414891845003001860) (lf 123158993305676) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4899528773) (lf 6493929531958414721038) (lf 4899528773) (lf 4899528773)) (node (lf 15906676909) (lf 1153030368875036732) (lf 15906676909) (lf 15906676909)) (lf 3252619)) (node (node (lf 11745468587) (lf 1144040757645852762) (lf 11745468587) (lf 11745468587)) (node (lf 14430134467) (lf 882802288551657492) (lf 14430134467) (lf 14430134467)) (lf 7986667575) (lf 112159112134714))) (node (node (node (lf 9887797121270128132100) (lf 139646903238746) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1482805) (lf 846777891659677752) (lf 1482805) (lf 1482805)) (node (lf 2089183) (lf 6494001599448057430048) (lf 2089183) (lf 2089183)) (lf 3195157)) (node (node (lf 1548449) (lf 8265060178308352278580) (lf 1548449) (lf 1548449)) (node (lf 138551150149804) (lf 7231799293808627335180) (lf 138551150149804) (lf 138551150149804)) (node (lf 15638257893) (lf 8560081975002093977638) (lf 15638257893) (lf 15638257893)) (lf 3342663)) (node (node (lf 8412526040113556504708) (lf 126458199326806) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663051) (lf 7010555459613533536270) (lf 1663051) (lf 1663051)) (node (lf 1958119) (lf 1044942872669454404) (lf 1958119) (lf 1958119)) (lf 98965106622469)) (node (node (lf 97318390243469) (lf 1022405085873045518) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232775721031) (lf 140750239547412) (lf 52232775721031) (lf 52232775721031)) (lf 17248886969) (lf 1089626))))) (node (node (node (node (node (lf 548869) (lf 15033171975) (lf 548869) (lf 548869)) (node (lf 103915460010125) (lf 140754333843470) (lf 103915460010125) (lf 103915460010125)) (node (lf 103367511432038939215151174) (lf 118753162035220) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 140753998905528)) (node (node (lf 918828891648401540) (lf 1080987064797626464) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 93091568025198314593337380) (lf 1044959920468590648) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332690018385) (lf 747685504442744864) (lf 53332690018385) (lf 53332690018385)) (lf 3162391)) (node (node (lf 1319055) (lf 1008905279020679220) (lf 1319055) (lf 1319055)) (node (lf 69823216672815) (lf 6493974566855176880140) (lf 69823216672815) (lf 69823216672815)) (node (lf 15638241449) (lf 1153024869840420902) (lf 15638241449) (lf 15638241449)) (lf 3342673)) (node (node (lf 88859811084653856798556166) (lf 15301640282) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1679437) (lf 828740402130911246) (lf 1679437) (lf 1679437)) (node (lf 1974385) (lf 999917870841004112) (lf 1974385) (lf 1974385)) (lf 11543830572))) (node (node (node (lf 106501) (lf 17046683653) (lf 106501) (lf 106501)) (node (lf 91277957943850287122169870) (lf 1022424877619511318) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 53332287348821) (lf 8560009908611962896406) (lf 53332287348821) (lf 53332287348821)) (lf 139105000063164)) (node (node (lf 5435957261) (lf 11543461932) (lf 5435957261) (lf 5435957261)) (node (lf 93696104730989123407855654) (lf 140754334220348) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 827491) (lf 7969840204539308245024) (lf 827491) (lf 827491)) (lf 3211559)) (node (node (lf 14966513807) (lf 126456051843126) (lf 14966513807) (lf 14966513807)) (node (lf 97926090784102505085681668) (lf 1153018271025725452) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1941675) (lf 1153029268558086192) (lf 1941675) (lf 1941675)) (lf 3457381)) (node (node (lf 1384489) (lf 139653412798566) (lf 1384489) (lf 1384489)) (node (lf 1062962225558880396) (lf 828744798566531092) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 974947) (lf 12080685108))) (node (node (node (lf 204807) (lf 1144026464464650316) (lf 204807) (lf 204807)) (node (lf 8781505959233624260750) (lf 1022420480512458788) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101272217) (lf 828744800177422358) (lf 15101272217) (lf 15101272217)) (lf 17249067249)) (node (node (lf 10182981059645284720644) (lf 112161863598126) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 9076653868811560468630) (lf 124809065988176) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 130307766132901) (lf 8560262115688654241824) (lf 130307766132901) (lf 130307766132901)) (lf 3424565)) (node (node (lf 11208532131) (lf 15301640250) (lf 11208532131) (lf 11208532131)) (node (lf 12027736542807803314182) (lf 1153049057351761932) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7315693645) (lf 8560145035292481929272) (lf 7315693645) (lf 7315693645)) (lf 3285391)) (node (node (lf 12416524453) (lf 1008922871206723668) (lf 12416524453) (lf 12416524453)) (node (lf 62128917192721) (lf 792723697592205332) (lf 62128917192721) (lf 62128917192721)) (lf 8389566565) (lf 963870384741597238))) (node (node (node (lf 1253521) (lf 1035945570965700694) (lf 1253521) (lf 1253521)) (node (lf 1080961229026328720) (lf 1022435873809694758) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 69825498701911) (lf 8560262110191096102934) (lf 69825498701911) (lf 69825498701911)) (lf 3195149)) (node (node (lf 5972893717) (lf 12080070708) (lf 5972893717) (lf 5972893717)) (node (lf 11585104750433446281258) (lf 720652908340871180) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 9076870067985174806694) (lf 1153024869706203172) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3522875)) (node (node (lf 125905424130211) (lf 139651667968076) (lf 125905424130211) (lf 125905424130211)) (node (lf 5973286981) (lf 6493974567954688507918) (lf 5973286981) (lf 5973286981)) (node (lf 7584211047) (lf 8191327249606954909756) (lf 7584211047) (lf 7584211047)) (lf 3391869)) (node (node (lf 33538393350181) (lf 9298194966416557129828) (lf 33538393350181) (lf 33538393350181)) (node (lf 5973385285) (lf 846777889042399252) (lf 5973385285) (lf 5973385285)) (lf 17114783975) (lf 126452763508794)))) (node (node (node (node (lf 548871) (lf 15301927012) (lf 548871) (lf 548871)) (node (lf 8707655931444491223180) (lf 124806381305876) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 119311441748167) (lf 1044953867785797652) (lf 119311441748167) (lf 119311441748167)) (lf 1024123)) (node (node (lf 1215997189231337478) (lf 1080989263820882020) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 103915996995749) (lf 1130507972691607612) (lf 103915996995749) (lf 103915996995749)) (node (lf 6510288929) (lf 7231916398394055458848) (lf 6510288929) (lf 6510288929)) (lf 3293463)) (node (node (lf 12819112087) (lf 9371954894725486215220) (lf 12819112087) (lf 12819112087)) (node (lf 17114325167) (lf 8560009903114404757516) (lf 17114325167) (lf 17114325167)) (node (lf 909421) (lf 882796791798988838) (lf 909421) (lf 909421)) (lf 3211609)) (node (node (lf 127004935774371) (lf 17046683738) (lf 127004935774371) (lf 127004935774371)) (node (lf 5167996941) (lf 882783597659455502) (lf 5167996941) (lf 5167996941)) (node (lf 13577312605488510795824) (lf 140752387293264) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 94566926204972))) (node (node (node (lf 1155205) (lf 954875280248963148) (lf 1155205) (lf 1155205)) (node (lf 105015240155303) (lf 1022407286104293408) (lf 105015240155303) (lf 105015240155303)) (node (lf 12691792317210304249880) (lf 738672807629848598) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 14093884496544902529086)) (node (node (lf 9731956877) (lf 131952938975276) (lf 9731956877) (lf 9731956877)) (node (lf 101717107957911) (lf 140754334236734) (lf 101717107957911) (lf 101717107957911)) (node (lf 1876195) (lf 7969849211738563002400) (lf 1876195) (lf 1876195)) (lf 3375405)) (node (node (lf 158331889188880) (lf 9298077847537477845046) (lf 158331889188880) (lf 158331889188880)) (node (lf 117111747289283) (lf 1153024868095590412) (lf 117111747289283) (lf 117111747289283)) (node (lf 1958059) (lf 999895880608383024) (lf 1958059) (lf 1958059)) (lf 3408231)) (node (node (lf 7046766631) (lf 954875277229064268) (lf 7046766631) (lf 7046766631)) (node (lf 16040648847) (lf 1044917583901540372) (lf 16040648847) (lf 16040648847)) (lf 111830139851395718072385586) (lf 963869285229969460))) (node (node (node (lf 598041) (lf 1008922873689800788) (lf 598041) (lf 598041)) (node (lf 11215841098488869093392) (lf 124805576261668) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6510305357) (lf 8560136009401529499670) (lf 6510305357) (lf 6510305357)) (lf 17248952545)) (node (node (lf 84023517546404981246148614) (lf 123156980039726) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11511025036863824265240) (lf 17181925456) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1044961022799544484) (lf 6789194542823244169252) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3473719)) (node (node (lf 12013854883) (lf 17046683706) (lf 12013854883) (lf 12013854883)) (node (lf 14430052551) (lf 792711602964168718) (lf 14430052551) (lf 14430052551)) (node (lf 7315497005) (lf 891813886658396216) (lf 7315497005) (lf 7315497005)) (lf 3457393)) (node (node (lf 15637881001) (lf 9298167936022699835476) (lf 15637881001) (lf 15637881001)) (node (lf 101553901350691461164236816) (lf 90165322481684) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 7852564533) (lf 1026920779524898870))) (node (node (node (lf 1646745) (lf 125353251864666) (lf 1646745) (lf 1646745)) (node (lf 3691421747) (lf 1022418282294476848) (lf 3691421747) (lf 3691421747)) (node (lf 15101321431) (lf 6493992592248802672672) (lf 15101321431) (lf 15101321431)) (lf 3326221)) (node (node (lf 10805780631) (lf 12080332852) (lf 10805780631) (lf 10805780631)) (node (lf 68723570860085) (lf 76971182817292) (lf 68723570860085) (lf 68723570860085)) (node (lf 57731273498665) (lf 1153029267752779812) (lf 57731273498665) (lf 57731273498665)) (lf 3227973)) (node (node (lf 99517413531813) (lf 125358553464916) (lf 99517413531813) (lf 99517413531813)) (node (lf 7047159881) (lf 8560009904213916385294) (lf 7047159881) (lf 7047159881)) (node (lf 7449927727) (lf 1153049060572987452) (lf 7449927727) (lf 7449927727)) (lf 3359103)) (node (node (lf 90673421238059478307651620) (lf 124807724097604) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 119311307530437) (lf 140749836845076) (lf 119311307530437) (lf 119311307530437)) (lf 16577781943) (lf 13691314252)))) (node (node (node (node (lf 286739) (lf 15436144742) (lf 286739) (lf 286739)) (node (lf 1433647) (lf 124807723646996) (lf 1433647) (lf 1433647)) (node (lf 135804116066455) (lf 6125039690877872898070) (lf 135804116066455) (lf 135804116066455)) (lf 2072827)) (node (node (lf 1433743) (lf 1144040758250029158) (lf 1433743) (lf 1433743)) (node (lf 101167217918116) (lf 1022425979681292348) (lf 101167217918116) (lf 101167217918116)) (node (lf 123710025179297) (lf 8191147090228696973344) (lf 123710025179297) (lf 123710025179297)) (lf 3277089)) (node (node (lf 14966841505) (lf 1008906378532044854) (lf 14966841505) (lf 14966841505)) (node (lf 13356277955) (lf 8560027917512914272268) (lf 13356277955) (lf 13356277955)) (node (lf 909355) (lf 828759093828583472) (lf 909355) (lf 909355)) (lf 3391835)) (node (node (lf 127005338427555) (lf 138553498501216) (lf 127005338427555) (lf 127005338427555)) (node (lf 5167947789) (lf 140747018469390) (lf 5167947789) (lf 5167947789)) (lf 141303419314353) (lf 1135001673023848492))) (node (node (node (lf 122887) (lf 1008918475643289676) (lf 122887) (lf 122887)) (node (lf 131403519221903) (lf 124805307826208) (lf 131403519221903) (lf 131403519221903)) (node (lf 15101272279) (lf 6789194535126662774806) (lf 15101272279) (lf 15101272279)) (lf 141304358887615)) (node (node (lf 11879456909) (lf 8855464070661142249516) (lf 11879456909) (lf 11879456909)) (node (lf 135802102669463) (lf 1044959921273897028) (lf 135802102669463) (lf 135802102669463)) (node (lf 1876069) (lf 8560172043696106668064) (lf 1876069) (lf 1876069)) (lf 3408175)) (node (node (lf 1297089471455625232) (lf 8486529194683838267446) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 125908377247941) (lf 8191237151226128269324) (lf 125908377247941) (lf 125908377247941)) (node (lf 2056363) (lf 1153040263674527792) (lf 2056363) (lf 2056363)) (lf 3211625)) (node (node (lf 3825606697) (lf 9298113888429124780108) (lf 3825606697) (lf 3825606697)) (node (lf 130856783528078) (lf 792721498568917012) (lf 130856783528078) (lf 130856783528078)) (lf 2023603) (lf 1008905281637974068))) (node (node (node (lf 1187975) (lf 1080980467727859796) (lf 1187975) (lf 1187975)) (node (lf 97318524526737) (lf 140754334023716) (lf 97318524526737) (lf 97318524526737)) (node (lf 8389353549) (lf 882787995705966614) (lf 8389353549) (lf 8389353549)) (lf 3514795)) (node (node (lf 963870386017198214) (lf 139649654702126) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12416639145) (lf 1044959923018727518) (lf 12416639145) (lf 12416639145)) (node (lf 108203214782563847118798918) (lf 8560081973902582349860) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3277113)) (node (node (lf 55528894341157) (lf 116561923440716) (lf 55528894341157) (lf 55528894341157)) (node (lf 15503909063) (lf 140747017977870) (lf 15503909063) (lf 15503909063)) (node (lf 16175177901) (lf 7969849227131725791292) (lf 16175177901) (lf 16175177901)) (lf 3424627)) (node (node (lf 3959791659) (lf 1026943867054456922) (lf 3959791659) (lf 3959791659)) (node (lf 6107619411) (lf 91264834125844) (lf 6107619411) (lf 6107619411)) (lf 8523800631) (lf 1135007170581987382))) (node (node (node (lf 1155085) (lf 131950321729626) (lf 1155085) (lf 1155085)) (node (lf 12148170915) (lf 1044959919931719728) (lf 12148170915) (lf 12148170915)) (node (lf 17114587351) (lf 738678305187987488) (lf 17114587351) (lf 17114587351)) (lf 3260687)) (node (node (lf 14563942553) (lf 131953475846196) (lf 14563942553) (lf 14563942553)) (node (lf 139100905971885) (lf 6051207673089068548108) (lf 139100905971885) (lf 139100905971885)) (node (lf 108807456308923179341512744) (lf 140748494864420) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3162439)) (node (node (lf 6641602578041397330052) (lf 139652204838996) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14564270277) (lf 6494001589552452780046) (lf 14564270277) (lf 14564270277)) (node (lf 1974511) (lf 1153040264614051902) (lf 1974511) (lf 1974511)) (lf 3473791)) (node (node (lf 97318390292621) (lf 124803965648908) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295908548) (lf 140750105313300) (lf 14295908548) (lf 14295908548)) (lf 16577798329) (lf 14362001413)))) (node (node (node (node (lf 1335431) (lf 16912449541) (lf 1335431) (lf 1335431)) (node (lf 61026184060967) (lf 17181728788) (lf 61026184060967) (lf 61026184060967)) (node (lf 9076770979996205891734) (lf 7010483406417541988374) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 141304224653501)) (node (node (lf 3288473615) (lf 11543199788) (lf 3288473615) (lf 3288473615)) (node (lf 34638441930791) (lf 1044938474623098940) (lf 34638441930791) (lf 34638441930791)) (node (lf 1153045214564909216) (lf 7010591498306157215776) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3227941)) (node (node (lf 1564815) (lf 117659958689846) (lf 1564815) (lf 1564815)) (node (lf 14161633475) (lf 7231916387398939181068) (lf 14161633475) (lf 14161633475)) (node (lf 1958125) (lf 1153024870511509552) (lf 1958125) (lf 1958125)) (lf 3514795)) (node (node (lf 8486285992611741450374) (lf 138553766936676) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 129756131049668) (lf 720658405899026452) (lf 129756131049668) (lf 129756131049668)) (lf 1153054011731837104) (lf 11678048302))) (node (node (node (lf 1171591) (lf 1080976069681348684) (lf 1171591) (lf 1171591)) (node (lf 8781505959783715651750) (lf 140754333990944) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709622493337) (lf 7305703369191469744150) (lf 123709622493337) (lf 123709622493337)) (lf 9445881521099733975230)) (node (node (lf 5570207763) (lf 8264961095818015064110) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651925158) (lf 1022435875957178438) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 107598678076773038304280612) (lf 999887084515360800) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3260721)) (node (node (lf 1843361) (lf 14227767354) (lf 1843361) (lf 1843361)) (node (lf 8412670172895966150788) (lf 1044912086343876620) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8389533805) (lf 846777890384609336) (lf 8389533805) (lf 8389533805)) (lf 3359083)) (node (node (lf 11879653543) (lf 8855446073854818779212) (lf 11879653543) (lf 11879653543)) (node (lf 62128917192781) (lf 891800691847462932) (lf 62128917192781) (lf 62128917192781)) (lf 1859795) (lf 12214902838))) (node (node (node (lf 1187973) (lf 1144030862511161428) (lf 1187973) (lf 1187973)) (node (lf 132503030833321) (lf 1130507971215212582) (lf 132503030833321) (lf 132503030833321)) (node (lf 8389304397) (lf 8560181045397803286550) (lf 8389304397) (lf 8389304397)) (lf 3227913)) (node (node (lf 3825410071) (lf 9298194936729743179822) (lf 3825410071) (lf 3825410071)) (node (lf 833265998702641304) (lf 5903597691702104670220) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 128108608413863) (lf 8560118002699601379364) (lf 128108608413863) (lf 128108608413863)) (lf 3391803)) (node (node (lf 88255274414894044026257412) (lf 125358016593996) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5436416071) (lf 6789077437138304417806) (lf 5436416071) (lf 5436416071)) (node (lf 16980484301) (lf 972880879511273532) (lf 16980484301) (lf 16980484301)) (lf 3449251)) (node (node (lf 11611234467) (lf 1144052852273938522) (lf 11611234467) (lf 11611234467)) (node (lf 117661972979906) (lf 96762392346644) (lf 117661972979906) (lf 117661972979906)) (lf 2089207) (lf 116557158711354))) (node (node (node (lf 9887797121270329483268) (lf 139647037456474) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 33538930286629) (lf 1022420481854636088) (lf 33538930286629) (lf 33538930286629)) (node (lf 1843297) (lf 6789149504627947126816) (lf 1843297) (lf 1843297)) (lf 3227925)) (node (node (lf 1548429) (lf 9298113875234985246772) (lf 1548429) (lf 1548429)) (node (lf 1564735) (lf 675616915288408076) (lf 1564735) (lf 1564735)) (node (lf 16175145191) (lf 1153018272770555942) (lf 16175145191) (lf 16175145191)) (lf 3490125)) (node (node (lf 8412526040113757855876) (lf 131955757547606) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 6107537483) (lf 792711605111881742) (lf 6107537483) (lf 6107537483)) (node (lf 16040911023) (lf 140750642348100) (lf 16040911023) (lf 16040911023)) (lf 100064618266629)) (node (node (lf 130304007577765) (lf 846754801915494414) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232775720983) (lf 107757508788244) (lf 52232775720983) (lf 52232775720983)) (lf 17248755897) (lf 737287))))) (node (node (node (node (node (lf 90119) (lf 15033491552) (lf 90119) (lf 90119)) (node (lf 130304812884133) (lf 124804636262420) (lf 130304812884133) (lf 130304812884133)) (node (lf 103367511432038939215151126) (lf 122052099571732) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 135255501242552)) (node (node (lf 1171471) (lf 1135030260460388448) (lf 1171471) (lf 1171471)) (node (lf 93091568025196665124454420) (lf 140752723574840) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 53332690018337) (lf 8560036935707285307424) (lf 53332690018337) (lf 53332690018337)) (lf 3211543)) (node (node (lf 1564833) (lf 1144013269855060020) (lf 1564833) (lf 1564833)) (node (lf 12819292335) (lf 6789122472035066576908) (lf 12819292335) (lf 12819292335)) (node (lf 16175145161) (lf 7231979452087373643814) (lf 16175145161) (lf 16175145161)) (lf 3424599)) (node (node (lf 88859811120682653817520134) (lf 15435874394) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535388921869) (lf 8560117990604973473806) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129454063665) (lf 1044953867785797712) (lf 62129454063665) (lf 62129454063665)) (lf 918828890909671468))) (node (node (node (lf 172037) (lf 17046741118) (lf 172037) (lf 172037)) (node (lf 97318524510375) (lf 124804636737558) (lf 97318524510375) (lf 97318524510375)) (node (lf 103971162662587912732344344) (lf 1153009475603660822) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 2089087)) (node (node (lf 3288604689) (lf 123156845821996) (lf 3288604689) (lf 3288604689)) (node (lf 93696104730989123407855638) (lf 1022424880303865918) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 843875) (lf 8191201133424225517600) (lf 843875) (lf 843875)) (lf 3227943)) (node (node (lf 14966841487) (lf 131953610063926) (lf 14966841487) (lf 14966841487)) (node (lf 97926681079912863791333380) (lf 828739302619283468) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1958115) (lf 891809488611885104) (lf 1958115) (lf 1958115)) (lf 3506533)) (node (node (lf 2751782949) (lf 138554572243056) (lf 2751782949) (lf 2751782949)) (node (lf 129756131000460) (lf 846759197344448532) (lf 129756131000460) (lf 129756131000460)) (lf 974899) (lf 12080701492))) (node (node (node (lf 204817) (lf 1144026464598868044) (lf 204817) (lf 204817)) (node (lf 1450033) (lf 1130506871569350692) (lf 1450033) (lf 1450033)) (node (lf 8265118743802991411352) (lf 8560117995003019984918) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 17249067233)) (node (node (lf 1237015) (lf 116559910174766) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 124809468690512) (lf 1515577) (lf 1515577)) (node (lf 128108474179749) (lf 1153040262600785952) (lf 128108474179749) (lf 128108474179749)) (lf 3473717)) (node (node (lf 11476967587) (lf 15435874362) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821732469624815622) (lf 675618010907705358) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693613) (lf 1153025970560024632) (lf 7315693613) (lf 7315693613)) (lf 3375473)) (node (node (lf 15637749925) (lf 1135023662652145748) (lf 15637749925) (lf 15637749925)) (node (lf 12396644407632368042000) (lf 828752495148040212) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 8389566549) (lf 100064484343862))) (node (node (node (lf 1384593) (lf 1144031962022789206) (lf 1384593) (lf 1384593)) (node (lf 1080961229026295952) (lf 1044959919260631078) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 69825364451415) (lf 1153040261929697302) (lf 69825364451415) (lf 69825364451415)) (lf 3244301)) (node (node (lf 3825475609) (lf 112162266251316) (lf 3825475609) (lf 3825475609)) (node (lf 11585104751532957909034) (lf 738667307118788620) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1908841) (lf 1153025969217847332) (lf 1908841) (lf 1908841)) (lf 3350935)) (node (node (lf 99517413499043) (lf 117661971955796) (lf 99517413499043) (lf 99517413499043)) (node (lf 7047028805) (lf 6789122473134578204686) (lf 7047028805) (lf 7047028805)) (node (lf 8523751535) (lf 8560262131081817030716) (lf 8523751535) (lf 8523751535)) (lf 3416479)) (node (node (lf 26941055082509) (lf 9372081023002843512934) (lf 26941055082509) (lf 26941055082509)) (node (lf 5973385237) (lf 855785088431357972) (lf 5973385237) (lf 5973385237)) (lf 17114783959) (lf 13690830853)))) (node (node (node (node (lf 155659) (lf 15435874309) (lf 155659) (lf 155659)) (node (lf 8707709976289488486540) (lf 124806918242324) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 122610110881991) (lf 1044957166320730132) (lf 122610110881991) (lf 122610110881991)) (lf 1040507)) (node (node (lf 11745239183) (lf 1080989263955099748) (lf 11745239183) (lf 11745239183)) (node (lf 103916265447589) (lf 882808887701962812) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510223393) (lf 7305703374689027883040) (lf 6510223393) (lf 6510223393)) (lf 3178785)) (node (node (lf 14966595735) (lf 8486529193584326639668) (lf 14966595735) (lf 14966595735)) (node (lf 139650796011694) (lf 1153009474932572172) (lf 139650796011694) (lf 139650796011694)) (node (lf 892971) (lf 8560181054193896308774) (lf 892971) (lf 892971)) (lf 3227993)) (node (node (lf 100617059377319) (lf 125359358771296) (lf 100617059377319) (lf 100617059377319)) (node (lf 5436448837) (lf 1153029266276384782) (lf 5436448837) (lf 5436448837)) (node (lf 141303419363561) (lf 140753058463824) (lf 141303419363561) (lf 141303419363561)) (lf 1026915281966759980))) (node (node (node (lf 1351813) (lf 963882479369502796) (lf 1351813) (lf 1351813)) (node (lf 97318524477583) (lf 1022408385615937568) (lf 97318524477583) (lf 97318524477583)) (node (lf 123709622509781) (lf 8191093041535610290198) (lf 123709622509781) (lf 123709622509781)) (lf 14093884496544902398014)) (node (node (lf 10805715087) (lf 138550008840236) (lf 10805715087) (lf 10805715087)) (node (lf 105015777091735) (lf 1022425980218163268) (lf 105015777091735) (lf 105015777091735)) (node (lf 1892579) (lf 8560145022098342395936) (lf 1892579) (lf 1892579)) (lf 3440941)) (node (node (lf 1297089471455625232) (lf 9371900852629469298742) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 125907840311491) (lf 7231979437793722482700) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859787) (lf 1044931877553176624) (lf 1859787) (lf 1859787)) (lf 3424615)) (node (node (lf 3288670245) (lf 8265096220299510841420) (lf 3288670245) (lf 3288670245)) (node (lf 130856783528134) (lf 140747554865172) (lf 130856783528134) (lf 130856783528134)) (lf 2056439) (lf 98964972716084))) (node (node (node (lf 598057) (lf 1008922873824018516) (lf 598057) (lf 598057)) (node (lf 91882494582086001678942224) (lf 1022435873675477028) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8389402715) (lf 1153024868766679062) (lf 8389402715) (lf 8389402715)) (lf 1157564759124345056)) (node (node (lf 10256777044238889312262) (lf 125356003328046) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1405154423445192728) (lf 1044959922616074328) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1062975421309026468) (lf 7010555471708161441828) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3178809)) (node (node (lf 12013887651) (lf 1135019264605519930) (lf 12013887651) (lf 12013887651)) (node (lf 15503794375) (lf 828740400520003598) (lf 15503794375) (lf 15503794375)) (node (lf 16175177957) (lf 1044936275599687736) (lf 16175177957) (lf 16175177957)) (lf 3482023)) (node (node (lf 8560118009301034123428) (lf 9371954912317672259668) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1728595) (lf 1044925280483049492) (lf 1728595) (lf 1728595)) (lf 7852433461) (lf 1035927978779656246))) (node (node (node (lf 1646761) (lf 125353386082394) (lf 1646761) (lf 1646761)) (node (lf 3959857203) (lf 846773493613166640) (lf 3959857203) (lf 3959857203)) (node (lf 17114603743) (lf 6789140497428692369440) (lf 17114603743) (lf 17114603743)) (lf 3162383)) (node (node (lf 12416393367) (lf 123157382692916) (lf 12416393367) (lf 12416393367)) (node (lf 68723570860077) (lf 1044912086343385100) (lf 68723570860077) (lf 68723570860077)) (node (lf 62129454243881) (lf 891802891542118436) (lf 62129454243881) (lf 62129454243881)) (lf 3260741)) (node (node (lf 125905692598437) (lf 126458065109076) (lf 125905692598437) (lf 125905692598437)) (node (lf 13490512069) (lf 1153009475066789902) (lf 13490512069) (lf 13490512069)) (node (lf 8523735087) (lf 1153030369009254462) (lf 8523735087) (lf 8523735087)) (lf 3383707)) (node (node (lf 90673421238057828838834188) (lf 1022399588180606988) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 118761551708356) (lf 855787287454646292) (lf 118761551708356) (lf 118761551708356)) (lf 16577650871) (lf 14227767301)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16107044869) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941189349415) (lf 124807857881108) (lf 26941189349415) (lf 26941189349415)) (node (lf 9076798002144061571270) (lf 6493974572352735019030) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2089211)) (node (node (lf 1187857) (lf 95669054717996) (lf 1187857) (lf 1187857)) (node (lf 103366241173668) (lf 103360737443900) (lf 103366241173668) (lf 103366241173668)) (node (lf 141302345490593) (lf 8560081971703559094304) (lf 141302345490593) (lf 141302345490593)) (lf 3326241)) (node (node (lf 1237135) (lf 1080963973643714614) (lf 1237135) (lf 1237135)) (node (lf 13624713411) (lf 1153011673955860492) (lf 13624713411) (lf 13624713411)) (node (lf 811051) (lf 8560118009296671146032) (lf 811051) (lf 811051)) (lf 3490139)) (node (node (lf 127005875298467) (lf 139653010145376) (lf 127005875298467) (lf 127005875298467)) (node (lf 100344827885064449117683724) (lf 1153040261392826382) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 1153054011731837160) (lf 11677319173))) (node (node (node (lf 188423) (lf 1008918475777507404) (lf 188423) (lf 188423)) (node (lf 105015105904807) (lf 1022435873407041568) (lf 105015105904807) (lf 105015105904807)) (node (lf 14564384969) (lf 6936768487716607623190) (lf 14564384969) (lf 14564384969)) (lf 141304358756543)) (node (node (lf 11879587985) (lf 98967723868206) (lf 11879587985) (lf 11879587985)) (node (lf 100617327796375) (lf 140752723673156) (lf 100617327796375) (lf 100617327796375)) (node (lf 64328477483045) (lf 891800692518862880) (lf 64328477483045) (lf 64328477483045)) (lf 3457327)) (node (node (lf 1297089471455625232) (lf 8855464076158700388406) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 7822338331541218279556) (lf 1153029266142167052) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1663147) (lf 1153043562209460272) (lf 1663147) (lf 1663147)) (lf 3260777)) (node (node (lf 7046832169) (lf 1008918473160212556) (lf 7046832169) (lf 7046832169)) (node (lf 130856783495310) (lf 828750296124751892) (lf 130856783495310) (lf 130856783495310)) (lf 2056419) (lf 1026919680013271092))) (node (node (node (lf 1253511) (lf 1080980467862077524) (lf 1253511) (lf 1253511)) (node (lf 132503030849709) (lf 846767996055027750) (lf 132503030849709) (lf 132503030849709)) (node (lf 6510256205) (lf 8191237156723686408214) (lf 6510256205) (lf 6510256205)) (lf 3383707)) (node (node (lf 1253401) (lf 9371900848231422787630) (lf 1253401) (lf 1253401)) (node (lf 12416639129) (lf 140752723886174) (lf 12416639129) (lf 12416639129)) (node (lf 108203214782563847118798886) (lf 1153018272636338212) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3309881)) (node (node (lf 88253503491431971867082756) (lf 117661435084876) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486466154191170060422) (lf 5903633721598635327502) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16980484325) (lf 1153025970828460092) (lf 16980484325) (lf 16980484325)) (lf 3473779)) (node (node (lf 3959808043) (lf 1135030259721961562) (lf 3959808043) (lf 3959808043)) (node (lf 14430150867) (lf 1044926379994693652) (lf 14430150867) (lf 14430150867)) (lf 7986798679) (lf 475141))) (node (node (node (lf 9887652990688889487364) (lf 138547391594586) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12282388643) (lf 140752723509296) (lf 12282388643) (lf 12282388643)) (node (lf 1827031) (lf 8560027928508030550048) (lf 1827031) (lf 1827031)) (lf 3326223)) (node (node (lf 14564139161) (lf 138550545711156) (lf 14564139161) (lf 14564139161)) (node (lf 16980091061) (lf 6493929530858903093260) (lf 16980091061) (lf 16980091061)) (node (lf 13282128667113555558440) (lf 6789194543922755797030) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3227975)) (node (node (lf 8412490009117514285188) (lf 14362034262) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15638012101) (lf 1153012773601722382) (lf 15638012101) (lf 15638012101)) (node (lf 16175194287) (lf 1153049060707205182) (lf 16175194287) (lf 16175194287)) (lf 3506559)) (node (node (lf 103915460059301) (lf 1022439170599796748) (lf 103915460059301) (lf 103915460059301)) (node (lf 14497259716) (lf 104458973855764) (lf 14497259716) (lf 14497259716)) (lf 16577667257) (lf 14362386518)))) (node (node (node (node (lf 1597575) (lf 16912523388) (lf 1597575) (lf 1597575)) (node (lf 34637904994319) (lf 17181925396) (lf 34637904994319) (lf 34637904994319)) (node (lf 9076798002144061472918) (lf 7231844335302459260950) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 140754468946156)) (node (node (lf 5435957263) (lf 112161729380396) (lf 5435957263) (lf 5435957263)) (node (lf 34638441930775) (lf 1044959920737026108) (lf 34638441930775) (lf 34638441930775)) (node (lf 140752589668512) (lf 828750297735561248) (lf 140752589668512) (lf 140752589668512)) (lf 3260709)) (node (node (lf 1826959) (lf 12214550582) (lf 1826959) (lf 1826959)) (node (lf 1613893) (lf 792710505600253964) (lf 1613893) (lf 1613893)) (node (lf 1941731) (lf 1153025970023153712) (lf 1941731) (lf 1941731)) (lf 3375461)) (node (node (lf 8486322021408760414342) (lf 139653278580836) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 112713499443340) (lf 738672804676943892) (lf 112713499443340) (lf 112713499443340)) (lf 974965) (lf 963865986829303854))) (node (node (node (lf 1237127) (lf 1080976069815566412) (lf 1237127) (lf 1237127)) (node (lf 8781442908838841073806) (lf 1022408385884373028) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14564368585) (lf 792716003158392854) (lf 14564368585) (lf 14564368585)) (lf 9408965512754617893054)) (node (node (lf 10182836929063844724740) (lf 11677417518) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9076653869361651925142) (lf 1044959921408114758) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 107598382910851810972958756) (lf 1044923081460154400) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3309873)) (node (node (lf 15100813457) (lf 14362001466) (lf 15100813457) (lf 15100813457)) (node (lf 8412670172896167501956) (lf 140746884251660) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7584194637) (lf 8560136028093227171896) (lf 7584194637) (lf 7584194637)) (lf 3391851)) (node (node (lf 12416524455) (lf 9298167931624653324364) (lf 12416524455) (lf 12416524455)) (node (lf 53331750395921) (lf 87966299193364) (lf 53331750395921) (lf 53331750395921)) (lf 1859763) (lf 12214255623))) (node (node (node (lf 1253509) (lf 117656670388310) (lf 1253509) (lf 1253509)) (node (lf 132503030833297) (lf 1022424878693253158) (lf 132503030833297) (lf 132503030833297)) (node (lf 1826911) (lf 972859988790345750) (lf 1826911) (lf 1826911)) (lf 3260681)) (node (node (lf 5972893719) (lf 100067638165556) (lf 5972893719) (lf 5972893719)) (node (lf 94905178124558541550665770) (lf 6493893502061884063756) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9076870068535266394310) (lf 7010609514903689986084) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3440955)) (node (node (lf 88255274414894044227608580) (lf 126457528238156) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 5973286983) (lf 675618014800035854) (lf 5973286983) (lf 5973286983)) (node (lf 16980484269) (lf 999902477678149692) (lf 16980484269) (lf 16980484269)) (lf 3187075)) (node (node (lf 11745452195) (lf 8855464099248444571744) (lf 11745452195) (lf 11745452195)) (node (lf 1744981) (lf 972874282441244692) (lf 1744981) (lf 1744981)) (lf 2023655) (lf 8926216250))) (node (node (node (lf 11611021453) (lf 1026943869269082208) (lf 11611021453) (lf 11611021453)) (node (lf 33538930286613) (lf 1022424879901212728) (lf 33538930286613) (lf 33538930286613)) (node (lf 6510338137) (lf 7010510433512864399392) (lf 6510338137) (lf 6510338137)) (lf 3277077)) (node (node (lf 12684894349) (lf 963869282344288308) (lf 12684894349) (lf 12684894349)) (node (lf 34638576148527) (lf 8559964867118130970636) (lf 34638576148527) (lf 34638576148527)) (node (lf 15638257865) (lf 7010591501604692099110) (lf 15638257865) (lf 15638257865)) (lf 3211601)) (node (node (lf 1368103) (lf 138552827412566) (lf 1368103) (lf 1368103)) (node (lf 1679563) (lf 7969786151448175050766) (lf 1679563) (lf 1679563)) (node (lf 2089199) (lf 972886377069412422) (lf 2089199) (lf 2089199)) (lf 819749699107340332)) (node (node (lf 103915728511117) (lf 1022424877082640398) (lf 103915728511117) (lf 103915728511117)) (node (lf 48934106488855) (lf 1044942872669356052) (lf 48934106488855) (lf 48934106488855)) (lf 15638143161) (lf 1106010))))) (node (node (node (node (node (lf 155655) (lf 15301640197) (lf 155655) (lf 155655)) (node (lf 6936768500368374268044) (lf 124805575901204) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 103367511432038939215052822) (lf 127550328799252) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 140753059381432)) (node (node (lf 1215980696489771014) (lf 1144037459110920197) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 103916265447603) (lf 140754334187576) (lf 103916265447603) (lf 103916265447603)) (node (lf 53332689952801) (lf 6789194540624220913696) (lf 53332689952801) (lf 53332689952801)) (lf 3227927)) (node (node (lf 1826977) (lf 8486511179185817124916) (lf 1826977) (lf 1826977)) (node (lf 140200551833775) (lf 7231844329804901122060) (lf 140200551833775) (lf 140200551833775)) (node (lf 16175145129) (lf 855775194034716710) (lf 16175145129) (lf 16175145129)) (lf 3490135)) (node (node (lf 88859811120685952352403462) (lf 16107044954) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5167996997) (lf 1153022669206519822) (lf 5167996997) (lf 5167996997)) (node (lf 13577312605488510992464) (lf 140751984590928) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 954857687928700972))) (node (node (node (lf 303109) (lf 17046683655) (lf 303109) (lf 303109)) (node (lf 105015240155307) (lf 1044959918186889238) (lf 105015240155307) (lf 105015240155307)) (node (lf 12691760790363645214744) (lf 6493992586751244533782) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 69826975227967)) (node (node (lf 5436088337) (lf 125355869110316) (lf 5436088337) (lf 5436088337)) (node (lf 93696104730988573316399126) (lf 124807321092158) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 811075) (lf 1153024869437767712) (lf 811075) (lf 811075)) (lf 3309863)) (node (node (lf 999903581619536014) (lf 138550679928886) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 97926681115941660810297348) (lf 8560117989505461846028) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 2056431) (lf 1153030368069730352) (lf 2056431) (lf 2056431)) (lf 3539301)) (node (node (lf 3288670247) (lf 139654083887216) (lf 3288670247) (lf 3288670247)) (node (lf 14966939847) (lf 82468740972564) (lf 14966939847) (lf 14966939847)) (lf 811059) (lf 918833288956182580))) (node (node (node (lf 335889) (lf 116557158760532) (lf 335889) (lf 335889)) (node (lf 62125695688749) (lf 1022424878559035428) (lf 62125695688749) (lf 62125695688749)) (node (lf 12765696389844703002698) (lf 1153022669743390742) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 17249050865)) (node (node (lf 10256632912558071889926) (lf 117659421818926) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 31339772813353) (lf 127558583386192) (lf 31339772813353) (lf 31339772813353)) (node (lf 1062977070778040516) (lf 1153049058693939232) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3408183)) (node (node (lf 12013838499) (lf 16107044922) (lf 12013838499) (lf 12013838499)) (node (lf 12027736550504451858438) (lf 720654007852498958) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 8389501005) (lf 882806687403638840) (lf 8389501005) (lf 8389501005)) (lf 3408241)) (node (node (lf 12416589993) (lf 8412724220483030745172) (lf 12416589993) (lf 12416589993)) (node (lf 12396716465226405969936) (lf 855774093314916372) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 8389566517) (lf 1008906381015384118))) (node (node (node (lf 1646737) (lf 123154228576346) (lf 1646737) (lf 1646737)) (node (lf 1080961228892078224) (lf 140752723427366) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1576329145255452758) (lf 8560289131788860375062) (lf 1576329145255452758) (lf 1576329145255452758)) (lf 3260685)) (node (node (lf 5972959257) (lf 116560312827956) (lf 5972959257) (lf 5972959257)) (node (lf 1548349) (lf 792710503452540940) (lf 1548349) (lf 1548349)) (node (lf 62129454243941) (lf 882795692287361060) (lf 62129454243941) (lf 62129454243941)) (lf 3547567)) (node (node (lf 125905692565667) (lf 14227816532) (lf 125905692565667) (lf 125905692565667)) (node (lf 5973352521) (lf 6936696425724523053070) (lf 5973352521) (lf 5973352521)) (node (lf 7584210991) (lf 1153040264479834172) (lf 7584210991) (lf 7584210991)) (lf 3441021)) (node (node (lf 33538393350157) (lf 124805576613924) (lf 33538393350157) (lf 33538393350157)) (node (lf 48933972254741) (lf 101160438923284) (lf 48933972254741) (lf 48933972254741)) (lf 17114783927) (lf 13691297868)))) (node (node (node (node (lf 286731) (lf 15436128358) (lf 286731) (lf 286731)) (node (lf 8707709974640019669132) (lf 103360737280020) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119311441649815) (lf 140753058463764) (lf 119311441649815) (lf 119311441649815)) (lf 1007707)) (node (node (lf 1187983) (lf 1135032459349426276) (lf 1187983) (lf 1187983)) (node (lf 846777897163571364) (lf 1022424880169648188) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 53332287299617) (lf 792721500716531744) (lf 53332287299617) (lf 53332287299617)) (lf 3211553)) (node (node (lf 12819112079) (lf 9298194940028278063156) (lf 12819112079) (lf 12819112079)) (node (lf 1597507) (lf 6493992581253686394892) (lf 1597507) (lf 1597507)) (node (lf 909411) (lf 1044926379995037734) (lf 909411) (lf 909411)) (lf 3277145)) (node (node (lf 127005875314855) (lf 126458870415456) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535388872717) (lf 1153030365788028942) (lf 44535388872717) (lf 44535388872717)) (node (lf 141303419347177) (lf 1153049062854688862) (lf 141303419347177) (lf 141303419347177)) (lf 1035922481221517356))) (node (node (node (lf 1613957) (lf 112159112249420) (lf 1613957) (lf 1613957)) (node (lf 131403519221927) (lf 846764697520144416) (lf 131403519221927) (lf 131403519221927)) (node (lf 14564384981) (lf 8560027923010472411158) (lf 14564384981) (lf 14564384981)) (lf 14093884496544365527102)) (node (node (lf 11879456911) (lf 139649520484396) (lf 11879456911) (lf 11879456911)) (node (lf 135802505339063) (lf 124807723745348) (lf 135802505339063) (lf 135802505339063)) (node (lf 1859779) (lf 7305793446681575456800) (lf 1859779) (lf 1859779)) (lf 3457325)) (node (node (lf 158336117121048) (lf 9298122883533751631926) (lf 158336117121048) (lf 158336117121048)) (node (lf 125908377182403) (lf 1153025967607234572) (lf 125908377182403) (lf 125908377182403)) (node (lf 1859755) (lf 140749300170800) (lf 1859755) (lf 1859755)) (lf 3457383)) (node (node (lf 3825541157) (lf 8412670172889455689804) (lf 3825541157) (lf 3825541157)) (node (lf 122059348295822) (lf 738678302235164692) (lf 122059348295822) (lf 122059348295822)) (lf 2023651) (lf 1008905281503756340))) (node (node (node (lf 79791760605869320014184452) (lf 1026937272199315540) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11216124826914795094032) (lf 1044959919126413348) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6107603021) (lf 855766397941694486) (lf 6107603021) (lf 6107603021)) (lf 3227907)) (node (node (lf 118209782161559) (lf 131953073193006) (lf 118209782161559) (lf 118209782161559)) (node (lf 1405154423310975000) (lf 140752723837016) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1892455) (lf 7231916400593078714404) (lf 1892455) (lf 1892455)) (lf 3211577)) (node (node (lf 8338730055520019054755) (lf 1080981565829988410) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14430036163) (lf 78070694445070) (lf 14430036163) (lf 14430036163)) (node (lf 16980517101) (lf 8560289150480558047288) (lf 16980517101) (lf 16980517101)) (lf 3359091)) (node (node (lf 1400875) (lf 9298239993616737894484) (lf 1400875) (lf 1400875)) (node (lf 5839167571) (lf 846767993437601812) (lf 5839167571) (lf 5839167571)) (lf 8523800679) (lf 1080963975053443126))) (node (node (node (lf 7379454317793767374980) (lf 126452763508826) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3959873587) (lf 1022424879364341808) (lf 3959873587) (lf 3959873587)) (node (lf 1843423) (lf 6936714450018637217824) (lf 1843423) (lf 1843423)) (lf 3211535)) (node (node (lf 14563877015) (lf 125356405981236) (lf 14563877015) (lf 14563877015)) (node (lf 68723570810925) (lf 140746883760140) (lf 68723570810925) (lf 68723570810925)) (node (lf 62129454227529) (lf 8560181053094384680996) (lf 62129454227529) (lf 62129454227529)) (lf 3293509)) (node (node (lf 125906229469349) (lf 131955623329876) (lf 125906229469349) (lf 125906229469349)) (node (lf 14564270279) (lf 8560027918612425900046) (lf 14564270279) (lf 14564270279)) (node (lf 16175194343) (lf 972881979022901310) (lf 16175194343) (lf 16175194343)) (lf 3408255)) (node (node (lf 97318390292645) (lf 846753702403866636) (lf 97318390292645) (lf 97318390292645)) (node (lf 14497259730) (lf 103359462211604) (lf 14497259730) (lf 14497259730)) (lf 17249001689) (lf 14228168788)))) (node (node (node (node (lf 1335429) (lf 16107217008) (lf 1335429) (lf 1335429)) (node (lf 34637904994343) (lf 15234367508) (lf 34637904994343) (lf 34637904994343)) (node (lf 8191327264458147414166) (lf 6789122477532624715798) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2072701)) (node (node (lf 1140973581) (lf 98967589650476) (lf 1140973581) (lf 1140973581)) (node (lf 103366442524836) (lf 972880880249536572) (lf 103366442524836) (lf 103366442524836)) (node (lf 141302345441441) (lf 1153018272367902752) (lf 141302345441441) (lf 141302345441441)) (lf 3178789)) (node (node (lf 1564823) (lf 112162400469046) (lf 1564823) (lf 1564823)) (node (lf 14161584323) (lf 6789194529629104635916) (lf 14161584323) (lf 14161584323)) (node (lf 614443) (lf 1153022671488221232) (lf 614443) (lf 614443)) (lf 3162463)) (node (node (lf 127005875364007) (lf 126459138850916) (lf 127005875364007) (lf 127005875364007)) (node (lf 112713566560397) (lf 1153043559927758862) (lf 112713566560397) (lf 112713566560397)) (lf 9445818464107210014896) (lf 11678031918))) (node (node (node (lf 319495) (lf 1026932874152804428) (lf 319495) (lf 319495)) (node (lf 96218744414351) (lf 1044959918857977888) (lf 96218744414351) (lf 96218744414351)) (node (lf 14564384921) (lf 7010555464011580047382) (lf 14564384921) (lf 14564384921)) (lf 9445881521099734106334)) (node (node (lf 792721505079378060) (lf 9297969756748374245422) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 135801968320663) (lf 140754334285892) (lf 135801968320663) (lf 135801968320663)) (node (lf 57731139018789) (lf 8560181050895361425440) (lf 57731139018789) (lf 57731139018789)) (lf 3211569)) (node (node (lf 1319065) (lf 9298239977124063477814) (lf 1319065) (lf 1319065)) (node (lf 8412634141899923931268) (lf 972854491232206860) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9224444023323630321834) (lf 1153049059767681072) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3309929)) (node (node (lf 7046897705) (lf 1026932871938129996) (lf 7046897705) (lf 7046897705)) (node (lf 1071978770662473870) (lf 846764694902669332) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 2056403) (lf 1080962875541815348))) (node (node (node (lf 1384583) (lf 1135023663256404052) (lf 1384583) (lf 1384583)) (node (lf 132503030849705) (lf 1022420480646676518) (lf 132503030849705) (lf 132503030849705)) (node (lf 8389402709) (lf 8560172038198548529174) (lf 8389402709) (lf 8389402709)) (lf 3178761)) (node (node (lf 1677910037) (lf 9298122879135705120814) (lf 1677910037) (lf 1677910037)) (node (lf 12416622761) (lf 140753059471464) (lf 12416622761) (lf 12416622761)) (node (lf 108203214782563297027211302) (lf 7010591500505180471332) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3326265)) (node (node (lf 88255274378863047984037892) (lf 13690945612) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1646665) (lf 6051207674188580175886) (lf 1646665) (lf 1646665)) (node (lf 15906676941) (lf 1153029269363392572) (lf 15906676941) (lf 15906676941)) (lf 3539315)) (node (node (lf 3959775267) (lf 1144037459110920282) (lf 3959775267) (lf 3959775267)) (node (lf 14295916739) (lf 828759092217905172) (lf 14295916739) (lf 14295916739)) (lf 7986798647) (lf 1089594))) (node (node (node (lf 9887797105876965343236) (lf 138547525812314) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 100067639189666) (lf 140754334122032) (lf 100067639189666) (lf 100067639189666)) (node (lf 17114587351) (lf 1153011675298037792) (lf 17114587351) (lf 17114587351)) (lf 3178773)) (node (node (lf 1319053) (lf 139650057355316) (lf 1319053) (lf 1319053)) (node (lf 16980091053) (lf 6789077436038792790028) (lf 16980091053) (lf 16980091053)) (node (lf 13282160193960348811304) (lf 792724799251415078) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3260743)) (node (node (lf 8412526037914533249156) (lf 123159664394326) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638143177) (lf 6789194530728616263694) (lf 15638143177) (lf 15638143177)) (node (lf 17114718439) (lf 999906875724660804) (lf 17114718439) (lf 17114718439)) (lf 3539327)) (node (node (lf 103915728511141) (lf 140754333827084) (lf 103915728511141) (lf 103915728511141)) (node (lf 1761367) (lf 1044939574134423572) (lf 1761367) (lf 1761367)) (lf 17248887001) (lf 737285)))) (node (node (node (node (lf 1597603) (lf 16912449543) (lf 1597603) (lf 1597603)) (node (lf 34637770711055) (lf 846759199962005526) (lf 34637770711055) (lf 34637770711055)) (node (lf 9076798001593970114710) (lf 7305631311597431685142) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1153060609606910140)) (node (node (lf 2214731789) (lf 116559775957036) (lf 2214731789) (lf 2214731789)) (node (lf 31339772698647) (lf 140750105632828) (lf 31339772698647) (lf 31339772698647)) (node (lf 140752589619360) (lf 8560118000500578123808) (lf 140752589619360) (lf 140752589619360)) (lf 3309861)) (node (node (lf 1827007) (lf 123157516910646) (lf 1827007) (lf 1827007)) (node (lf 55530505183301) (lf 7969786150348663422988) (lf 55530505183301) (lf 55530505183301)) (node (lf 2056429) (lf 882802289357127728) (lf 2056429) (lf 2056429)) (lf 3391845)) (node (node (lf 8486322024707362447494) (lf 131956831289446) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1062962225558880396) (lf 747680004065902612) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 958547) (lf 95666572050478))) (node (node (node (lf 1368199) (lf 1135019265209892940) (lf 1368199) (lf 1368199)) (node (lf 8781505959783715651726) (lf 1022418281489170468) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14564368537) (lf 7969786155846221561878) (lf 14564368537) (lf 14564368537)) (lf 17249067261)) (node (node (lf 10182981044251920580612) (lf 1008901980485533742) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9076626847213796245654) (lf 140752723689542) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 107598678076771388835266596) (lf 140748226428960) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3326257)) (node (node (lf 1335331) (lf 737338) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 8560262104693537964044) (lf 1630279) (lf 1630279)) (node (lf 7584194605) (lf 1153024871048380472) (lf 7584194605) (lf 7584194605)) (lf 3457387)) (node (node (lf 15637749927) (lf 9298239989218691383372) (lf 15637749927) (lf 15637749927)) (node (lf 62127843418129) (lf 1044923081459761172) (lf 62127843418129) (lf 62127843418129)) (lf 1728691) (lf 918834388467810358))) (node (node (node (lf 1384581) (lf 1008923973201428566) (lf 1384581) (lf 1384581)) (node (lf 797232803100295312) (lf 1022425978204897318) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 53332690034775) (lf 1044917583902015510) (lf 53332690034775) (lf 53332690034775)) (lf 3293449)) (node (node (lf 2214797333) (lf 8486322028001467220020) (lf 2214797333) (lf 2214797333)) (node (lf 11585104751533025091634) (lf 639588118269378572) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9076870068535266394278) (lf 846766895268331556) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3473723)) (node (node (lf 95119098552483) (lf 131955086458956) (lf 95119098552483) (lf 95119098552483)) (node (lf 7047028807) (lf 1153003977508569102) (lf 7047028807) (lf 7047028807)) (node (lf 15906480301) (lf 1044938474622943292) (lf 15906480301) (lf 15906480301)) (lf 3219847)) (node (node (lf 95669055742114) (lf 8855473106447699329120) (lf 95669055742114) (lf 95669055742114)) (node (lf 5973385299) (lf 1044931877552914452) (lf 5973385299) (lf 5973385299)) (lf 2023639) (lf 9060433978))) (node (node (node (lf 13758505101) (lf 1026943869403299936) (lf 13758505101) (lf 13758505101)) (node (lf 31339638464533) (lf 1022425979412856888) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510338129) (lf 7231871362397781671968) (lf 6510338129) (lf 6510338129)) (lf 3293461)) (node (node (lf 12617777292) (lf 8265105214304626065460) (lf 12617777292) (lf 12617777292)) (node (lf 69823216705591) (lf 6051252709085342334988) (lf 69823216705591) (lf 69823216705591)) (node (lf 15638257833) (lf 828753596270444582) (lf 15638257833) (lf 15638257833)) (lf 3244369)) (node (node (lf 56628540203047) (lf 139652339056726) (lf 56628540203047) (lf 56628540203047)) (node (lf 13758980291) (lf 8560081961807954444302) (lf 13758980291) (lf 13758980291)) (node (lf 17114718383) (lf 1044943972181082182) (lf 17114718383) (lf 17114718383)) (lf 11543085061)) (node (node (lf 130304812916909) (lf 124804099866638) (lf 130304812916909) (lf 130304812916909)) (node (lf 52232641470535) (lf 108857020432404) (lf 52232641470535) (lf 52232641470535)) (lf 140753999036632) (lf 15033171973))))))
set_option maxRecDepth 524288 in
private def p25090 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a34742c75d0cd93a060968e698e1a2aae3ac8690948b024c11e45339cca13ec28384e5101626bc30a85ad1cd2180c740853300c60b5473e8a4504aa0c345554a459cfa097c52289a09cfb252417f8926948b2aac11884a30c1214c42938a5a8837173c2b4841b148a106252dc5cf0ad20ecc1d88a4588ba0cfc318872d09a514ce28385ad0c0614c42938a4504b214cc6e582310761291628384fb0b5a180c7408a4505a225244108e7d1342249c1808a5a948b2914410806e948b12cc12e817b12920be445688f505d2054c5224e818c2a26a2734ce650a0e202c25989af0a62160c734847b088610e47408e838a62149c4e94e8180de025405980af07420cf456589f714062adc011839100e20d841e580771cff1bf4331c75f0cc539a64c985270a62274c7344e7d80de09644684e69935e39942838e5f1596123451d4e6781a20afa72fc0f31b8302d403749d38076271e02083b09017149c40589b78a021652405c9af0a4e26dc40581c70a0e165a4d7c52710ff14142ca480b935e21fc4e9899b1546202c12e89c693a7149c2cd49c792860bb4453480b9012202c03749b790fe2a8c4a189b705d6266a4dbc5b9052223ba4d7c87f0b7226dc2808aa3135e2a1c1488a1d04fa23ba4d7c501133614044d749b78b5a17fc07a8600935f3704175894290ff16b4734860310fe26bc0798a3a935f21fc2d68e690c0214142838e5f147614c4293859b1cce02d44db487f8b5a39a430085050a0e397c4cd8527138e166c7338e7d10fe399c2988527135e26de0378dcb00760ec24d7c0b313ee2b2c29883a1072226dc22889ae90ff16b430186010a0e141427d8439085e21fc4e9806e9cfb123456549d38b7214c42938053015e09741d882f906aa0a4c00f8174938f16b473486031cbe266c221843f159612344e98451138d39ee436886b00dd296e0bf8615061a296a73cc6990cb1296e0cf8a5a9cef3674363465d8cba02fc3a1867c9ceb10ac26cc04f09b21c3a734ce650bfa2b4472f85b71cd203f451d849f143a0fbc24583e5138d39a672f8acb0a6227dc1d08e689ce7013c1e58e6d9cda196a738c36701ce123c21583cb1cdf1c34736c7590dfd39ae12e806e9cd30e444ad4e67959614c4017802b073e2adc4fb838f106d399629385948a6714cc2938dd100de00ec121469b8eb21a6a72fc5b50a4e140472f85970992398e0fb82f89cc303d40374e5f8b6a16b42808601051a132272ec575047d188e30986229cb706b40aa4e598c220bfc71741d783a6075c0aa461d8c261872382c75b0e09365e2b284650ba2365a72bc6e70dc539563658e538e9a1cba700c61105fe38023b5c35309b918ae3b586d90c1a18ac2d282dc9ca336cc3b04e4f8b12091411d4b1983d22c62726c5cf0ad218a2725c32b004139261be839a9c8f0dd40374e458d26390e26c804e9c831a44368c7590da11b5638c86d4880b0f4c2024e3f8aa2165271ec5650c5138ee39f85188ec715c431b46518ca21d8a32ac6550ec2186271cc093076538de199839a9c6b16fc1f74e338abe0204106462f8c1a18ba718c3531b2538be2e9862c9c5b15942e986289c570f5c010441d811e097a131c1c904bd0986131806504c10b0e2f680d10585105e20e85b1082d38a62b6860d0ba60c0c3154e2787020082712c60d0b9e15a431544d7894a135a711c4ad0af20d4c2f484e29c4306fc0dc84c89c3f12b4258819a9b2f365c314473b8caa1cec28c47158a321d843b6873a8ca7194c38a47138eca1c4a70ec37f004136c66d887128e5b1cb43b84e1b895e12c40104e198ec61d943a34e179b2a1d12708c4ad1c2138562b28e138c1a18aa708c5210991383e2558555099138362f680d10579382e6fe876a9c1316fc20f472d8eb61cb2703c1d1048e088239ec73d0a31381605982649c0702041074e0184de0b726ffc1d504de0b92314c60d0c5137f63b687608d6b1d3435a4dfb807e06642bd8dbe9bf30b3402786d309b31d0c32e422f807e1364117819a9bef00b40dc814302ed37d615682da9be719e43af868e9be3027c0954def84e20af26c9c5eb1b2537b62d985bf082937ae6f58c87036e32526f5c1b3036a327a6f4cde919860da465c4de986d60d9c65e4dcd89b60dc46e64de782860a440b94de5828605d26f1c4ab095e0cda6f0c1bb037208226eecddd19660d8465e4ddf846a05240ef4ddd86d20d946584ddb874e376c1aa83130735376e1b6839a9bb315e46ebc37d0a6d0006008800107d20c8a6eac1a7036a32126e6c03f1b99374e0da81b118d5374601f81bd00dd373e0d982c8976f03ec5db4dcd833a007c1aa4dcb80820dc40374cc7998e161465f4dc9895a18542f185c09b8f0a5416d4dc581f20a526e1c0fd05291a663af86989b7b00fc6de4dbf837236fa6e0c2d90a0223ba6dfc03f028606726dec19d002e01ba379c75d0de511c609d8471093536ee3a9875b0db936e603184449b6f0f3c21184029b6b16041db4db38eda1b626d8c6510edd36be1a780209b33128c2e585451b3136b606884189b5712ac2634da98bda17026d3c32d0041369625583330999368e2e3854905de18626d0c60d0c5a18bc2ce850b0c31367e3b78d9d8eca1b6a6cdc26d05b936660a984be9b2f14643b7873d8eca1cf26cac76d0ed5364e256857b032e138a6c8c5e70c79) (q (ReplayFast.packedGroup 6 0x1d0428c404f8cc2013a32cc65f009d195e32c804e8c9f195c02740158c9e005216ec61105b90b9630882e485bf184416f42e38c220b8a318c60d0c61111e30784468977128c25d44bd894612f225fc4a3097d3b362a98ecc97a318545e845718c2a15c26fec5511bf904fe309813e8ec718543b1422f837608ba6fdc1b91bf538862558e209bcb06e46f24dcd837e37320ccc03f0331066e01f819a833b00fc0ce41a1807e06821aac04106a918ee30a863a8c73185431c46378c2a18da31ec6150c79364630a8d90833f00fc0cf4175805a05d2310c6130c41053e258814e89c712b427140d3807a034a041c02b0105132625584c8899712ac26544e1895a138226fc4ad09bd137625684dc82e700b40b9417b805a05ea0bbc02d02ed05e60168178866f00bc19b4335805e0cd219dc02f06750ce60178338867b00bc19e4da38c16368a266c4ab0999187e309861e93b7182c4ed4eab805a3aaa263c54d098d3a9e2a98ea69c3f00fc70f4de3805e378a58ac1e703c62c52771c0a501523272770c35b0c113b7e4d288d1048e22b276ec355095e0c642e04edb87b2008276cc08301fd3b5e2b484d49dab16bc2ff4ed3807600fc11e4a3b895a065c51d4ed18a8a054c0f549db8c1e18344ed476b8bbe15cc25684fb0ed53b3e258852f02ee082a4f1c4a3094a278a766c25d1bf936b62358dac9d7f0b5475f4ecb8bbe10bc30148db8ada15a446d4443893e11042214ec981de03b43014ec78bfe1804762c0f505b53b0e2b98ec186fa0eca75fc2d300dd3aae02b801b02ed21fe2b9887e8dc71b8c3738eaa8cab182c32a4ebd9b2a1c7275dc4a50ad6175c75d4eb78a82170c0ea83011d6d3aee0bf84d49d6f15b4315c60b0c553aa60708df89a0b00bc36d4cc989461c7436084bb0506139416286008e7f170c2a086198c16186236cc4ad1475014640e860b005e131c09f80511d4e1cfc40487a30f0215042e18e6d0f761f5c0e982ed0db22f4441286551c012f462ed85708db309bc753878105da074c01784c71012170c2a0860b05f61b6239fc0511d4e207401784c7005a09e4404878105de054c754472f8d8a1abe3a686ae8e57338c5f9827f1a7d1b6e21c83f48d9700ac01783a480a3014440e852d0b7600ac01783a307e61f9c22d87ee80a300bc2638051002e00b402f813f0e7e3adc31288090f2e1f5c3d184a30ada07541808e6d03321eec1868a3b0ba609bc407817f1a0a332425b84d50e561cbc3b2874d0db61b2c70082a305ce0b1414b473f80a2005c02f873f033228ec5e88eba99fb15cc1da4bd18c4a017413c805f05b6014400b8199005a0c343cb87d70f76203c180817f19fa2f4413f8cc89d7704fc75bc8250bb611e43b14d9b83aa366a51dc4fb0bba28ea39fc02f098e1cfc4044b2d965a05f412282209bfb15cc2cd4b2d89f615bc2cb473f903a150425185e10c1600ac017813f1d6e15c441287970ada1f5c17581d504da0c0416e86df0e9a1cfc28c837907461f9c1c58387165918ae30c8dfd0c553ae623286289d6f207417d85410b8e182c3cb87d705d6075413686d985ba195632a86d89d6b0e8c3f34eb388161702756c61103aa0bf416e4eab8eee3892391c2830e461d343624ea985f2338a753c02b005a09540ec820a9d2b07ac390875b0d593a0e295859a9cf31ad436f47538eb60f343a94dbb9b7616aa736c02d1ccb09c416882929597054c5214ac1834a299255bce95009d29a60278e9500f5294e02d805f04bd15c62b88638947715bc26f44c7895614042634a29885e10524d7c74d0e4504fe09f802b005e14c41cf802b005e26bc3f349f788720fc24d7cacb156e0e3c4fb466d80661d743368086901715a4269465b8eb2196c027470d8e0604b437286948c130f24299ce6d009d04fe2d689af1cca141c293859b101614cc7418e9f09f6139425986090b72160c5658a3b0e1a17f4753806f086e03bc21f8a1d1d5a2b041ad8eb1004a28a401a8a8701ca2b2c05385270b363aac0f082551d52007c09f833914d2294c0d7827f009e39e40aa4a69956e28a45438acb0b7216b42988df703f20afc53489f7073e0a7c1c789169d63170c2a084a305260a440a882e709761864757c7210eb61d9a756ca1d004a029c2dc8355003e0c4c55b83611d5209540ba82931d570be474d8aa29d5328a401a8a8701ca066c534829f035237e2753ca8701ca2b2c05380b3015e27dc50180710066021c568c66d0eba1a346f8470d959616b474f8a3b014e180c568836701ce123c1e486ff0eb21c34215842907ee3a9c1aa831307c62ada753c5310a4e2b041fe8a2901da01bc05783b09d4b03b40374ea38456066a750c40d081e049a74fce5f1b82180a74ec7090d071d743414443888601ba6e0c0f11b811d463b287510b553a6e74d889b05d6225a74dc2ed05de238a32ec65d009d3a660968aab95561a1a74bc70b0cf31d7c33c49d788a2275a74ac6630cb1272e3488134935b11344d649c388a6113441a49b59386116c4da49ad88a611444d649c5817203224dec995130211944bb49b9930211444b445338a4e14cc2cd49b3937226cc4de844f139526ce224844b136526e64ea89b908aa2712749c24f059a1b4435c4e9193520c044684e8f9cfa26a2746c26d04de2382364c75b0d913a2e2e58e898eb61d4e3a985aa9d0f) (ReplayFast.packedGroup 6 0x174c7094fdf8ade13ec2ca4fdd9dda18a27edc26b0bb2197a20ac3530bd2105275cc5d11d713f6632d89ca9bb312b46ec4fd79b2a39327eac1db00413f4e72b87771c253f4623a80d1082d3f3e050824b00ea198c35b4fcd9c26144c16e417b838a05ea7e5c5b107ae17fc7e4c375066d3f1e30a85e704e217027e2c5650a7a0eec2c34fc383a60b727e0c4611c993efe19984c69b2f0dec6cb4fbd828606627ddc33307e51c7e38f87469f7308440b280209f6f17841688dee9f6b171c17586189c2f385c3144f198ab23c627d9c30901a53ec62f885c09f5f37641aa46758df219d21d2cf1d0a110e761d2852107391c36053870d07893eb61648fab8daa19fa7d4c359062202fc7cb83229f4f15642644fa5814e1bfc1e24dd786720cd42ab8dd69f47027c01180350172197235ec5230a6a0e821dac0f1015a391a1d7c3af07691a5e2bb863c849b196435e824c8307060c34b4fa1818e004c0c04f9f8afa14da7cec265038e07243034ec18afa3b027cdc5b107dd3e6628d852907413e5e37286809b1f16146c74f9586be196a7c9c2711ec138262f680d11c120b0a160c5eb0af6065c26f42b9858216cc15c4f91808a011c7c7c6d505953e362ee85c09f170fac2e04f8986fa0e827c3ce530cc1060e35081829f0b02ac0414f83898a0ce27c0c0b9017d1a7e33f86d5059d19a60a3817682ab012c024804d02aa1a7c33f86691eff02f400680749ef7012c024800f00263dea159c3f708890aae15982ab0b813df633280749ef701d47bccf3f017d3dde3428f758cf202fa7b9c29f028206127b8c3131bb613e419c4f6d80e23db2337c6630cdd3dbe4ca896308b226a27a3c0bd1e8e0322044c07101113db6043866f0cc601da7b5c5bd0b5e0afa2d1c5a30b4e3da67098edb9b3e0b726d7cedb1b5e10527b3c1c102ed3d9614882951ec7070c0ba4f618bc20aea723c02f1c8d18261b3848f014e18227afce9b11ea22b417489489ebb0df477a4f5b81260c32651cd5b090e328a757ceaf09713d662d282dc9eaf026c04c8c8e9eab029c04e8b6297930094014802717912aee09283ac94c72aec53184d115993d4e2a485c50c313d4676d8418844707541114ddb86da376a7a7c14102a93d360fc81749e9700bc015839e832b15e40ca84e29e9302f47a3c6790d093d162b686309e2f09ac78b4f4384fe2c127a0c1b11c853ca62a18f289e7f199c33e4f318bc23cc279ec2d11e653cee2bc85e906a6137279cc1530b9612ea79bc51705c93cd6175875c9e6709c41484f3185a2180a797c27105a20a3a796c09f00f53cae0a98282916715042a488b29e530c8425f4f2782e20a52792c6b91e471b441674f2186fa3bee2bc8efa9e3f176c31d4f1d8bba138a78dc171052d3c660b884c88e5b1cb475d4e559caa0a8a78bc4a50bae3a2278ac4e509bd3c4e32f87609c8b391409542df84de0b7a788c067066d3c3e19583ec9e1b020407f4205840a14da785c6790cad3c260b88f078ab21332782c55d1e070bdc31145338a660f1a780c08107453bfe0b282089dfb03c40374eef8bba3bba77dc35307593be627c8e3a9def0c5c19a4ef58abe02041d04ef38b9a3a2211bc2370a6d3bc637386fe9ddf13e426e84e10a3615ec774ce211dd20662776ce0b0c313bae0a381729dd3050c2644e4b84e6392c1f943258dd20c92773c1bf03313b9619186e5009d3b862aa861c9daf1d443b74ecf8aaa36aa758c1cb0a113a8e0d5865a9ce3054c6644dff8a8637fa71bc37d0aae38da72dc37d075938ee2ab83331b5538be2ad861c8c6f15f423686369c0f07040bd4e03839214226ffc3210971101e21084069beb176c6f3c57d0c6d0ebe29483ae9bb70c4c1aa4dc181ca37e2664c5cb1991106e306841a94b7183452d4dad80723b82534c02314d1366e3058eb09b2f18346cb4bb789563b3a4e2c02d1bcd202e0538e708edb01046ed4765894a3b5a3afc5ed1b591d763088d9a8eb700d44e24759894a202a3abc03f1d451d560e38dc083af009c0eb474f804e396a3a6c0ed1be91d2e2b38e068e87157c701474185fa37fa39ac60d1c5d1ca607b8bb685c3184417044b9894612e205ec0250179134e25284d282b7009c0ad4157804e055a0acc02702b105560138154864b00a4192432380520c8a193c029064d01e6011807880eb008c03a4077804601da03dc02300f5032e01a80ca819300d406440cd806a0332063c035018d030601280c0811300cc04440878066021a045c0330115060e01b8182830b00dc0c24181806e06020c3c037030d030e01280c282bb009c0ae40bf804a02fa1a1c03906850d1601c8344868300e41a0434980720d221a3c039068d18b6306862c89ab129426a471f8eca1c7a32fc76d0cbd1c6e3b687288ddb1d0c376469d8e861a72333c7430ccd1c063a187348d771d0c35d46738e8619ca37bc7430e011bd63a186f6802b1d6400a46eb8eb21baa352c7590d491a1e3ac86868cf71d6433d46e78eb21bd2358c6e70d611c1e38d87068df71c6c37d47398e9a38ea390c74d0e951b0e3ad86c28de31d6c39046e58dca1bc239bc6e50e711c4637287108e071b9438146f98dca1be238cc7190e6d1af638c86bc8d4f1c64353469f8e321a7a374c75f0dd11c5e3ae87168d431d7435045ab8eae16aa330c7550b55197e3a785aa8a33))) (q (q (ReplayFast.packedGroup 6 0x43462af83a2a19f05940a750cd83a23b42727c57b0582065c2728e4e965b2cb436c4eed9dda384a72ac5d702fe395486450cb9f6a394479a50c989ce3aea7e1c26d05d23f0a824c0df20913e362568f8c9b5f11d46d7441b894a106a52dc4a514b5109e0718426a07b06ac81e502d80ae40b2001c039000540d606f90349f970fac7e5460981ce182276ec0411db93f4e2e98fd282e30bc40b840e986d603a27b6c09f1ed93e8e24082ae8b4703647d1450f8a1e168a5dbc51d176d27160dc89c49fcf09bc7f34fe18aca3f82858c35d2161428e07090a2a18f0274043500f86ca403a811c1a52045402e2a9900aa18b037c05f43b583960ed27b8c3751ee142de05990b6a14f071485350c385ea188a823c375208d3d3e0d28f4e9e0715547814f9385a23e4a0cac5eb0329430604b80889e9b07047a64f57813a3d5a7aac0a91ea922ce29d88b28ecb173c3b2475b81ae1d6a3acc5cf0eb11d5e0dd87568e8318443a050bf8c9238ba7dec1b91f79104e01984129fe30db47f84ffd86123ff234bc5e30d2d04fe28f813e9bf7050c6fd4de5805a379285ec5810126090a7e9c2ff1fa638027f3c1d305fe0b7274bc0e31d2d3f5617b861e8ec7176c3b14137827204dc037417182e21d0c7f38fd4a177142c2868f68a17317ac2714e61838e398285bc1c103f2099a363c7510d8e0a8a500c489140141f619a907d067142d61b380a90c9d42ce2ad8622a1630fe41a050af806a037432d50ad9b5605d220bc475082d42ae29083b2a15316041d850a7898a05da074c1b701d2196a852c5530b310c8e01486eb0cb6002c1914f7b8a5614d41db41559ef60552851c27f018519b6346800d0cd9055e28d852b04110126025804902ad428600e83368d771aec349509f84e6008284ec01f02e9415e82b812c9cef15cc1be85510a6d0a9e13782a71cee0b72500c36107c60e3450083228ec7190c3b1509b8afe0c2c31c509984e6389a84bc5b10c05425604c89ca8483153c30e4239848214ac11c509389f20b02848c5550c45423e3bb862ea11b12bc2558338a11714ec7da501d817240727c0c0d71f0142261d78ddb20ce0df42bc83b2a10f1a04388842aa10b1c6427a5083a0960d52840c39120ff01c483f4da58aae369283fc09700ed41f62ab84c8a0f70c44832507980520d84721507786de01ba83ac6f9009d0ace1ee82b2842309fc1674207840e148c108507384f203027bac0f301611c2e26283f2884f109c7ba870a94032804212507186220d02837c375067141b61b88354a0d705cc7fb8176a0d3416405e506786260db419a42af81be0aba239c5e508e626b2832c35b06811a2e16686d50d15418e04b83931ed9407606b8f772039418604b8f6ca0bf14841db505d80e2025c043505b8256390416650598cf21a3c0954bd18c862f42157c0b920690aa615782a90b81415e336868c9f2b00e47ca5055828e09da829c35b078941461c98076a09f0c5419b469b8bbe17741aa4157809a07947bd81570d361a74332867d00ea003405f504d9bb6412e2bc84dea093009409a868f0d2219e432d8007017d411e2628336a08b029c04e8b649f070dd47c14fed83723fb232ec0250cb9410e01280e306ce1972807c31109a20d0a4dac553201d26ce1ea841e816300ac058806e935b15f431e49ab862e0cea1d5c3ab136626d422b845913550eae4d689b284670ea41d58536845308a41198536a0830fa47d44e6987ca04b47348424a07f3e3c32c503d806e0d7c26886590d4e061281dc02701ba00d41b58f409d2f02fc74b8424a0730a741644db980ce36e281bc3d5085e0fc2001c6f51c86000c1a05035825a37cc05f5033931a139c4c7503185a2400a817c03d007e3daa816c03b00a6090c132502b92820bfc48f4a3f942228fc53d8281141927fe04c89fe9bc337840ce5029871e028c03d502784fa038405e502581ae407605c80c6a03340645598361158d2b0680e8ac1149d408e1408f4ea04300b4015820e9ecf12ac2588f66a03f04441214a11a03e284413d8a06a03f09f413f8a42a03b06c40d58a3ca03700a40138a46a0330da41b28aaea02f405c32b4f7f8cb6195c33286791efd405e33c80c2881b0dbc20650158d120322477c8e711de0c844725003895612c48014ac3896e28c251ac08f076528ce5618a3314692b0e246848b1585404e25584b1038a05da808c3bb06422aba567cab507ce2b3a807c25d0b35378e7178de28e331c6432c440d895a12bc2068354a01b2b3c564848f1471402e12d81cb0b2d28ce2448a32a013293c50c827f1505401e25584ad00b2015c28446e386021b8c3ae5005947e12dc53e5003838605da800c5cb096e0a0a7ffc4ab095a01ac03485089ffb15f423c8d90882700d42098b5e89b313642124ffb8cb21b546e74ff99bee3fb47fbc5591b553fd613f8b529fe703bc20780d29fe30c4c19c4a018dda1c3a209c03716ea00e45c78a03082603bc207836f01a600f415b82b50562180426d8edc882700dc5ba8039171e280c5008ff10822104c2e082b502963fcc0ce81bf0bfd3fce01c8353171d3fc601b8b7500722e3c7f88dcd01a603b43034ff1856e0ac43014fef837a06727f6c14302e53fae0bb8df7038a137a773c4e31dce13727f4c4cd038a36aa7f3c557065a13327f2c55f041d3f8e059839e9fc3) (ReplayFast.packedGroup 6 0x3a4a8e7c76f1b3a1dc436187730d5e26bc2a281d304da0ba42e581531e7238040f58283237a0a1425f8365036a3aa28e6c0e51fb105fe2b5817ea3970bb40e98301239315b42ce45118ba214428e3c2bb022e0afa79bc46507a6144479b82e50ede144c318511b86fa446a6ffcdff0ee516862d086189de70f3c2e8850e9db7173c3184e4187a23bca38ac4a30a821c5439f46558caa0b8a709ce41026918ae4d78f388b3b18ac2ce85a11db51676709859d0c5547161768fe69fc30bfc7f04e7985ea0a3a110c53b0c3105fe17e8ead02fe39e411045a9838a05d2196c32d0745167e19783f28a1716a42cf85130a16195416e40439ca245ca00ac67b002a010c05e51c39ca21cfa724c5511c9147061808303122146fe173873ea37b07b405081eaa37744944644dff935e37fa8dcc0e5026a3904164492f9c7e44fc6fe8f5d0166098a46bc8d7058224ba805c2ed20153bee180862e8447021412282228e7b074439e419586a63bec0ca8e269eb318bc31685131eb10ea629a83a904853d2605c80d71e9136ee306826f1b7638028dbc5650c5d379e23c8de6a0d3037c8344ee786a23b9a8dac5d32015135e0be84d6a36710e430147198e3213da8d8c3ad235f0dbc1aa49b78a9a26da8d6c0b504cd46ae79f8f80a3530cc41fa51a78a9e191c30e51a58bb618fc6f351a388f237d28a7c4631ea3174471e42c389ca3ce20c6c0d10bda11d40498305024e453c1618191031a3d44704c0f300de0dbc1d742c3860a11d470482c3069e450a8a7c0930b0202d48a751a187aa10bc20c519f81260ec27d0c5db0c791a9634386a51f4146761b9802f007602bc730519b828240f28ccc31d07e9465e0598266a32b05fc4d14e3f8ae638fa8c9c33307e946466f980c2a31f02e432e473986f61ce28c6c54f0c45137e7078fed09bd462e457815311ed462617a9090a30f0bac47b412f84b604ba0c1c1a5030544062ab91009e53172479444d78b9e135a23bc5e508ed46162a8913c9bff17246ff4f398a8a3ce21dac03b0769372e6e5806f00760eba8c1c2f11e123c9c197909e8e47151479c81530e4546062ae86229fab15747ea51338bc644ca8bfc1c5052d430e2a790c2a2fb0bd4310517b8aaa44ba8bccd9d0e8145de0498db4a2eb1b741714ead84de3ab2234c46909313d1e05c8f46a2e7075416e50bb8bd242ea8b8c96908c2259a8b7c53522b5429612a90a4a2db0c4c19b4f379b3a1c4c79b501f8226407a8b5c08f016d45a62b983b08a7b0eec29e858aa2cf15942c34fcf83ce3f3a458c44d08b222c235dc6bb02553cde79b8446a2cb050c8535163866e0fca8b0c46f0939457e1b983f2a2bb0c741f9515b8b0229128acd15911e9194e0ec857504aa08ea216c3d5085a0fba288ce570eee1b8432983d308ca18c42888446a2b30bc445651578a6a08f20c1c1410306056285dc353083d3e1e0e98f86a01709bc17f90bb0c32402c8ab4fd383b208f27c3c5651fa507ee0f781fb0a6d3aee2528f871d75455e85d8eeca0171d842898db31c011b2e34680448b2f154c2cb41578aa21b2a098c1d31fa504be0e18157201501160978045026145563b883df1d1136c66d88eb8a2a7159475c51519bca0afa7b4c3010ada07547b4514f9c7214d411f514d9b661c728a5c2f50c3d452655580cca28f14ac106514583220aea26bc56909ad05be0b782929ff706cc7fd4f5385da3d4a789c26d1e263ed28a1c275004119062a786410c393f3614585c09bdf00b414a416f82de05a40cd463b812608e22f3c5730b31143e306850e8b57024c7614515860a37ba287c50f0b563a2472b87711f99143e28a850e8ae3359c6ab83e717e5097e0dd825e88ef11dc31d43098bce0c242b8514185e244ea89fc5511f1144f61be839ea277095489cc1d91c6534a62468d28a21f02e406b910ea26f0c2c89ac47913591d0e0ec8742a26715dc26e433d86e60cf2898c4790d2d44be017802d099944b62bf830b0c7944ae03e80fe9ccf17b473351298cf61bfa893c3051c9d449623790e6a247171430590fb879e43ea2d3c5150b4e0b7288fc4e5223d44862f082d10c09447e1628604a23b0da432d511b8b020eca88cc3690789445e2ee84dca22b00fc02084e2a22714d4105511182fe1d2a73fce7f07893a1e743812ca21f3d24063510d9be604b238dc71b0b1143ee25290fa8e3f172429e871f1bfd442e0c88f92a213023405b510785e2441604086bd1c65440e0ab8598a203007c1968fe8a1ff17ac27050fd8ab6430a87dc5d51d113c5635a8721044216240be8f14a19f09cc86750f98aee178c26f50f786e60cd287ac65b1f4943ce23689aca19f076c867420f8a4214d410750f183ba064c0a74d91805a00ac10343078afe0c1c6c850ef8166020a876c397073214da363c4a50bae05fc36350eb8bbe106238fc71f0b1143a632f871ca1cf0df471c50e586e60ce2871c5670b11438627c85dd09bd369e07f80b31db113262ab8dab1b4e132286fc4f91dde1324265836d0626155c19a508586d2421286ecde50476090c0e090d88e371c6c3a243db84ce08fa18dc31b07b53886710819aa1b7183c1e88750a1b302bc1334da782d2369a7f4c4cd1fd205ca71cc5811c71435e39d87449dff076c77f44bb935e1c8425d81e30b11435604783aea1a705442a085c30975)) (q (ReplayFast.packedGroup 6 0x3a7a567c5f90e5e17f424f4ac3959e25ca51ed195125124b62fc8a3c8e5f265439785f90bfa12b425c84b103960674292852d0a5e403480f8e388e5f1cbc2fe88d58b760fba397c4af095641bc2fc85fd095a12e425881cb033a299c496872f159e2352496c5fd0bf212bc255906f09722b3c496472f895a465238cc6b103d912e638c84b90c8e47e438c84b90c8e149428e872f0b3528ae79c914d1f851cbe25c850509ca12ac4ce87191e0a22bc2a288251052191c28e861f05ce16bc39788f71586476c75f8a2a936b12ac25891ee8eaf27c41c88aae8e5f14748a547198eae0b9c4d484ab133a15044128829136a1cbc38c84b90a4a147416882d523b617e447b859b1587091412e8259115e234c0a98f3903a23a523abc825135220a4255899d136a1cbc25c903105a20b548ed88f7158609743ab4ac38e5e26d42fc8ac2936b26d4397871909562674457918b200640428c5c2d10e5d26d639784b9136a47e2567cacf143526d629685bb0bf6192c1f78ef507551cbe4da85bd05261cba8c3c1bf03353b26297851d01f6082a397c9a9136a1cbc297851d1d92082c0408963205f114c4c54ec991ee26a4255899d0e3222bc565cf390de21d9c6d1472f936a16f4565872e9cd7461c4a54acb89722b2c4da91e6959726d42de829305f11cbe147872e958712e451ec5250a3a166a4dac5af136a181425584b10b52404c2de82f1052126d625c85250b7a14744da8ac30b3126d6016902f0b5e1494255851d0962141428385a90bee26d42cd806f14573b248fb49e18b7a0a423abcacb115d1cbe51f88f68e33481425c85af09ca1cbc300864b0c0a40bc292852d0b7a12ac28e84af0b3247dc077875723e239ac38c802f066e0a4c1d080b300de096c0dd82bb0216462c2568a4b149228f451584d1091a2782735c4ab096200b40e08e6b02e91c66292851d09ca12e42cc85830a5a12b42588719037647ca38cd00509ca40648fb82990b5e16f415d810b0e3147c625684af081e0d523abc5af09ca1cbc30285250a3a12e42cc91f7240a160c14c84ad096201b41ab837306de482c3ab810b20361c64802501b8b7a2b0e7b391f105211c660db901b1586039490780372422292c52480a709a21c62908c4b702822abc55680a72079483e51e84b714b9482e292851d09ca12e42cc85af0a5a16f425684b1057647ce0cd91f32151479e0fe91e695970bbc565472f89ca147425c85250b3212ac4ce84b913520b4439782550a820b4447b88d31296461c7da87611b6609b40ea82e28e5f0914162920511ee22bc177872f129547e6292851d0b2947de2d785bd095a12c415e87571ed52b0e5618a2aa3cf14bc28e820b04aa096c8fb44d58baa135251cc027035e3f624ecc9e1089a27623afc0a5237112e625c82d1134e28e425c85bb237e3c144d491e70bf217ec3af9201159a12b48fc8abd1bb647d28fcc97f07fa0fe4513811915a5479e4d3920115ae269c25c91bf1e0a26a4255852d0b7612b475885fd06ea3bd44b1845b07da25ca8dfc8f720064804255899d115e054c52785f914a128e625c89a7095628e43268f0505a240c42fc899d240222bc808c8f702a6293a51cc4b9134e480451c8ad695ab054c4574a39932a12ac4ce852d0b7614742568eb10bfa0dd41f68973202246fa25cc5af0b7a47e425c91e705760afc905810b132a28e4240811915a948365288a8504fe286a905c51d0c3a12bc25585af236641bc296851d073626a44b9845b12c53c0625584ad1167019c0328508897347e425584b9095a192427289a70a5a14744ce89a3132a14e42b188b31e021bc43a48587077646fa780cf05115e12ac4ce851d0c463ce417a88f6916712ac8fc85f70b7612bc1f7906e897312ac8fc85f709ca16f42588f010b5226a4459899d115e170c8fa831d09721bc43b38da30e7e23dc173828ea3eb14b42dd851d07da25cc22d91bf8736258a780c9a9134e47e48fa84ab0bee14b42dd851d0a7626748df83ed12e6116c7808962a37f170c272852f0956147425691bea41312b44d151bf863a0dd425c85090de207143b391bf041147d625684ab23f2149429681c91c0647d41b883b0a40f0dcc8465201895612b4900899ca407234c12388aea3f7117c4c551f98b7a481490191fb149e47e44578153052623da902c4ab1339480e4d384ad2403139c4d151ff8b0a29d28f6c5af0a4a14b42de85b5095a47b28fcc5af0a4a14b42de85b5095a3c148f6c6010c0a47e4326844123d947f625b899c8e3f139c38f51fb805a40bc70d51f98b5e180430284330c9947de2d785bd095a12c40cd91c6a3eb02bc13291f38b5e16f4118822d057547c625584b103ee47be0e08174a3db124476e83ac8e5f09b42e581d302a63b443978282a3d7003486251e98c060ddc70151e78b5e12ac25681bf0c0647961bb8508a3c7027c8f0c0df025531de63b8b0d03ca325a8efc8c9048e228a855c51b2155361e246848b1b0d477621785fe9b53450c6d451db8a0a141c037505f8a36417a1dbc57d06fa0eda8ecc573008200ec8ebc37d0761475615c82768bc715dc2f19114a3a715cc2908594883b38e420e473d89f6445a060c5490e79004e060801302b13ba6870855909f23ba23f7c7ef0fe201ba82bc07120ad47461c89060a0ef010483b4f4b8a6a148c7a54e938366) (ReplayFast.packedGroup 6 0x297452380fd13e2141607c8a8f03d2408a07ec0fd0a0a1624547480b955e12ac25880a9013a028c0538a6f13fa27c451880fd1e9a14145478a470b13078481141bd87c62abc0de8e1f0b1202a404e8a6f045a27f22c4c589147a0ac451180d7110e0a640128e430d1240922c4c1bd1c3e084c2c486890ce6202c537822d011627f2405ca3d035a279a35bc299204905de34281770b13273451e4177804a297401b880b02ee288c06b89d307c6195c55780a313e216f425584b10152029c5378a31038e3d3407e80f11b8d0f8e5578367203217f4558417782ee045c55241779016297417d858904260f8c10b89fd14de02bc35b91c102ed1ade0e38bd104c9162652e86b70b1229bc0d38aaf01522ad4127892d8b0a17e45594589956a071c076880b14ba00dc01285f90b122acc16d85fb03562ac40718657155e16f425584b1014e028c51889f11e9a370a405ca5d0d460a6449682ad10162acc0d589d7030205044f3d031148d275e552821f022a27f24e9c1ab10162aca496c2990d0a24b24e6c2b1053224b68128a2291a700dc0d58656910f00dc01a8a5d0562288a405c5f915691aee00780748b1312ac25683570b1212e4559458986ae3a541af850ba3e22ab2282c52d0a3a0e6c7c244b98392164c28444a1936a078403a449583520a7c0c043e3895a12c4109821f034229721efc0e5014a1aec125425190123ce43c041778a0a09440bb82fb0972234c1ef85250a5e12b46df8f6704750f7e1ef8251101612540bb84b90a5e12ac28e84ad0962142c14d83e31486295c6f0888687c7094447b894b0a0a05dc17d88d307be0f8c25c85250a5e147417c84a10476082c39780812012274c7b744a187be26a4255899d0a82094425088f68a170f7c4d484ab133a1504128880b11ee12e44a5850502ee0bec46983e314f60be428584a1848a09544d3908b1c321282285c5250a5e12ac28e84ad096212bc11d820b033a1cbc040806d15060cdc8024505892a14140bb4251892a05dc128850585fa252a128c8d307be05dc17d84b90a4a14bc25685051b7e08ec12189b504aa0944129803b13ce275c2fb8fff1c8e47d44d4450587c616f414943df87c616bc2de84ab09623c1428283df0c0216a4149450592960f7c0bb849505fa3c1417d83e30a4a14bc2de84ab11a6191c86e8e7887bf0f7c24ac4b9125105de25c8929092a05dc46944a1895a268c900850482ef12b44d185d70956267449689a90b86150430589cd048a05dc17384a1129609bc39f87690ece1d843908e891b66142c16e81d3115e09544d392010b11279e1f185af095612b48f4860093b312b425881bb0339275e1f191ec939b27644e688f707c612e42de89d70525279606189e180720d7c78549d984f22734496817709720be476489d78a4a14bc2568dbf1489274e27283e30b5e4804300864b134d273624a88d2925b05dc17a83df895a268c2eb88f70a3a18742588f05095605e42dd84a104d6267445788870b96191c4f389a72402293c79c85f70e3a29341f7865f07be25ca397c4ad096206fc0ce4177a4121cbc0bb488791ee2b544ce417787c616f414888f707c612e4256817714ae36fc51f417787c629ec14f8a2104f20f8c53d85af095612c4508901302ee2a7403684d1152647c4302472f8e5e202c78288f7115e0ba44a5480b9cd626a2397c3e313c114162b18588892b12e425684b104260684186872f14b10f8e28283e31016125444384391da9125640584b9147a14144f28ac107c612ac257892d240e423419d8ff106ae192c4e98a65149e2b3401b8027158e0e0c23d85250a5a0eb424a8a3701ce029c87a492d8b7617ec1f74893a406269a443d2071da9202e40584b9110e01ac03682db1e0a16f425584b105ea3d92443c80b1e0a0f8c6f188870c8e24b2443c3e3101612ac25790fd066d202e4d485050a4a14744058ac307c6202c1b99207097228f428285af0b7a16d4256864d085e3b7452889d89017141476a83e30956202c46a8ff0901748243268893097228f42828a63139a28b41ae80390b0612e451e850513ca2b041f185250a5a16f4255851d095e16640e3880b00d60b6c46a833b07060e844438dc313ad221e073848f014e221c739480b805e12ac257908d066e1d541ee83831016275a516cac709a229824ebca2d09a228da4e6c8d5157212244eb89cc91270f8c25c8a3d0a0a12ac25684af00b20104449833714a247643264a5194a22b5a4f2c5af0b7a0f8c56783730b6a12b490384b9038610bc76e84391fde12c425581751e0a28f42828ad714ce2afc26889d913c92b3e7f78acea0070fbc8464fef838617ec25884ab02ea0f8c29685bb095612bc1f78ef506753a561b2836b156128f625684b11fdd0f8e1f18e950c963a542dd85fb07e228f41d58f018a5a14741cd4e958a0a14741f185250b292b3e2828ed4958717ec2ca4a5194ce134455f4a3d8c8e0f8e25884ab07c6070c0ba8f05200609e428289d31566286456b864d0bf611ec566836301c60f9c84380c293a748044d343e393a628f44d385050bf648045598acd07c625ca51ec5bb0bf60fb24e9c50509562b5c55a91fd14a124b68df89a68e5f28f446945058a0a401c78081cb1ffe391c2dd872f13ee17e42fe8ac28a0b1414292852d13a5141649685050bf2072c2d78acf104a)))) (q (q (ReplayFast.packedGroup 6 0x1f4a126c06100ba017c02d87ee811301c404b824d011108fe22e83070bae01bc017823f0752216c81b845d060e219443c845f1a0a22221d4c5d700de0ea43fa84650ff10f6e251873b0d563b421d4c093047e0c142eb806f08ba0344093802f027640dc4238461109508fe11f80d1060a11740498127027611741d485d700de0c1c1ed888710850f6e3fc8461089e20ca1d4c23f0bae01bc0688305005600bc22e858101264614093802d01f23d2c3a183da847f175c037823f0e3e117418383a910861194417471f905a0ea622e90e6847f175c037823f08ba38e4290912e847f0c142eb806f0032117418383a906aa221c2c080931ef608fc122892d08ca21ac4378cfd0ad21c7c439492d889e2172443c44f10f10ea6182845d0af6364c0cb83a91c711c56015802f07391b2e17b81d90aba4082294c03f007614d429482428baf010401f803b08ba16047bd830504850f2e1b6916c870b09fc5f8433b8bae3aea116c52d0a3a0e8a07ec5d304de3cda022c4810089021649680fd010a47841e540fd8d1e03f4365920707ba0f2c0428679045a0cec1c186951f021c541c2848d14491c56116808513da120408c89f48d2b198c33c91eb00ed08b611680fd067614b428e83a1125a24d438a8695158e29cc44381b315051a5638a822d0d2a26d40db81b514d51a561b4835f1572010434a49b5925a03f436583cb240e0f748248084910f221c01c835b079603f4365920707ba142c1c28a26910f0f2c07e86cb240e0f741b98085157a10348f888868e2b1b2c2fd8ac9095a03f43659207085e376c28e85fb087203d4292822d126a166419d852d07420dcc017871513be01fc6e88a50926b1b2c2fe892d01fa1b2c9038373095612b44e38509085e068c0e28ddb126a02141e580df01fa1b2c90383dd026a4124347835b0cf226d249ac3cb1502292c0de8934938f08b436585250a3a17dc2cd49b5879603f4365920707ba29248518a7e926b24b404283cb01be04d2496c22d010a029c0528a708e5f029409a46958e5e03f21e5c0fd0d96481c256892d01fa0cec1c18085045a282c0528a15142e0d6c246893507961c0c34a851d0a5a0e8409a80d9070a281249ac22d0d96282c2c28a1b0bee2862116c0fd067614b428e822d074124b62178dda910f2b4c7d18a26845b03ec05980fd0d960dcc01785250a5a08b48ce89c71cc108b604289cd091a08b225cc35b1c8508b6042892d01be12c42558f4d01fa1b2c51f920707ba030c33f86d5139a08b433e888706e62a045258481035e0b245628ac90532103425c89d9136a2ae4563858986be390a116c6cb010a011c0538935150208b4164848114c20a6c5628aa7081a16224e6c0fd0d96481c1ee892d010a037c25884ab1e9a28fc06186790d1e011249bd10d018524b607e86cb096212ac7a6888701660dcc042802f142e1234053892d007a03bc8f88e6100de285450681a300720d6c8e6492d810a285c053848d096212ac7a68a07140a24b48fb8a3f141a27640d78a09053e46e2496c08501b203f43658a17091a02cc19d838306e600bc7308041142a0d6c49647578396391a212c367078a39bc21244d987fa1362365c0fd0eae149429689370d951d5e3ab80fc936b00e401b8a5e926f0db41d84935814e27fa496c70d142d221e0128027140d1626292852d1575021604281030b1203f225cc4ab095a12e2042c0fd010a1d5c4fc480b8bee0fba3abc03b0e5f12bc258802f00411c568ff8ad68d9716ec801466f81ae3d1a042c0fd010a1626292852d0b120ec2304c66700e91626292852d0b7612ac7f883b3081a0fba285c0d7231d1416292852d07610cee2dd84ab095e0cec19b837307dd128656b91ff15910e1601e8588849b19bc03a421b8a5a14941d942158d061b2a108ce7f20fd03f6509821101fa29f40d981af14de406c5234211955e03f453e80e10422288c05c821513e2086c05e867d09421a74054880b14de29748fb89d8843703f453e84ab096209e413f827d148e2a3c1018178842b084451180b9006a2abc07e8a7d01c200944f585250956147425880a3094202f413c827f04fa291c80d8df7202605e45378a5d1ed62acc80c859903c23c1414f858514d224d41268937070a086c10a8714894302e401a8aaf01fa29f40708025095a12bc33b867d0d06390c1ab901906b62ab41aa83f701960a6414f872f14b9084655780fd14fa0384012803d0422128408a89fd0066195c331858913e21d5c83f44a1813a029c4fe8109146108b60dd822d1c3d08461ab836706b6142c55841bd8d221b4407081af042105de038807481fb03f453781bd14ba009401b81a702ee28c455784a10c122ac42fd8ab4894324b455a43e3872201ea0bbc0fd14de05dc34c81bd14ba202c33183e301ee27c21f1c07307c61d5c03d43e3895612c40f081e51ec6291a07ec1770d3206f452e880b0cc603f44fe888713e201c41f18a3100ea07844da8505148d0f8e07e89fd110e27c403881770d3206f452e880b006e0f8c331802501be128452381a50cb619c4043488781f612c42558f4d148e06f452e81770d322a3c81181e10a5a14741cd90ee81fb00ec07e85898056386a07ec025037a29740bb86991016162452381a507c600dc07e8a3101be196c3488df113e1162601d802d1c3503f60bb8699037a) (q (ReplayFast.packedGroup 6 0x7442b683011f860e2436f85cf0d6a2cb4407438984da3da21bcd17b03c20064015802d005e294c3d188090a8a054c1ed8b0f199e0de41c48eb48baf175c285918d1039175e28585d710391b2e285881c8baf0bdc3c042f38032016c02f82f304ca36422a3c2f71b210e1613d83848a330bac1d4450b8e2a101c3f343a986020ea21c5ce6d0f750e1e1c383930e321462177c2ef0a8e1c74393873b0d620e2c0f6440788a61fe21f0c56f0e790ea60ea91c8860f0bb42ce42c386023cd2151c3790745093600c879682af055c3f3423f84d621e2107c5d3041d08868e78e4c80330a8c11f824d1d4e076473680190e3e1eec40b87d7103a3f84705822085471b2c1264221854600ac016822108b60b9c7f287e6849b08fc73680190e3e1e043dd82a3049a20743eb85d3201509363c0823f0032016c015802f00be45ec404824d21fa1f9c161832103d2078c59a8b1b0c8e099a126c23f1cda1eec3eb826f0e3e0bfc00c82a30f0204c477985650fea09343b58816854717242e2880922f62072126c71f0ad2159411f90c3112108fe00c802d005e1e8c126823f101245ec2668557103a116c3f3423f8f02054c11f881d05460b0e00c802d005e1f9c1908ceb0c92191c40085d7102d08fe3c081530966128c00c871f00ba016c02f806105de1cfc3b487670ec226bc3618d9504a2366427282c30f7608fc160892c8587173430685d304d6197c1f082848547006485f87f908922002126c24d0e2a1f9a126c24d0d962072126c45b0031083e0e98dba80330a8c12682c3103a00640179037060e101c29d83a91cda083c1738e9b03b240842ac8808841f341430c85c70f5e11343d64019860e00bc81b8e6d0a820ea439f83f507e616fc25d801900c20d54173802b005a3a6c0ec820f2042146c8cf44bb8582065c2fe83051ec10ea602f805d00b6018411f871f0ed21d843908d951c9a0ea425d85651ea246dc3c482fb03b2393a25dca3b102d0ea638f878f10c63a9c7a88890860f00bc81b805f00ba016c030823f0e3e00ac18384bb1c9a218c2e88f510c5222448c2883908a60ea225dce6d0ede194443543078a9239b402f805d00b6018411f871f1476424c16084e5060e1dcc3b786511b461edc3da85650b8612ec39f4307860e2b2c3db8f510f550c1e4458f5110c10b0e12682a31cda017c02e805b00c208fc38f87a910ae0c1c3c38da30ed21d844d78d951c9a214484982c10586213a183c2a3049a215c1838e6d0f52171c02f805d00b6018411f871f03b23a9c42985650a7618647ee87690ec2173c3908d9510a226d431743079cda1ea417587da849b0a8c183824d094639b402f805d00b6018411f871f005e40dc4438d050a1620cc41687a7105e172c3a88e4d229e20e451d883a8ea30f4c38f85d11cda1e9c30687711d1209b43ec450b9a0a00bc81b850b10be112c42e450b9a0a128c736871f0a161ebc43385cb0ea215942b48883147622023a8c3d31cda1ebc38f85d100be017402d8061047e183431487711d1209b43f0450b8e3e17442a1805f00ba016c030823f08960ea431487730e42469c43983bb0b0e139427382c110dd0ea638f85650ad221cc51d886e860f45ec02e805b00be018442788871cf620dc682844b10f90a8e151824d060e0ea42854307805a1f2c1838da50f7e114c3e2450b849a0a8c2858809005e131c40b450b805a00bc3a8850b111e3c1c3c9450b8a1620223a8c71f103a1d447f087d68ea31c7c3b78d9d238a1f5a285c02f005a369426685590f0a114c3c54407805a00bc3c684c7099a15643c843f1806a142a151c05d00b6017c03082a31a0a1fba151c2a3049a0fc43e387c508961efc443844d0fa50fc6400871f0ba618341f8876f080e1d4444387f908961f9a3a8c87508961c5441f4407894600bc2e1873f089a0b9c1f983cd0b7e1d446f7826b0f590fc638f802f206e1f0c38f8e590fad0a8e02e805b00be018415187cd0fde1d846ca802f206e1df41f885dd0af61c7c2e982c50ece1c143e7845d0e6a18a414e8565102e1cf427d833f0c0a101c3fa47cf8ec2365401790370efa0fc402e80d30f9e1c7c01790370f851f3e38f85d3005e1d846ca802d0e6a18a414e8565102e315461684fb096e319a3e6cd0504990a8e1268d050e3e1df42e9802f206e1d846ca83f10546205c2b287c30c510fc638f83f10f871f0c42f846110b90fc638f8e591c9a1f8a151c77d0546017401787611b661c7c015802d00be177427d91850f9a108430283f10b7e371c1738fe70fc21f6422587dc8f9b00ac01791850f9a00bc81b885f10ba112c41647cd8aea1cf419f871f0ba61d9c38287c308060f4c3fc47c388c61194433477d805e40dc3b08d950e3e00ac3e189cd0f9e46143df89c70ad21f342ee84fb0efa1f1c22587c48efb10e432585fe854700bc81b87611b2a1c7c151877d0f863a9c3e789cd8aca271e75c87c485471d846ca87670d921c7c2e987d705fe3f841378e25054605f44e38ea7102d271e3c886d90f1d21ae6d187a28f1b21ac3c649b585f6393a49ac5d31b7524b6726880e911340046cc4887805600bc2ad913c90f3128c745486b9d4e222a432c44d0ff1216e63682811931212e2df83f2908f16c41f9484383621d0e1b285a28e3f20942ed91368baf0eec67343a9a2f62022183c7cb22f6) (ReplayFast.packedGroup 6 0x64485e47ef84da21e23f6ca3b1cf91f86231846513a90d460cb83508f171e2c3c787d5a2be0fba3c5c137225601ba0f1c78b002b114422d89568017078c13d88968013002c0048007000a00547be477f804602847214133853a04cc55587848a1b0bac2864775a38222e417f88bc8e93257c12388c28e4f1924770472589561702370c29d0199169604b8e8721810d462bc90b906a2024c182824303ba0082289c3011e890a3e0e0828e8837174c2ef842f1d960f5426382c509ca0a94062841a85cb11843ba862d08c21dd431784610eea1bec8db844d0e4e267c2b685130ba2174c2d286e105ca1c92393c749234e1dd423087268e93469c23087750df62682393c62d0c5e1cd42e887268e7317741f084fb067e17fc21084028e4f15b427d876b11ad1c9646089151c62253a37dc5691db506562f58579222a0652358c37d1fc602bc6ed83b08b0f091c871455d8c1e1ce225fc48b091232d21cac4bf0ffe20343f791a7102a0e544038ee10c7e208c2ae8e4d0ee61c842c384e50d6214fc781877e8d63459c1dd87e50faa1fdc22487ec8b0f1fdc224844b0fda38ec3f2455d88c21fda1cad1a7102a008c01380290a721f8439287270df61ac42c3861d0c4215742ad82e70efe1f940f683bb0a2e0e522c3d1a7102a1f8437887490e3a365427385390ac618fc2c3882308fe39323f7c81b089a1fda3eace3b066617dc1fa44bf8faa1fdc25f84510fd912fe22987e5101a12fc21687f2897f12fc3b887ef04a2208a25fc6f1097e38dc40344bf804e00a42a084be8fdf15a475c47e783860b6a3eac80d10361f543248fd50efd1f563248023004e469c40a853f0c423b8417388070fc21c9c35881ed03a61f523f0c5390fc11f8e8ab90a88d7f1cdc35f47e1804e00a427384bc897f170c25f47dd803e051487683368fb724e417588e48aab155430e85f91d9d1f6614f910e8faf408c140869d0cfa01da00bc0171c351f4e00b91da826f005c09b47cf802e41da3e6c0171b51065600b8194831b005c0c647cb802e38223e3c01723051f1600b8dca8f87005c8a144c9802e13223dfc0171b4d1eee00b909882e3005c0b847b7802e427a3dac0171f711ebe00b8dae8f5b005c72547ab802e2eda3d4c0171db1110e00b84428f4f005c75f47a3802e3a7a3cbc0171cbd1d5600b87548f27005c7134791802e38723c7c0171c551e3600b8dd08043005c010406f802e01ba26cc0dd09b11e2e4b3845312a51e2659581e519c51e1e2dd915d0109066e2bf857703351e1606d80c6802b009400a44838072120a02dc36700b51e063078e408d2b027c34a40c18c1603022ebc0390bad064e23a81928efb0df451a47779f9626aa03bc0d700ed1d461ac90708e7b42346eb47238b961c8a39dc03f2059136e00b83770392397a191d0c7090e3a1a03bc0b9017900661c783230cca01dc0028011003112e626d8edc8907029c25c408781ae02e420080872029016e241805a8a1b19446ce826d1f6a143416e462b8c561dca38fc55b1bb11c6638c844d0892216238cc84908ae21da38ac3d5085e0fba37ac51b0a420ec2365cee10bee3b3a31cc489197518de042831d1e01186e74084288baf0d7c0bf40878ce61bd4043801106810b26070827f059116c61888359064d15ae1698f608a9b1784302454787aa177c514450b802e16c42ff909703963bf20c9c0170b0217a41a984e322ee064c71344cd804a008c57144c78bbe47720f5c53f03a2091c0f5440785d2074c1368761071736cc171417f804e3d020abc01700de39840e4860080bf15ec84990e11fda437a02dc0e307f610a474e875a80a3005c01e8ea4805f0274045402d853a4092015c017052216fc725401980520e3c1b08ee4802f00bc028802b0032005c02f8e6d03321f5c0ab88250f2e1eec2ed826f05fa00b41628e55101e43e42fc8de6805b1f5c00c879700a239b43dd805b005e00b414b82e723863ab20abc05b102e101c0ab402f8fae0144017817f1e1220220bfc02d005e05fc266880882ff1e0402d82ed00a239b4016802f1012132c2a684f902fe205a177c2472199014601580511049093617e90ca80a3014440b805b0f460bbc126853b05f6432c3eb42ef8bb6016c8798865100109462ed80618c8a18da028c0510f45016e030881c80a3018440e81570056016c126882500be006400b81990db2182c01784c700c2190c2ed80511d8e154c2728809101e1e0412884a302a615ac0e882ee86133f0c0a98db31991016e02d864306110e1668d8b2303d233520bfc0190f2e1e0412380190f2e203c3eb87bb03aa05fa1bcc6390a361872179c5cb1e55018602d863f234501761c28d3d05022fa202dc8250057093401583010fad00ae126838b0d96017440b801900b6017c132856d0c4a1834015802d00c21e040e8824705e639b43eb87bb061a04c458c8ccc85e720048bd8809102e006402d805f04ca00b43d1815319aa0bcc85987e707763342179c2e70c360de2030c24d07161b2c02e8801102e006402d805f04ca0bcc6c887a305ce1f5c3ae8e570eee46dc23087f880bb45ec40488170032016c02f826500ba00bc0308d05217e19243f787e70642348c12385470f010f6e32486208717142c40e838b05ce46321c5c6470bae09342b683db0f461f5c098838a87b71f5c2a7824d0bae))) (q (q (ReplayFast.packedGroup 6 0xfc24ebc35f07e1275618c83f289b300d426c49d3914e091c46649cd80e222fa4e3c7b70042050c14a49b581b2039c5d4494f9baa330c65b835d106d085e867878e837b3f1c069413581be46448f1402b929e03e409a8585037a085c4a780f305220a5c2df87d5136a025404d80a117062c9401d80b1005605ac04149b5837a04d42c28d3b129e03dc59281e7052209c42d98be707ba254462188bf00e2040c5c1494f826a16140de8be704f20f7464e8ee3126f037c82c80c28b1300e42c4488b914a091c465472f889a2322366c0df018637cc397460981be24da002c0e306d6030c445867d000a182234fc0a501422c12216caf1160e0b3e1b283f0842f3e6c30241bd87ba06f413c8135036a24c20dec1bd026a161412282cf042e214a167c42d01f210b40de8135036a161413c82910b6609c45f7821715d6079c4a88ba701b60b3c367866309bb01d40388103169d10b60de81350b0a2ef20b7c7150c9a176c302843f023225447d9912d238e1a5c0b78814842f03dc5de41bd84f204d405280e5025603940da81bc8303039489a812b0c9a1a445fc86d1207104d60c08135193e029410b421981f62c9c26e8f2c842f0f745f480df04f21b3209ac13501b606cc0c0827907ba10b406d81b3043226ac10b442d977e086634f8f80842f036c0d9872f037b3c8c3484135836609e41ee893103022eac5df8219026a02940d98279037a085a10cc5bf04e2253c1f741358302086409a829305e2379471d8bbf01ca02940d9842d177e26ae2468c06885b200c3ff89591fb20ee460341bd853246e42408119181904d613c847b085a04d42df828b07de26ac138843b01c2034c6118c2f037a1cba4d5c1b317562efc05291b905321d7e07780d2826b1d7c09a82928ebf11ec0d9827907ba1d7c070892d018619e4347872f1846321414d811719591d7e23d81b304f22f545d58bbf014a46e414d811717ed04d623d81b304f20f7409a80e1125a030c14c86770cf23ef4742868f04261cbc61180fb161604548608b6a826b06cc5d58bbf014a03948dc813505321a347de8e85042603ec08a8aed21822d4210cc18104f20f7410c8c9f17d2029406f86cd818619e43478135091a353210cc2910302086436680db036609e41ee84950ebe00944968f81053e19f46428d0d0906343a3afcbbf180e12340d98bd5177e0a7c3af49518c0a253e21f842f01a51b3613c81b30432253c366449580821252366c29104e22eac10bcbd5048a045c08a8bf7042e26aa10cc29104e216cc14b803f043112562df849489bb0e446a64181830209c407c8290830303e40c0803f05220a5c2d982198b7e09cc6fd8dbf0432137224ac3f306261eda10cc3f3062600820c0c219092a34041ee8be9048a242c0c081051a8506060c080f91a7912561ee8219092a3e0433f86d501b609144858279059d12565ea8219048a242c13c8495020a2fda24ac49501f22fc20c0cf810cee1a8415082170302003c07b8b2703ce028445f449581b60a7c6e786cd0d42085c24a800f01ee3f3c576421992a22fa45d5821912a22eac138810b1ec108665ea824502122d4410c89ab02162fda4d5c2fb053608e445c495192a204046224951848a242c13c894f87ba24c6070869f018524b60708fad018520de5df83f1184520ce46086648b3320dc41945278c2a149c28f86130c9a17dc2cc49159d0a4172489c03700662d82485c90b122606d40d38d009227242c67a81ab1a29242e0d481b7036633e2482c1ab036e31ea481cc850352327a480c27d0502335a47ecf970b6123660728a3891af03bc3e748c1836e4472043c35b010d22fe8d5807480172f9c5f78bcb00162f6a45dc8bb07220e3459a48bb9af60e4c59e48098c7e20223c4c3e907e10e161c28b150f111d062e490da8b430cbc26542dd85da074c2a485a105b91cb64a48741124d0c1e0e98306880f101c6d146eb8a92472a35dc72d1c51056e03b867d0cce1a740ae815b008e1aea000c38d06c2028c1e286ff0dfa1bac331800120a122460a28172911f06dc01280e11f29004e070827f0025222e0128f7e9113131484e9046910f035c8204883828608bc01f8375098a37940fd8791209d109e1fe80b9084d2206079844490fb182c789487588de21ce21c84988a17142c1f7486f894609b430885d521d21fe2435c581233d219e136865f1ce121960a5819c90c703840728b9a90c3367c7f3485f81b2169242ec3670855215e057806e90a7214c57580a117b5214e05180a915cd21464288aeb014e2b8a428c0a3013e2ef2427c4c502f520fe2bc84de907700fc0df806e9073046c1d9430984da0ba41844837906e118423188fc906f240c23288fe9067242c482845f1201181e17486068e3706dc0728e13059d134e38d84d2905f177c8d0482da39e453a181cb9321822cf217ec30312a224c417e88d8860720b445f8303122520b618082ff1175137e2ee84f909bd181e1368a2b1f86139436f86dd0c0e26bc36182c5111109de00f8276904b01b403484449047171c17591b4903b0a4414b85b304e616a4300481799ba34e413f8bec902b3e4c6f28e64901f11ac24d480d85a21802404c0f90c41201e7fa8b7087db17041f6831d0109200603182da8ff3139c79c47f597da2f8c14d8bce8f2707140e58292832338e418285350f26) (ReplayFast.packedGroup 6 0x1e4c2c1850907ae411c7cd8603026a0bd443a864d0aee0df48988479107104d614b82910b7e09cc1f984c50b5102c62f180208093325c024808d891a34ba024cb81192e2f8404c8608800b160c1228005011a072c2f985fd0092026e17883ef07ea16fc1eb8375052a3c9c8238509010238cc2af852b222a1ed2024c09b011a00142fe804922fa160c1fa837501623b7c385850b027a222c22691de8163023416880050bfa0fbc16c871501360fd41da83750be6072c02482450b0602c43bb84f9213604d2125c989089625820c0c1810473116422689568303256409cc453130104d66ed81391b7a45bc0c040b187ea0dd41f785bf066614242bd84c101621af411e8de51b89026e09a85bf011a00142fe804907ea026c1788f2701fe02043bb409b809245f40468239000a17f409a83f506ea0c742df82d9039613942c183e311163b7c385853b00de12fc173824b13a6464c04d44bf81fe0a5403f888887c7023400285fd026a0fd416c83d50b7616fc2db85f3048a160c124828d097e13846ed85812212467c1f1875689c316fc26090f10f1d12fe2db85bf0b7617f41fa80fb04930dd407f8295098a3ac47b2857b0fb908e6002808d0bfa012424f4135811a00142fe83ee81371164124408d826a16fc14882f1000a0a4c024917d09ca0234385809b02d21e3a046c4bf026a16fc21f80050f260a4c1bb82450b0608e4029808d0f1e05140b48143047a15ec4594239848a20ec037803b047104d633580f902690676149819d11120c3628f85310741092e39f85c31d5d04d633582f1097e0124002827907ba160c09a85f10f3606741388de711260c343ba8d4509ba2fe2124c7491161079e3a4889c833b17c41bb87931f1a1c9428441358e0619ac1788005097e0ddc024917d048a09e41ee85830f0e0fcc40e843f1d9617c484d879b1f623f3413880d30fe6092c0ce83cb209e0cdc00e8135037e060631d8f5b215104d63cd82130b061424037857b09c6025404685371bbe04d40f384e0826b09142c1824918ee06044988135165106065f58181175906761398271048a13e4281832f033a1edc01d8053047308e408f87c48fe73eec3f987ac903b03ec335480b80a61eda3f9c057098214223cdca1d09ba2a1a381c439097d19ae00284bf06ee09142c18291052e16cc0e287030cd63c6c28481370e9f007488a852b1c66458a385c79b048e1e0a381c0ff000a12fc1bb8297038a19ac78d843f010201f4366c06f003a458a335c00500920a5c385881c89c32fac6238b29139a2e1a0f3c1b303ce036c43144dd836624c2260c57b222912fe024909707dd012600285f9000a17dc02443e38a6a3b4a125c4c10ac1012602482f105ea0014272824507de0fd42df82930f2613146f28175028a456c04dc5830135079e792824a82ab16fc3d6409b9dbe366c4e94049800a0a442df880a8057038c244885c801f01041b6806e800b00ac0aa80f107ba03e407b8005001e16140da8c09167a358405081e7020231841f888bf06ae0d7c27780711b0201245c9804119e602b40e1806e801f09e45a18c0f014236346b5839103ce01ec332867b00ee04046344005805617ec1f1800f0b0a055408080f701f20f741f78f9b07ea0f5c1ea8005013602840818ade800b06d413c84bf000a0fc41b5835f1afa01044e3904c800b31740028afa897f06d425f83f106d6356c0f38b36897f2bec0f38c4887c7003c0da858502aa00ac08080f701f209145f78aeb03ce17ec07b8aeb00462e9c4298c0306d642bc33284dc801f00ac2fd800e86530ee41e08958801f00ac0aa800f09c2040407b80f904f20f744ec867d0d02199c3888329006a02e425f83e3167e122433543e381520f8a335c0d710ba2cfa25fc0a90492410c59f81e71ac90ca60548c4b15fa079c25f400f89c203dc07c80f104f20f7459d8d5f020202840f38c5f1f0222fc33e800f00e2199c34e874f172201ec678803b015a0e4c0e1806f1af20d5c19483f1138e069c68744e181ee03e4122885315da2fc460381e7072201ec33587030bf6302c1b38489078905560aa8cc7014a09e41ee84e10d9a161449b8c088d9b12346c644e1998e13842c286cd1811138666386cd181d136605b806e897f0f8c57e415582aa17ec015442783860a520aac4e1005612fc07f828d07ea091413c83dd05ae0b644f687f31bd205542c28cb518422ef42138cb882ab279c0aa84d88fe702943f98585036a279406f894f018619f462c8d7d207633b24f6c04106da45ac03749e595d6300c4da8ba70046122c1b580351ce91fce4fc86cd09b113861f783d513ea00aa26cc9e7180e2efc5d58c0b179a26d41b389f9006a009c0d68e74897f03ec1f783d713d613642c283ef07aa3e6c1fa904d09c200ac13c83dd13ea27c43f984bf129e308464189ed1971253e01281b5014a037c4f244bf897e35f226cc9e707de0f547cd83f5209a00ac13c83dd13ea253c26c86cd13f312342458d8489b3301c24684d893eb03b416880d28fe71b343f949f197a6300c5d38bff13db0ff426889788fe7308465a8de9197202e41fe8e9689b3301c5d58c0b17aa30041b381a707fa1fcc26c49eb807e271a4f3c0a5015232f24efc0c300ee038c63249d9818601dc0718c6283cb0b5c03740cb8172032a0aacc7518462c2c0d681e502aa)) (q (ReplayFast.packedGroup 6 0x9cc14587ad0f6e0fcc0e685a1062a0c4c2b09133034215fc11b41bd80ae1e1c13081c1033a16e42df87ad0f6e0fcc2d083150ac208a20b4c19900ce08f40938249087203fc00282790b0606f40b44249847a049c04881c7033a16cc1388950847b049c0338005047a09221d8c4bf0ad61422124c06900ca015c036827907ba01240ce85b302ad08f60338439024e068c0338091000a09e41ee85fb076208f42d482488763066407f858305ea193403385ef0e2a049c0488261037606742bf85bf07e641348968635048614d41d8456b8146027456d45099612025c5b444bf813e029c04c8ade82c3067402b85fb0a4e17bc14985c102c21e3a0ccc12701f606620dec2f500d21e1c3268715037a034c7d985bf1cca06e42b5419980ca015c09e81550f51049e0338091000a0f742c1819901fe049c25f811521b2138e5f082791a5e325c62080a709c601da25fc03b0122001413c83dd0bf610fc21e811500de02540578249097e323c64a8c151bd605ba25fc279000a024421e843f007601bc04a80af0a120922181cd2d0b123492124cbdf176608d438d8bd6824f0664002827907ba049c25f804904f2160c1308267012a09242eb8249042609e41ee80df018619dc7428609091a0c0a124cbc1042609245a98aef10be2eb22ebccbf161a30945b680771e7e420225fc12700ce024407784c701a612ee2f0880c82d30f7408c8c9717c234d42408168824f0664002827907ba049c11e84bb126e12fa2d4c509076b323c64a8c1502df0da41f841278b0602440cc80ff05ea0ed403385fb0e2a10fc326816f04c211e40934577806600945788c23182e420407088328a632efc8408369006a036c0db8ab68a1712345d3450987ba24da0b7c0d304e205ba271c67d01be34bc69b8b2318820da401a85a302fe06dc66a828d1a2d13861ee8608897f2d8c58191d1191d12ee5ed8ae717662d2c1c88f6c87c700945b28b6916aa2dac070803500ee06dc1b48f0a833f039406c8ba2824f0c2c093416982d2325a0ccc0670122001413c83dd0b06465c1f184bb1f0a0e0c0cf80f501560d5c6978c9717c2037c061848d033112ee0338583000a02441f1919704f20f740244427891a18220cfc09101f6067a1f1c0fb0bf6067a1dac43900cd02ae01d80ab00dd0e9604c8b9284932f042468c08847b3d5c7aa8b7a846b2f6c2468bb2833f0a5c14885bf04e60fcc0ba8e3b065e202c3d440678122160c1f78f9b0b7e18142ff912105ae0b6403382f5051a08d4326823d007604743c7811b225a3e8434b819f0a56053a11ec279000a02441f78f9b0c0a448416b82d907aa034c033828d01f60f741d283b5049208f21dacc9116c62c0c5d98c15192a374c1b5809707e108f60b48bdf17ba2b9c5d08bc3136a0dac011809f006a08f21d2c58301223e6c30285ff05ae0b64033823505ea19341308f9b226d09262458d28847b06c473a423588de12620cec1c1038e0a4a09ec4270521019e1f785bf07ea03fc14a813d00cd066633d8fa482d3037c0618df302d1060606185d70cf905a6096809f01322b7204dcae720c22d2a033c09b00ce0cc43d4413d8036014c7b28e3b0f51026e1eb806f0f1e01fc0b48336812300141ee858301220784178818101fe040404d85fd06ee17dc21f85f11e360a5c14881c50b7e142409e84db00de02540568be118822c8c45f8071170104f617880530e9e1304132409b85e2060407f83ef07ea3e6c09e85bf06ea0ccc3c982911d62026c2fc87a3016a13047ce418185e2020403e813d0bfa0ddc21f8f1b052e0a440e285bf00de0fcc00e8fc8827b0fbc1fa85bf07ae411c14a4091800a160c04885f903960b4416c85fd07ea04f41da91ad0e2a0fbc06983f50b7e09e41ee8b8117c2277c33e866701ee37145918889070641fa09ec71501220b4416c85fd01a617e4002827907ba160c0c0826101220f7413c80050bf20b642fe871505a2034c0c085f3213604f20c0cd33192e2f84073848b13be1a04388885d1a5d04f62c180910bfa0fbc2df85b707ea1e1c12481cb04ce014c2fc837505a2127c14682e722fa1e3c8788e0323260604456892713523e1c4a441358302264a048c13501f204f421f85f70e2a001413c83dd0122068c0df8793039209c468b8c9717c233ec06980e50186310433f829f1f1d02461f1813d0bee001413c83dd0b0606641f985bf0526379404882611a2e2f8467d81a91261024609e843f06ee0f8c0cc83f30b7e0a4c2d4801b00de05146f285830a1217c421c85f7026a0bd4173857b0976024411e90b7073a22ec84d8181138224ac4568f871299066609e837707c6160c28484cf087e17dc09a87150f0e001413c83dd07d6067413882730516034c11a819904c233ec68b8c9717c2335462081a91ee6039406186790d4508d638a8583000a1e1c09e843f07d6067413880d3026a09cc2dc837707c617dc17a82790a1215ec25f832b06260c542b083a50a6e089411a8d1717c2310468e829d221d06762fb8fb1052629dc85b819c87c7140c09e85f7000a09e41f183f30b7e0f5c14981690b0612fe010803d007e014c1338d1717c233ec3ec8c4087c704f42fb800507ba0cbc26282930a0609e42c187b70076014c1338048827b0fbc1fa85bf06ea1e4c14984c50b52006c09b83ef0b7e0a4c1fa84c506ea) (ReplayFast.packedGroup 6 0x2bc061823d0cf905de1ee83e303fa05dc1dc80a307e2305c13f8c1087733d0c57f417783020094061867f0cf21b541dc80a302ed0ee65788b0500ce2c020fec18101f60ee40fe43e39bba0da41ad904d196d0ee642d82cb84fa09fc63741fd804a0f740618679012205de1f8883711a6304a048c005078623b2023c63f087e17ec21e84390bee0014023809102ee03fc73181fd033e0ee41f182cb004e12545a28ad9072200d453481e105f1125601983038cb61a4418143e387c62fa40d88bc487c706bc0db8bcc87730ee41b48b5120c22bb2165cb4915ca00cc0118ab7210107f604884cd168e2e6c5718531176905de0028583216e07f412481a3037643e40bb83a505960da402e8bcc8597067c04882cb07622e7413d8ba4876300d424683951fb10e963948bb504f62eba0bbc29502ed0b2e5a68be9178a1234096803302fe1a4a14ac48d11d905de0488b9b176a2efc5d78bb11226036c1b4817f0da6019a048c09d014e2d1a023c63f087e17ec21e85f7000a0f742c18181008e024407f83b102ee398c14a83c106d20b2c13f8b2720ae2e12165cb1320ae2dba14ac29505960c2c62281b118510c2e7c086790d1e0c0e246812c859706bc0db82c7203a30ba14ac02507e20a5413f8b5b15ee42040198ab6852b0fc40128af316ae0e4401986950cad05de1d881771f0219f433382950ad62c148408b64852b2dac8408b0a82ef0ec42bb8b54812318fc1ee80b3216e07f404881770492068c10b836900ba336c13e8ce0849302cc8cb8e0500de07cc2bf830b0e75085e246904882ef02ac0bb83f106d2017463a41779822305c13d8c188123027482280a704fa2d9a023c5fb0c7e10fc21e842f087217dc02383b101221234270409187620f740c080c30cfa199c1f18177042e09241dd907f0121092600288ec82ef0ee41b4907f1615011e1ee8181018619f401280050166011c0bb823d891a09143d987b1121223fc037853b034606ec721848321f20da448385630baa134a0bbc181000a0f740558217078223b2055c1a3015605da023c3dd008e24c482241fd83fa0be211bcad120b9085e1f8821700662d52114c0a3012e2e4a10bc025202d08465d98c79192a06ac1da4089843e02220d0c071218d066605383a48303038406f80d7182d05de482890282d329dc53a85c082cb0d84193409b97b634b468f8d13013630f209ecb3d02ee2e4a03ad02900ea01c45c640f181ca030c33e866701e201d40388b9117162d740db874281e32cec598809b15f5035601d8856815b02541d8803b00dd01265ed8bdf15ce2f5c0248bd8815700fc037409b836e0b3a048cb0b036e2c12024c0e5036e0d9400c402b977a37745da8b9b15c62efc5dc80db097d001602485830056024478c800507ea02ac1f783d705e216fc09e8295052203c40b282f10136441c19b80590f15026e0b282f103de04143c5873b00b23e6419b40058872001404d80ad01aa2c8c5f08049020604040cc40d581ee0122056c0ad009203cc05a87cf0206041c1d740ad80560bc40b582d7052d026e02480f3012200ac78c82f11e0a001413c83dd0b0619342fd81a1087a17bc79e8291052e04042df816b07e6035488383cb066e44cc00e886500de242c04a80ad013605a206ac0b504ca1e5c0f7857f007e407c8964049812200ac78c82f101fe0124055c08105e20fbc1fa83d713d60cdc02c82168093012401d802b05e203fc03e808101223c64002827907ba06840c0822902ca07e43c78be107e61f5401283cb0156035407a80c3046e19f40238c971a5e120c693418180560bc4048800504f20f740b5813d0492125464b8d2f19aa349c5f08d3701be029c0c0404980560bc407f807d0102024478c800504f20f740d08211045207e402442378122001413c8c971a5e34dc68b848d0e3508a614a82970b7e03d40b7c3f30faa05ba108c279049201220d0c07d01020bc42fd843d087e0a4414b85bf02d61b320b7d0a100dd049e32680e38bb644d2033c29f059500ae03381030055026e27185a1004608dc33e8667013608f41c183cb2102344c070830281372dec5bf816f16b100ae2c18067034246b40938091000a09e41ee809b0202038c01585a117ba2f6c5a5836709120e44108402b800a040413c83dd0a1219dc3408e850e2241745be802b16f5038e5738b21163a2c7c28483690912038c843409b80ce0404002858300ce06848d68091024e158413c83dd020a026c11485fb0331168604b80a316f508a611b82290cee2d645bb8b790d0600b2114c229046d06661ee81990cca19ec7c08c4089c72f6c2718b4a8ad70da40db83f08ac30f745908b23020205a40db85fb162d14267c080c301c630fa271c391047912fe0db8018847b008c019907f0cca19ec11b8ba117b62f7c5eb80db118106860938067012200141ee81a1020208f2124c1c1038e0a5a11ec1a304f20b5c14b81c1037205a411e809b97b60e4404d423d846e08a45b98b590fb22dda11bcf81018603846194229922a19da0dec2d70c0905a60b48ae6834303e4033419997024204697416995ba2c8458e8af5013a05ba093c0f700cf019c21c812682c3058404f80a71639058658180a3191d049e2c18091024e066407f82f502d206f40338115000a0f7427182f5037a015c3c3864d0bf6149c0b085bf04e2))))) (q (q (q (ReplayFast.packedGroup 6 0x2ac0cf8be717b602940d98ba7180e2fec01a836500523912055c3dd0156344c0528d47188635341b281b507e102ae1ee80fb0155053601585fb193a00ac00485fb0bee2ef46f583dd02ed00ae00580090bde17ec21e842f087217dc00283dd0056017406180a7030205342c28c451a9200d405c83610cba068c0d6890b1ff2336a0a6c3dd02f100ae01580a701ca05340ae81b30b0a2ff45d5802906c200d44d58fd882bb05745ef414d87ba03ec0a641f3a3be3b7c226888a805700ac0cdcbb30b0a2efa015c3f307ae37746f583dd0302066c0158143210607c405483bf182a322c64680b91f5107c641b85850769066e6f583dd01f60b2c498400b801218fc2f785fb085e10e42fb861507ba0c740428f8b0016066c6898c9d18862f9c77181d781b241647c0419b87ba017405380c3030205e42c2830b188905e60538c330172123481a40c397ae16145f4405d990e161464f400b800a0f740058147018605e4072805d01562f6c5d38c070366029401a819b0902301431a8bf5053a416a0cdc8050ffe3f64010835f06262ffa055c0e5015606cc052893104fa31247c08fa30cfe357436a8635059a0a746a840ab9a5a34640db80aa80bb051c02e41799bd62ef40bbc0fb01563282061c14707ba00ac05380e5018605340ae8bdf175626ac3ff81b3006a20147ec802106560ca20aec0e5014e16141b481b7046a200c3ff8fd8829b0394053814d02ba09f4213415d814e0c2c625414d814e16141b481b707e202ac61a40c3828e001402ec20302f205cc71d8065010500ae00283dd1bd600ac1018081018601745d940c381521614194883680bb32241da827d02ed00ae1ee8fed02f20f8c71d8f850055002e00283dd00ba002c6688bcb036624c413e80fb19bd002e1ee80fb01e22fbc005827b0102030a048cdeb177a07cc639405d800a0f7407d8091014e01740a68cd3179a33840d980ab84fa24c202ec1af0156017449889ab11d902ae053858506d203c45d08235006a2362048c0ab1bd60f740488585177e0174498409187ba2ecc13f8091076905362c28369036e2f0c1f88c2681e306bc0f940ab98d6161463a402b9eaa08442c28836801318fc0028583005602ac0788009029a17dc31f80f10bf60f740ae8c4317ce35346a38cd910862c920aec43d01e210bc30a83dd063a021407f82f91f4e07c40ff81d71a96310c5f38d4d19b22c941af81b10b4505362fb843d0bde10fc31f80f10bf610bc059804702ba02cc02383f30b7e092402b814c82bb43e482680fb17ce34ec6a68d4b19fe336414084d111e103c685b8e6301fd02b607280ac8187239447a845911d9002605580e5005618fc21f85ef087a10bc2fb83dd0186066c1f98bc907ae0024056cc2b17962c446738cf1006a02e404f8365036e1972004c1af01ca0f740fe81e1015a314c5d38c5f15f60d941c9827f013e002453440ad835e039401a815d0376035405680f115d62fec1c98a6906ca301a078c27f01e10576841815d180e2cec6bc8d7f01720e4c443415d82ba21445e98bff053e466a0aec1af04fe428c33e869d02ba3d3c25b8d0a83fb03fc00282f883e709fc498419b8bde1e1c30a80c301fe18fc2fd843d0bee00147c582f91f4e07c40ff81fd0c2a413c19b81f30a6e007c0dd819a83fb03fc0028f5d05f107ce30a904f066e14dc13b86330571030e21f843d0b0602cc023824900ae030c1f985bf029b1e3c0a781db03ba0982061c5f70166160c00280fb018610f42f7843f0f0e185402385fb07d60534041904f03e608047cf414d81020e5c1cc82610afe0532061ce3b1f4e1ea2055c583000a00ac055863f01fe398c10b85f7018607f210bc5fb193907f63c3863f087e17bc2fd843d085e17dc1ee81fd07e6132c2df83d7042e011c04a8bbd044f37741f88c20842f43e415f9083042d07f6173843d085e18541ee8f8b04d20be40f08fa703e207fc5de8cbd18e62c240eb8c212266056a0ebc3cb06263eba0adc27f1f02056c33e8539096a139c34e890f128a075c32a40ab887e10f42fb8615016642dc02390f90155053630a85c10a6e089c0a691d4815710f421f80b3008e17dc2fd80ab0bde10bc1ee81fd07e6132c2df82bf1dba327410bc21718462e6c6088c1d1826307c25b827f09a2243210bc21718e608f45df8bb1177612dc14f84d1126508f606d827f1f0219f433f86ed0daa019c6428c81096e16c210bcbb9196631c463f8caf04fe0a7c26888de83fb413465a8c21177a327465e8c7319060d7c7c083f104fe0a7c7c8867e82ef0f0c1df88f882831a640ac40c3835e06dc63a4047807e06ec037402b8c7e10fc2f785fb087a10bc21c85f7000a011c06a81a3038206ec87c80c3005607f40a080fb033e029c0bb850b173a2e7c01380371fb105de0538035042e00d4053848d02ed085e572848d00463f620a0c11b028107f61b0836906b62ff48268c008283067c053829502822e8c5e2848d006a05de0138fd88283067c053814107622e720a0c02704f62e943fa80351b8100ae1ee8b9b176a2efc5d78bb107c600d406d8027053e05040bb8851005640f48268bba82ef2ebc0138bb5074a024481f40c381aa06ec0e081a3000a0f740c08177014e030c0fe83c106c20da41ad821719d24134677421784fe0abc62241fd814e085a061c0a7004a) (q (ReplayFast.packedGroup 6 0x2cec5c890631af10a6e14a90330896260c2738984852b256c273895c82db05b47d3428d804a3aa2145c995114a25047c3891e850f385c2c542778a7214fc453420b813a02a45c0414d8aae13240a6837f0659053617c814d041600820f8cc41055e2f820c5c5fd05ae0a340c581f0810711e40418df484cb224429b42498132027c570410f9d36043c47a423d873a156c77083a106fe0ce211ac969046325c42268966844f0df485441f38b0607ca106c55f0419082e2af81db0415086610882179082112c43b4211906a2214229886882af02cc0ab420596462d0c2c28b3c84032f846078585181107fe472895b127228ac44e41e383c625c44b0844f131107d65f083e91a4507c62e08601050e3b1a061c5831116030c8ef41e7815e055a093c4ff00dd038e6638c9681630a2c775409188ae11244c440838012049c23c809101c602c408d8ec10105049e3228db881630244071811b001218fc093847901fe0be42be83af076602c4020831b0f7637220cdc39d0d7a0df41b9873d06260eb2093c49708f222046dc85ef024d060601a8fd882b71e1c0c04091812202040ad41618f6e0a420adc64502c1026e04d899308b625a204dc45508b225c2048c6450012026c04880ff0b0636e4412815b020a3e820adc57f04ca066a04dc091020e03fa048c0fb0c8a056c29285af012218f425684af235e002429685831b72209417887ab04ca08c46da40918012056c78292070a5a14741cf84910755012e025809107d232cc04d8c8a82b7191407d815a83170dcc18b907c82b717bc23c912d08f2185400485ef0bee056c2be89ad06fa046c0c583b71f4e3fc41ce415b8b0600244128db904ca11e42f786150bee15f44d681e702363fdc0ad83b282c3002431f83aa82b7058418d8fcd02b5079e1b9833d066a3e9c18a818a81ab072406a41b9881a14120d6c37d21a1067e0dd88648337146c8a3417f8f1e05fa0c5c1f5040906067c5839c82ff167c0104139857a1f0c195884a821f3a6c17488ac80bb01744ac8957089a258202ec05d08b2112c4c4405d8272264a004c479001217dc217843d0bde44b44d68ffd021e01742f190f9026e3ef40c591330bc615f41d98ec11c220f2c3c783f282f323b40b3c44d11d505862909112824f01b402c87cb021e26b2004c63f085e10e400480ef0b063ecc093415d9ece07040fb8eeb0b81056e835866902b9053617c8167004100ae01580a502c100ae015816081e312342408d888187112c0f340b1875e0dbc02e40ad815a3504627829f1a0d02b60568c43053630c2056c29d054233fa055c29d054231ea048c04b1bba37ac0f8822680bb15f41d983af07020d52025c19b1779012602b87c280330a6c609401180820eba005c0d9229204aa004c00b01220e7400285f70bf6002404880190096002c024801100b9012e0da81ad0366053466d40118bde17ec2fb8011009602ac1b0836506b210f4217800507ba35346bf80ad00ca02c467880f1180d02c6835801f0286420a056c041087e10f41ee806f18be301c7c080f10cfe02b436a81b9059a0a7c68740ab82f20f740eb80b0802302ac061815b002231142c28c42802300441c987e880230f74072801082b72bec2c28afc818700a406140ab8156056c0bccc570b0a314a0adc0230187036401a8e4481632fec2c28bfc81570f7457c83f115d1017604885f71bba17dc2fd800b0122006402480091bd602ac058805d18461614610405d9bd6030c06d805d1939030e1ee8035002300a432d8665072641440088ee481630f74585842d15c502ae659809b8b0a32c2024c0a5005702a40508b088033024400580090bf617dc00283dd02c200645eb8d11186634540c08f8106ca00d433e83f102fe053466540198012002c0b080910bf617dc00283dd005602c4072809b015601241f8801915e902c65d98c8b182a0b3c64a402b829a00aa00cc3f1003230e2048c00b001218fc2f785fb087a10bc21c85f70c2a00141ee831d010a03fc7c582f903c2067c0ad80910d3e02c464e80c302f23e9a061c3dd07962c946218d4d17ce352c01180d91f0206d44f040b180ba16140618c4523560862048c00502f203fc31f800505f202c40d983dd1f4e0cdc13b8299012202940bbc0e520b502c60d9800507ba02a42c281ff065e3e9c0b3905501620a646ed817683ff161405481b3066e0f2c13b9133053205de0bb8329072a370401c803518b505de41b835b196d056e00285f70bf6002400585ef0c2a0c740428f8b01fe18fc17c819f02ee056c689419f9c760cac0cf81471d5600820cfc55f0d7a082a0adc1770bee17bc004800b0c2a0c740428f8b01fe18fc00282f904d20b9c0ad81799ffa41520adc1e10c7e00141ee8fa7079644cc0158bdb1a5a30f458e815b19a105de2fb85fb0bde00240058615063a02147c580ff0c7e001417c817707ba05e40cf8e3b0d7a157c77a820b028e3aac3c8417982f2030a0cfc0a70c7e17bc30a831d010a3e2c17c85fb087a10e42fb80e50652067c0a39055053207f434886d1059a068c4858669007e0cbc01041fd814e04aa0cfc02b1f4e0cdc1e5827722660a641ca8df9007200d461d417787ba2c0c6f58bb3191e028c1da415d896217020a6c1a31ff2242a055c36106d23482015c1af036e334a005c0090bf617dc005802b029a) (ReplayFast.packedGroup 6 0x6e212ec30104ba45ca213c35b0a650ece1e983b2883f0c148854243894a090a1a6c579069a13f488b418f8bba13fc0c7440d83ca180a203c0ed01a50d462f584c106a10fc617f891c87db155c1998fe8824b04947e9429d8b5e0a721f1c5c710f90f662ec826f1d11067e180819f0eb9083e25185c9041d063e0c7904a878325044ca830111950efe8e9916887730bf46aa42a3a35e376c4ea40978492025c5b6429d8b7a16ec1f64225854625c20efc14523dd05260a4822503bd057e14e8784829f057c0a743b79fda224485e43b581b204aa1ccc3990912122c65443999ade1234655422d845a0eaa1c0c98d12d20c844ac40fd81fa0e641c0898112d2188c2ad844f12b10e061c080fc876715946d884468763128c308826d21d236621d2c46323f50e661cc80fc874318443f74399870242cc1cc439f92c6113c4b9439987260e5e225845512cd0e4e4ab844912a50e068c090b321220e021c3c8a3089622721c0c3ef07ae0fd478887a886cb24fc197c44b12710b7613882d11e5e17848a842a3913e0bb449d42a19b3a194416e41e585b2079209ac2a30269043e150810e865b076c0104329836a390a16fcd87198a122465f4135826a18e466042a388fa120423f8cb8826b122c2468d8281fb04d407e829a854311f4651410f994a122c6b140fd826a0ca411882c9131226a44be87e10ba20f4c08780fd11ea26a416f864d1f7e266c251826d0712172c46882430a1e1fb44d0410f931225f41e989a90ba21f84164823113b60a8c15083d30ba23efc4cd810f01fb3cf473e80fd124d043e08788f5227609b446888790ee2144a151ce3d000a1dc43b7810f11ea1c4c2af808104da21e44cd844706660a8a194c135053611344c5844d04620b244ba84630ba20ca416f864d1f7e260c2a085c307523f748da88c90ad2247451d898486530bb478688a285bf359c2458ca6826b0cb409a8977132a25044c08f3d123e066c28882de826b0cb44768135128209b44c985c712ee26542e8898107a60e2428788cb03360ca4326913b080e2292194c97713020f4c4de8995153e0ca2196c1351282264c1768f0d11490ca61a88243131d0c8e4c9894105d623b2184c30908ae11644d84309937e11544e742f7810a0e4c1c689f2845b021418e808104590b5e3b989af059745746cc42c98472092a150c987089a2692118c09104610a6e4a4844d127d0a562f685148517277419089ba84bb395c84740118076004212cc57323ad095e12b825900dd096e12d825d00dd090e30685cf1dae393211ecdfd0bee08ee2a885e6846b0d3c07841ff83fe469c217821b846a02444c9820588a22602100c451130d07fe217801712de005c4c880170892261a0f8c9470602233a0cfcd9f0a25052e2a28308802f052c00b8583033e3c141308093028d067e0a5852d0a3a021418e839b085e0eaa0cdd02b1329052e217819b002e160c17b8261012611d400b819b0b060bdc10085f71e7609842c0863f0c26177c17a82e7075e052c1d9911b0082102c1a790670a6a43bc3e686cb033e090c17d81f1040a0b2c14a81fe840b11fc14542018b06005c0cd82f704c211d471c85210c39079e01d81e6833703ec217847503360eaa0fac487025902c60e28203016107ce04c812c839b029c191409b81be026a024c271009106e62a78fde83170364370416d8a7e161a0a6c1af0591051e0dc821a8197035c06540f18ae6396a071c50302d9030e2b38f14816f152c1c3409b813e415a044c29902ed012e0448d1c802f005c081809a802f10bc00b402b8bda26ca00bc0b70136005c07a84350bfa03ec071820101be00ec1fb802b040a047408d8115065a11dc240812d0d1a1a3c34186630eb6030c16b82f505e201bc884804a8187030c1d582f90706078479640c39c5e18747ea851b0a4645ac3c687a704760bf40618c36816f17ec00b409b885e03e407d80b7002e03d421a85fb0bea17f425080f11d4205341d58147073a0c3403787a70136062c17c414d8bf61bd430e40f1802e17f42fa811f022e03c41d58147073a05340e640f1802e17ec07841f185360a820e6d0e51fe20f6420f409b9dea05b404d41478e322134442845110d1026e18a90e4802f03ec217809b0206005c08d8115028e0eac04d811d0335012e17c827903e6012a0a3c23d1faa10d421b85df0c3a180428d8523028e442441d823a828f0e7401580c303ea07c204dc42f01f203ec00b8475013603c6855861c813711d404d832f065212044dc8992811f3474620829d1a2d012e620866f17c1005e2178147023611cc2c1864d0c2617bc21b85f7086a051c08a81030236047401d82e701f60d94015808f03363cec03780170b7e3bdc70686cb00960a2c14d80f0802f045408e841f069e005a0a3c0f9028d052e1d7821b1d65051e2ef8147023e0ebc205834f086e149c08f83af00820dbc2fb80fb002e13620a3cea108ea0eba00bc057002e00842e0814b028e07320cdcf891f32147c0cd41f1992e02340f8437f836605da1b2cf050c990cf6224889e865f2db48308b0c865b362c6c78d3486532e5c8308b40847b3b841b9823d06790c2e34d8313108d01260248eea859f12bc256852d0a4a46c2165c2cb16660e3459c42cb87220e4c6bb42bb9fda3bac15d42bd857a029c0528d2a857b324c0548cba8543))) (q (q (ReplayFast.packedGroup 6 0x1a4620406d819a012c0d18101022a3fcc64b8249011101a602581a3018a01a408284cd027901a6000882507ba325c04f8be1011a0aba032c2c500d2019402b806d00022f84093882507ee07fc1fd866e824f10bc18582a3024e180209ecc4101b60b1468e808f0d16057a066c04b058a349c0c58c4101b604f40668c408017012c62082c5011e002a0c5c119022a062c000805d20be18720c5cd270316040464b804b01ca0e0c0e1808d0202325c09686930dee414c69741c38202132c64b418b9a4e070c09ecc971882012c16281a3027a34d408e811f1702023c04c8176827b325c06e804b01b61204200813d1702046c68e8215031504f6034806d000204f41598be08387012c62080db1a4e0b14066c10317020414083808f1a6a100406686890ce64174245404b9a2e012c64b8d2f014e072c1c281c319aa009c032806d00d21e3467d8037034610c418143859a6e0da4697404b80ca01b4034878d19f6070c08180f7020a03e45c08b23070a012a266c101188202e45f043fb84fa346a000c00118820fec08c849c87f700040808c4080030fec5f08d2f02062e0400080d701721332269c391078a44a405f40018206000469183dd17c20f94699849309a60fdc84444d397c22e04697875b0d0a198c840848a80032f84697847b01ee000459144cd8916127e7bc9080891703dc59143fb893e325c06c8d2f093a07f4346868f0d06198c33c811d1702420459180fb17c2346c05c8077204a409c13c82810532345c66a80f50fcd0376699848b01ce2f841f280dd170202641579035188200346978119039a34d206ec11d022a34d462083fb01b90ace346868f0d0619e43ad82b31f01132e0538d2e8863037c5f0413d890207ca03ac229027a08a403a40cf819e17b42188418897f09f488744b1835206ac6a7439d86620e7224dc1d1048e030a205c8eb081623d4239845111cd11c63228470881719242058439027611bc24d440b91ce23ac3248e2f089e23921d6c64b075910264368871109237fc37d43db90b221dc2278840875b04ec8b043ab881610240ff8433085e0eb4290837d0c3e0eaa13bc37700de072c8bf423f96ea0a7c5af420f81720fa405f417b92aa05ec48b91a712be159410789531e0a227411f895b212224e41738130847f469c4af800511ca3c1444e87e50fd2174411f895908c638f48e78938847f469c4af800511ca3c1444e8649087224e417f8606841f245c1e7823f12b20f6c3938f0505ce256c44e820f127108fe1e78917234e257c2e8860d08c638f43b8823f12b6128c2e48e8904de24e211fc60d0ba20f3c23191a712be38f43b887051b6e0cfc11f918911c908fe48b85cd047e3c5c4ad8eef12b905ee4aa817b234e257a0bdc9390bc209dc4a98f05000a227447282e904da12c44ac864908721c9c8d985ff12b60b140bd44b1800a23941368f05113a0ba40e985d108c638f4184c76f1b3a0b8a13bc9390bc2174430683cf04ee0c244ac427787b619243938f0505ce0bd44ad8277113a239425185c910cd0ede1db8fed038218ea256c5df07aa0e6a239c46f08e511a609d846888e704ec4394355a26211cc1aa40dd81ba02e43ad83e51eed0bb649f82ed11450fc61f8893e89570c0446444a181be3f620c8c46f0321110e43086fa82f713943914085810a05ea206c085110507ee04281fa8557021415543df810a39da119c08504650aa604282a8876702147c543b1810a14da1cdc0850b810e4e2ef840c87030c441a2437f8a4614ac2ca43218aea4292183c9eb219d0bde23283b284bb15b412e42cf8b960ec2099c0d90265025e0398096852b0f5c78741ef81a20a52033c0db00cd077e0f781de853b039c30d428b8b9621ba116c1b307bd0866052837e8423152418340678352019a009c1af0025051e1088219138611644184085828e021418e8f01045a1474311805c828f051c145849308660b3a145c22d0a3a021418e8f010c4616d414e81e2845b03e40a3c14705ee132c042831d0a3a188c7808787045a1efa0b4cf4d01fd051e31b87870736051c0b482f70a3a188c1d54169887212fa0a3c2f70a3a187c292859b02d212843c3828b05ee149428e859b02d212843c380ff064216bc300839b028e070c258807d0885051e28e80ff0a5e08247c2814682d30bdc1cd80850b7a12ac2fe8291095a28fc0b488ee85ef132c042831d1e0212ac3c380fb05ee0e4c1c043098892255a145c30905162722265c39b0872021418e84cd0c92132a190c0850956215441e83211119133628e861d073610e4042831d09973c040f141ff886607fa145c08509560a2a256c52509561474256901b038a166c8f2416987ba16bc2dd85bd02d2286c542920d09b913268598f5e8983250445282ed13250e6e519839b11aa021418e8f0109560e02258c085063a147425881c321590e6e042831d0a5a14741cd85bb13ee127c25fc64903c512de2c087e2896b1e3c1f744af86b60d0c77883c8892f326c14f8c7c892b359c2448d60802f005c041449187aa26cc3e78418890f06ac2c4447f8a463a0a23ec5df085e1812223c367078a39bc2234435886e10d4037447789f236aa093c4fd024d006600c8c1688b724045e3827b17c9111e1b3842884cb0194400417b82f607142ab8264885b03d422241ed82a615140f641b98c8e) (ReplayFast.packedGroup 6 0x2268d28088811b11e43b1404380862692044c043134a09444c8844d130d02161a9854680eb0df403a40438086023c4cd80891ffa249c1378251132611e42be8fa105f6176c89686110c2a027c1be877d0aae0ec44c48097010625f41e9845f011a3b7c042408d91a2249c410805b02e23ba44b888f513421734046408584c234c42118971000a38ec0428da4812f23444938821012e268405288ad222245e435940a581c6076c21a87ae813f010c128824b1325025e1a98eee811f094402184790afa3e8417d85db225a02247fe80970a7212cc25188d103aa249c1378821132618444c4808f12fa17641e98e890cc2112c729896121921df44d0849b018622b4122809f0dba0b9c8b9409f81020d34719820703b63fac77381e502c1025e2e485cb12e2001447a408f931223440ea8927011e1b7c396408f8a72128c2b38e530aba43244b08f21134101d62af83b0808709440448ffd008609b4137808f11b9010e044809f012e010c2e38166808711e42ed912d0afa3e8417d80970a761cbc86580750085027e128808e812f14ec23c85db225a09447fe891f11960934476808f800a086a046c6c7223e0cea044c29b04a22502043c5cd21f501ee2a982551fa6050c104407580ca23aa034c47500cf0344417406591ea3d7c7ae84530fb5016e04083330359015621780828087010c30c404b86f60bda024c04b171201245c3803d16be015402b805b15c203e45a98b6d012e035c05c8df120d20194346405b809603ec5c4404b80962db407b8ae100922e1c0208b8f007e2dd401e8b5f00aa006c5a9806916e2016c03390a7173213443f390ff1025019e01e8b5f007e2dd45a9806916e2006c00e805700b209e403b867d0cce019c0ba833703c20e0c114807a80cf2d4c01e8b5f04f201dc33e8701007e2dd40348b7100922e1c14480d700962db41738041171e015c20984b31e4e13145cc81ab09a20d7c3bf84f30002160c8d6405b95c2019c13c805a80cf00f45af803f16ea01a45b880671d55016e5c6803d16be01dc33b86f300822e3c1888359007a2d7c0248b87007e2dd41a0900f00b62e62034c1e90fad019e5c6803d16be035c05c8041171e12cc1f488fd017d012e173812901fe01a40258b711d56015c00d8173007e2dd404081f90002069c0528b53007a2d7c0208b8f00ce2e341ac878880cf01045c7803d16be007402c84c5066a2e641ee89d6809700f45af80d900822e3c01f8b75004e06945a9804b00ce19f2034c19904f200f45af8b5300ee19f437686670cf2009406c812905ce01245c38041171e00fc5ba801b0826121c5cc806916e20a240438657034e00040448b8d00ea12cc1f485b080eb00fc5ba81a70002006c02b81751e9a078403a8ae0811313140b4408780822e3c00e8a0306b20d745c68b951f0617c41d9406984f200f45af8b5300ee19f401280d900822e3c01f8b75034a019e2418b92809300fc01e8b5f047e0124033806916a5019e00d805704f23fd45b8817300ce080c5c4827d16a5019e02b827900363fd45b88173009200fc01e823f16ea06a45af80db00822e3c2098ae100462d4c065827d0d122e240fb800101421dfc2c483591732429c5c64049809200f45af803f047e2dd40d480db01121b4c166404980ce09e4162801b0bc218040248b8d214e201a033c087007a2d7c01f8b7501121b4c033408980822e3c5c9835b007e00f411f877b16be10045cb83fd172a2dd40d480db0826120c7218b6d09261f241e183bd0fa209643e04087972601045c7803d007e0b1415c8b5f08022e5c5ba81a901b6178403382bf0da609c43bc808680932e4c01e803f058a0ae45af8041171e10045cb8b750352036c014804900ce1b4c043c48302262db2024c02900822e3c5c9835b007a2d7c162803f057e09c411f8b750352036c00e8413010e09ec5b88df9009208a410581f915c1021e0208b8f062200a41ad85bf007e2dd40d4803d16be036c02b8a0308262e247fa8b710cd2057405884b304162b8432b838f064901a67a480ca80b70ff42fe8b9480970a0403b400b806e3a8a000c04b0002016c0468c96800334bc02d8c9700d2310406c80a717c2000474c875a800301a46208be10172016c64b80a700162e0408d8d1d0266345c07a80871a6a036400084011a4e04b41b782b2810f002c08e8b8080db0fe414e4069801604545c0406584f21a0c35b82da8017016c64b800b023e0192005c05b192e002c620811900cb34d45f080650d1e01a468d86790d1a3a1406f8001090201b400680bd04f21884191406da18e34ba034c0fb1646120404d400b80b6325c06c809902561a3434180c50096002c5f080b920d2409413c82991d8a023a025c05b0095019602d8c970132478202dc05b020e34d202dcbe102062e04697820b020a347402d8d3301e60404620800b0002035c05c80871a4e01041b787cf1eea2c8c82e86710cf61a1c064815f018e0fdc68b82991b7209941ee907280b704046208be100b634ba005c00b020201b2005c00b0097037464b400b819a012c162800100162c8c07d8be11a3609f40328c41022e04642078ff31e3e34d47998598801703340258069081e310403680db001501b6620804b058a041407c808f17c212fc68d400b819a01a420783f7192e027c005811b046e2e02034c07300da)) (q (ReplayFast.packedGroup 6 0x1aa439b86a7141e009403c8a8d01da00dc0af8659012a031c27a8a9a80f3283c0038a9706c600341568a890026295414c84a9094a011437786a7030e087c00fc11513f500360098a55000e2a5c14c84a9094a29e40d481850d461ba4507800d151a0d8c022400d94f2004c52a81a9053212a425281850d461a64507802914823ccc0038a970d521cdc0a18a9b0cf2198c0af8375109e131485381e1003e0ce482383dd0706020405f89ef001a01e2014c4a9094609fc0ac401380520ac453c82b7056a001c54b8299141e3ccc00986cf0e6605045468143153645940a68a408287129425181b706d613d20a0c007233200a2009ca0f07ba29e44f484a30cf21a640098a41028600ec1cd4029856229e40038a970532057c25284a300522a6c0db836b09ea1cdc36b82cc808b129c25183e7064d00a615b82b513d20e6c15b82b513d205a40b9814114da01141588a79000e2a5c14c815f00720d7454a80a900522a3418b8f831482009c507827f1ff505a60a08a6d008a001c54b815f094e12941fb8411152200e41ae83450de6283c01290b51529050606882b7056a27a40b4814102e72a441b884b882d32a54053809d145e051608489fa8283001c54b835d007201141588a7902be27a425484a300522a342068a41004e283c32b827f028100a60038a9706ba00e40af84a7094600a402786e5064e0f9c5074045856229e415a89e9028a06bc0d98a4114da050c206822f151a05a402289c482d3001c54b815f094e0fdc5008a94808b0c6c0fd400793d203bc003804514aa0ac453c8f33036e06bc0d98a9b148229b41bb883b1bee3fb40a1840d04a6130c23b8e20808b001c0d481ab14f217f454d4007800e283c012829902be12a4252804514aa00dc0c286a1020228bc0b4811513f602643278a9506c20d6c1b48a8d15223dc454d4171814e07d20b4c299095212940228a55030a1aa437c84a707ee103c1a48a90808b01140b3c101145d05860dd8040817b103c548803902be02f41af9074808b0ac453c829902ee029c54a4007941e0a644f484a9094a0f740808a2f000e0fac1558a791e660514496827f148201140c2816114aa459454d40458d421a3408c80451531001e0038a8c828b27a40d48144800f040451783dd02be129c2518007009a0c9c374868f03fa2a52003c101145e0f74507802502be129c2518167064e1ba43728681218a001c08a8657013227ea0b3c3611529058614c89e9095212941f582ab14f206dc0c2814594aa0ad415b839a817b129c25283f7081e2a441af834481630dcc05890a7109e071400f8145017a0834823415f82be28bc06f8a0e82bf040450f80d7141d04d61cc811f0269057631f8809023a005c16f40d99fb2039c06c840482af10cc24c4003814e000a0a7c39f02ae42fc0a7415792e605562248994829f26a42288972828f0c746cc413d8a72128c307837b21ae14f209cc44f089625a209bc44b128104ce1e98465048504ae0c4814e8253076412a830501263972093c17b12c5047631f8620812f0d4c04b41078ada3bea082c2e9033d0046008827681fb004419640fb8022064207cc011072503d600884b481e7004407e40f18022095a071c01102a90376008825a81b700440ab40cd802204e2065c01102fd031e0088756818700440c940bd80223dd2058c01109b502ae00887d2814b004409b409f80220632037c0110f8d016600887c280af00440b8405380221eda024c0111c8d010e00887a6808300443cb403f80221d5201ec0110f2100ee008878e804300440104031802201ba00cc0190156125a00cc019183500762b282868037340c14f8d3e8023010c0088819003a208400d8f5d016100767ea801b80a6010401f803b00ae099c00084b70e1500460088059003600745e8803b008245a42948453014900768ec87ea803700440218bf9003609e400880431ae201046b6835b0076012404e803d18a201642c180770cfa1bdc1e48459078d006e00880431ae201046b6835b0076012404e803f1a1200f462880590b0600c400d805717f2009406b801d078e109c37e81a7034a198c0008ce520fe05cc0fc8b2e803b01046b6835b0076012404e8583003a027c37f84590791027e01e8c5101ae009401f8d09001614046ba401d9d56339401f8d09034a009c0208d6d0076012401e8c5100622fe404e80d71b5a11642134011808200ec008845d075d004600e805923b20044422845310f500468ec80590c2e0044236814680b3469c410401da3b201041f082fb0086007401d8059077e139428083370482027c36d8146813f0f6c04f883108a220aa04fc4530811010e04f8043100a11343fe40b18ffa114c3f540a590f61f7c180879e808702940218819013e201431f80bd105202c4008845d00a6010401f803b00ae15947828267096e1c2c5bd8cf70fd614f43a28d95229e39348db821f0f42388c3ce40bd87761fac058c03b00821bd485980fb1f11010e0528043013e1932052c09f0c8e22148ec8216813f004404f80a50c92192c40c882108ba39343b786510ffa114c22887eb0fe200143d28da31eba1e0a052c01108da20a204fc813008200fc2bc8f1c812f17a42bc91151e760ddc71181bf012e42ec07790d500dd025e79d85790bee0eaa047c0f11bb63922044c4790b060222046c479011a) (ReplayFast.packedGroup 6 0x340114001800212540008d67000631345f980b9006a001c00790431ac1003e0018c4d17e602e406b8007017e1a0438880011ace013421540078002007c6b34001800631345f980b901ae2a84003800108f60034653800f002640d4096868d0d1e1a0c33c875b204a01dc1e785cd04d60b1c7ed8d3f0d8217f414181b11ad5004e0098d6100020034653800f08f6000c6268bf301ae0d6c1b48d591ad604b434686830eb640941fb801a802700040068ca7001e11ec0018c4d17e6035c0128180801b358407b8b2b23a2040c5c44001800235840018c4d17e602e406b800d020603dc5c4849f165500360008d61000631345f98ca7014e075a000cbf300020dcc017400187ba35840018c4d17e602e406b801311020fdc0648689000200343374001800631345f980d7004a00d401f85fd000235ac05483690651003613c8003189a2fcc06b8025006a34fc395800d000202a40d98e4320f20da46ab80b11ad5004e1ee8d61000631345f980d7194e029c0fe868d0d061d6c1fb842d1a7e000c6268bf3017241a41da872b00261a34341902505320a7c7de8d0280370a640018c4d0bfa373400d4003805a2fcc0808ca70006359c0738027005204545c481f30cda40d2016c1010047003c653400380061d7c01380290046110421e89688047009c0018101194e2a8c01682b10bfa010c6818d6b012a008c01b81ab1ab22fcc1af8025094100b62f082990202329c69f80e50432346c0778101194e04646b481e701b635845c48b2b00e20732014c101194e04646b4848107ba000c0808ca7003e359c07780291b72209422288d706ae0ddc6ac8d61014e00b43af402f87d2355a016c101194e2fcc06f812d0d2235ac5f98025111e002c69f82b11a05007e1f28bf28007007c00185710006355c6b081191ad20404653801f1ace121407380a707ee0e342124003823235a40808ca7003e359c24283f700060e0c6b080e7014e111a001c0031ab20c4c1b68101194e007c6b380e7023235a424283f715460f2c19a83dd1ac2029c1b3842508521c24016802f1f0a03f42ac8232805f0e44595402d823200a46b48101194e007c6b3848501a22e2404c83f71d0a1c5c04584670426189408b83b8800735841fb801f1ace0d740808ca701ce04646b4848508521c24379834706820c3c3a88d570e1e1bdc19f8ded1546029c00183c9078a13b41c18d6b06ea12b419a401f885e040465381191ad2007c2408d6107ee103c6ac835b0202329c08c8d6902e21c3434683830de641ec8328d57061e43da014c1190202127200fc101003e329a013c101194e04642408d6880470dbc2fe85f5080e0ac415583192105007e06f8bf2802734fc13c872b0026355401686830d1a003c1da4013842603940098d03053e06a43528691076a026408d8b888027084c7f6822b03c208b4000400f814e3582006c1c10081001e54a8013145e003c546848d001a2a5c5078007143e02e4053815f03fa40d4347869307ba1a6437b802315220c4c83383830e1a44640268a9b1f0617f400f4023952a004c517815f03fa1a3437984a7094a0d6c1a14013801a2a5c5078025152a001c50f803502be129425180f713de2a7c05185fb0bee004c53c400d800e287c0068a95004628bc507815f01ee27bc051836709120f942694023952a029c2478a0f07ca001c1578a1e801f003c54a401f94f200a4520400f941e003c25384a307d20592009ca9b036e4212007ca0f0dca1a040038a1f02be083a006c0b9141d001e080800d000e12045174007941e04544fd800f151a001c54b8363145e057c02286e90d1e07ca003c00701de034c1fb840f1522003c5468359094a0e043738a2f02be045484a89fa801f003c5368a950152057c0098101022a045c08c8a2f13f62a24087821d1d0e00ba009ca95001e29b400384a7022e1d7c08a8ff315120fdc4fd8a91043a419433a802e801f004c00f800f07ee28bc54a8a97091e0d9c0538a97145e057c7348a0e801f008c4fd8033141e00940098a2f152a007c54b848f06ce029c0078a7902be272c0af89e901d2196c54d81af035229042068a548047001c0098a2f152a007c54b848f06ce048454480d300d601b40918a9109320c4c1aa809305f9007e0098a2f001e29e454a800701de0dcc00f8a9b0392035402489fb016627bc06984a707ee103c54881a10cea419200fc0ef014e001c0db801f1482070401880b313de008c05e80d2803f06dc0038027017a1d7a009c00f14f212942518013152e0dcc020816103822954520810b0212283c54489fb04fe087c0c14013816a03ac0078a79152a057c1b38013008e00c452a81a30392070401b8a9b1482050c0138737009e02740a24013894e0dd41b68a9b1522050c39886f32162043454c400f81da071c00980c700a2003c54d83731522059c5078a97152a123c0538039038e01441ab815f094e1294012801f13de0d0c25786f30b06193c0d890b7148101b654b8a95091e029c091806d1531007e54b8a95091e026c00f4013952a02d405780b3145e27ec4f7807102be0734006c1191531001e0af8007152e004c52a800d01da0ab45448079151a05040d181ab034e2a6c5368049016a02bc0598a95145e27ec4f7848f043e16920a0c007152e05041b38a9482830a6425484a5002629540c284a3001a)))) (q (q (ReplayFast.packedGroup 6 0x14fc0e983d3051626346cb8e3712b100de0368f05114a469c4c887ff100609e404289770ba2119408288cb0af6137c05b898c806b010c8d3807b003e002c7828461006e22ac01e88a9006a1dc40428f051142021c2e883d3013900f603d8f05008600dc230801f0b9e39343b8871511420f4c22583a1113a38dc453403780f6118402191a7003e002c174803d006e267c02891a708c225ec1e98073234e25ec23080a3133101ce13685cb048500de01e801f05d2074c03d84610086469c136861100163c1413c84cf00f225ec2e883d3033e233c2bd84df1332128c2e58153015a21e416789350cbe1ab418e89250d8207b41828073006d01e68d3805180ce026c492403d803e0ba48d3807b00163e1c028803d00f1021e2258ef902f501e6028801f05d201ec7c384610086002c1ca88111246019c05091cf0152265a028c07b003e09b423082e903a60262021c07b003e09b4782806d234e010c44f896912de45c41748f8704ba24644628351013e25b44b280b3014625aa021d1a700f6007c136800b1e0a01b42e683d1089222944c881d305d21594098891f0086263c0ca835112ee0f0477940438c2212942e78e8922e900f6136846105d209747828279107e00f402180b5018622e2021c19506a202e200fc94b00da250400f893f1286112c49c8e37014d007e49f800b00da007c2308940803f01b44a08f0504f2007c17384c9065d007e02184491276469c4a380b3128a172c3068051122209ac2e9801e80a301443b9914f00ce24f2028c153135e1abc79c81eb09ca0b0445e40439e0a226a005cf050016226c0058043234e251a021c09500a2002c021808708ba250c49f8565016625141a888bd03a2091c09e893921660b9c17786ab1b2a453c03c4043927e11744a1808712221124021832e80f311d449e40438ba609ac2e5860d1c5e191c49d8947003f01e4716400b812a0144005801f008602c422e90b305ce38bc04d826d04ba191c0438475007a02d405c8351072a267c40891cf014102e64638795119e1e6405bd1cf22a502d63dc89250f7a20b448d403d919a00f449040b188ba42cc17381d304da0262021c45d012a002c85982e7003e074c136804301330c24726404388ba025400590b305ce007c04d826d04ba261448e83511191007e78288a31e0a014445385cb04da025400f813308ea228200fc0951e0a002c71786471156014413690b305ce117412e8895010e22a401a876f1b3a0d4444c8e01039e007a005c09500a2021c782800b113a3c1422588a2806b453c72c8107114222647188894801709b404a805108ba074c174800b12b6469c4cc8f8704ba2484466803d0a9639343b980991305002e17481d304da025422e85cb0a8a054c05884cf0b9e0e5408280b31fae1c7435586c11e7207b476891bd05e60a1427484eb0086038435c80b50cb6002c17f8035054d02ce2e787f91d7a38f2058c095015a11d409340ad82a6172c25182e903a609b430680ad0aca15b405982ff0c4e02c4362866105e60a1405d80e1016a1ab43788f391e5206dc05f8fab059902d60a985451da246f474940b182a615144d786af01623ce2059c1530a8a0ba40e98a2b1f861b7c4d786af0163366476891bd063e06d412786bf09ed02b617481d304da0e2c0a984a30c1a1c7405b8d98810f1174782806d10061ffc452898d1282473c043898f037211d44c88f5112ed021e0368f05114a200c3ff822080a311d4028806d010e049c71b8941127e029e224893a810f24fc036813680a3025422e8f0504f201b40438475014e074c8d3883f015a26444bb898f0a7e0f4c25280511b2e05ea056c2791e0a021c23a883f234e117404a826d015212942e780a312f638f42258771024e1e0471b89648147029c1e980a300a3173c08282e904da3c1413c8e2f220238dc04d82430b9a246446285e1060a0edc02885f91c1d02a62258127089238dc4b640a79e0a01b4452833d00da3c144528e370147112c0bd408788ea028c13680950c1a1174782827900da049c71790b30c8e0b9c12e8987130225d4464914f1c6e017c3b88967010e2612051cf05234e228c13c809504da0ba44c3845d011502868a78e4d12f1022e782806d013609744c0891d11920d4418289851c9a1dcc390808b1f8902564c5807b80f601b404a8995089638dc4b1409592e6262c036815480f701ec0a7898a80f7469c4d38f05115e26740a985cb0946209c4a5826d05d201ec1e683d512fe0a2c4d180a10de21b0c0138f391b320a14141892909de13c418e828d031e0fd404a800e8143074c8ba407b9e0a22bc4a582e903a609b403d9174813b0e84453409b85fe3f9c6cf8734813312942b4855c811713941db8e0e807b0d444cb403785060b144239037006e049c01e855b074501ee37882ca80f3128c3b8875305ad01de255893e80e30cac1f9406d827619248b04051806e0082027c049130d013600288e28093001447540458b1a163c1d840438142093a020c3a512ea11844bf4039838e0a3a01bc2752289006600c848d015900ce06e8596805f0bfc221402d86a6025c20b40298276203a000c2f91ebe0002013c61107b100962ba807a8047076c095401f8c261c7a00dc3d5019d004e04b8414801f10f421f8030801b116c40b40078b5a16dc20c40038bbe07fc30140018002) (q (ReplayFast.packedGroup 6 0x1ad409d80e708f6174405680a31eba4494054849d0932027405d80e90a7e17ec2fb816d0e96007464982bd09620da406c404b806e012c008912501a5012e01b80850076012c0164091886604ec24c403b80c200ec0274061886611a202ac44900e100ee048871500e100de2ed806101ae189401d8037010e02a40e98005019201cc13680550c4a00ec71b80b105c61b7c4d7814707e9039e232804280b7042408389810086262c073893f001623ac06f8127130a016c726809f0081016e021876f0ca2368c22b84590e7e228c4b3801100b6260a073c981008624fc02e813105da228c073876f0ca23d4c39f89670256260a073c93f1316039c1f8891d1c4a39644c2845d1e420102073c98b024e0b444c281ef00823932041c2f101ce44e402e406f809e022c7e08042807702140218011007601bc041847080df1794030806e81f7013c053c44b008501be02180110077112c0274011811a258c02e813b0022055c4aa4011802203ec4a9401180ba03f42e8803b1272029c4ab88c308ca144c3b78d9d0586102c375889d00de004207ec03b1272029c29d80fb12a6001400580fc81f7029c2288956807700ec07d805c8077245c49c80a70076208c472403b807604e600280be8077057402e401185e2004401d87d4824b049409c40fd8752230a005c2eb001500260048439016500de02a829501fa00da0abc46b02ad058e4628035075225ca0b0c4511275037e4c5893f1046247203dc0df00f502be057807a8023004403d415f864201ea022c04500f505761d6807a806700cc03d4129825201ea012c02500f5023e047807a82b316ac03d4155a2d201ea0a9c23500f503c6078807a81bb037403d414f847a01ea0a6c23b00f5052e724807a828b26dc03d41438e7201ea055c0ab00f505061f0807a827f24bc03d413d9c7e01ea097c12f00f504e6329807a826f44fc03d4131a28201ea096c3df00f504ae7df807a824f28ec03d41218ed601ea05dc58301750476766807a823721fc03d41198db201ea08bcec300f504566fe807a821f04fc03d410d8a0201ea059c5830165042e27d807a8213190c03d41078c9601ea082c59300f5040e2c8807a8203163403d40f98ae601ea07bc56f00f503be2a9807a81db154403d40eb8a0e01ea074c58304c1039e12a807a80770bc401d406f85e201ba012c1dd004900de30a803680f7039c4b7847300f5004e23a801280f726444c3844d00f5039e100807a81bf2aec8b440af81be02bc23f40d381a6021a072c005000101f63c981bc80df10ec01d83ee8023154c03780dd1dfe441c01d80f501ca01f40b7801102d6440a072c13b01fd00ee1eb8307007501ae22988a28017002c475401f8946007a013c4a30b86009a031c06b00c610dc07c40e18a1a1dbc1758f591ca2368204cc46108c6026206fc47f04c60dfa06dc44d08ae259a032c0e30521002e005806481af002c10d40d580161302069c00b1d21033e0058e8e8193002c7af40c7801608c2061c00b05910176005805c817f002c0f140918016024205ec00b22b102ee0058ede8173002c4f140b78016236a05ac00b1d1902ce005864c8163002c4cd40ad8016206a054c00b1159029e00589608147002c40f40a18016249a04ec00b11a1026e00588b68133002c4e8409580162422045c00b1341021e0058948810b002c4d4407b8016269203cc00b05f101d600588e080e7002c47a4071801625c2036c00b11f5017e6a884891aa5014616882f11e65013e00589928087002c4c4402384ea008a01ac00b044900060058000805b25f4005c035005a010c005804f11ce430c4b7404fa34e1c544bd4043806a00b4036804321fa00144b3813912a5010e00588e90e2a239a01ac04321fa00d487e8449001623aa021c04300da255c22a89808087113c036844912b100f628b82e0805b01b40168981006a43f44ac82f5231a26440028138805b002c016803d11d61124473403d805a43f41fb917d0c7e0e5c093402d801600b402790c311d500b601e8043005a002c036864102ba23ca021c00522fa430c31f89a6807b174422f800b07ee3c1401e844b02f642cc87e82e7112e238c31681d30ede3674170403d801600f402188b50602238a021c005218607c201ec62507ee00f42258126807b1604309855b06fa0ec40ee803b00e2008201bc57d00e900d6036800b11d900b600588f6803f0f3c2e48026802f0fc44c5400b801618fc7178ee1002e007c4ad844b1305007e005863f002e38bc7828387001618fc2ed837905f6005c717814b06c9005e0368f05114a002c31f85db234e047477083791322005c4c682fb0c0e2502005c035131600d478288a30016007c01a803705d200b401e91a704da3c1413c87fb0fee25d402089870ba23e1c8a78389123a473c46485e113060c14045817b1b4a0ccc1f681630aaa0aea01ed1a700ce261c7c3891c805b00d401e801f05d2002c8d389871f0e2474068809f005a23243718984807b00d44ba85d1003e00d401b8463020a09e48d3804300a200f42b2898680a30f3c4b340439e0a128c25288c91306017c4c2403d803e00d401b84630ba209b430889670c52173476b403780da260201ac01f00163c14036807b0086469c01a88a513220ba42b28037131e00f44bb80670262247a01ec4a500da3c1445291a71322) (ReplayFast.packedGroup 6 0x5a001c0010006005c06180db0e2a04fc09e837d0296042c6ed886a8007017400080030842005c076813d023603ac05282de8007000c00b800d004200bc01680130002065404f80d10bda03e4013804300e6021c04e808b08c209b425285cf0df6067c3b882e701921e0408e8071003600ac248834b069e008c097803300b2461c7334013805a00340108003004e005c021807301421184224826b00e20f54009808b0df600c43b8402d801a00b2017c00d08ea00b2010c037005a007e04f8040801b0fdc07d8011003e0084038800d006d00860218449002d007e00080fb00220df4013801708c6174402182e507a61c1c201833f10d604fa001c00300020bec01b84bb021a014440a40038002005c013804308c2021c07c80210242018c001808b003e051405084a50b9e1bec05480b104de00bc3b8876f0e8200d4018c6c90835008600080f90086009c172870708c2043c01680a70ba20f4c0a18011011603b408a813d06fa04b408d86b10392139408681df0062296c0238093015d00560008107002e00540008107002e17e4085810d0bee139402b806100ca02c4045806f0ad2173c3b9876f135e0084063827907ea0a44149831d017a05442a284bc80430004085810d016202e42fb85b904d209cc010874100e20fd40718315002201142a181cf0ab90186000805b0086260c4c288c90d7624741388d9a80af0004085810d0bee041408084e500c20004083805700ca02e40588073011601bc04385cb0b9e1dcc3b7826d1ca6436c09987590eca01c4016833f02fa151c03381250139019e35d8fd10141019600081070031015e00b844d00ad0186000805b0086260c47588c90a82146449f4057816202a4039862b00dd011e16c82f1052d00f6226803c801b00041be814b027e04f4195835120da21aa003c0ff001a01fc0238006800b001402b403f81020bc47869105073a00fc03240058012001402b8383017d015e7ae8010800b00140ae404f82760172026c2d505a6013401883310295013603f813680771174033803a809701dc01e4015811a0052024c08d01bd010604680d2807b02344c5403b811a010201bc08d019d00a604680f2804f02340424019889a005e00b800100322294094808d0032229400b800112822654027891f1046020c4764019811a00044a08019004e26044ca804f054208443b785690c5a263c232812112ed009e04680170002066c093805d01da024c04f81590eda089a00cc08d132a005c00085d30b9e247c093898e802f006400b401f81de03e408e811b015600ca001c0d105a212ec001810d00a20b7200bc941002e02341e0804f12ee260446585d107a611942b686310ee21dbc6ce845305860044476801f01aa015c028898d004e247a00fcd9d009e3ab42d3891f00a2229401e80c0803b03e40ac808f0efa0464085825f0299006638a8969040a013a00bc08d132900564c5844d010900261c1805c800f025400c80748003023401b8009002a00744c5800101663d7445186eb2375000604680091316159401b8015003a000400382111146005c3b987710ede26bc28688eb0092015c17889671306115c0148981123a10cc00f8974805312ec27290d31e5d005e004898b236e3854712845d0ba2261404b8974800f0234004898b0aca00dc00a801d0a760bec00b84ab000e00a47268f51130a38c44ba40298ee61dbc72986511f6a23ac7db8f93097603440be819709ca25d426a8984800f027c02091251301000604680091316159401b801d0a76001c00b84ab1e6223ac000826d1f6a07643b487670ec2028c3908d9512ce449c4c284a50b9e393489183e308ba25d41e680d121d5001e0038009011a262c01b801d0c162aa46b9802912ce171401d891d0ba63f841379154807700740048037011a262c003802912ce17142b2853b1e62002c47583a91dda167428688c90b9e073c3a38e4f130900a6004803b0e2a25d2003c009011a262c01b801d05f600ec4ba85df0052259c00280490c060f5426380e101be072c3a682a908ba001a014c009006e02344c582fb007625d41ee802901ad00ee0048565003a084445180150ba238543b8876f0a1a23ac02480571e62259c4c1801f123900de49f8009801200dc046894a806f002400e8161001200dc38a893c806f00ec00e8565002a002401b853b0ba211447ee893b000a3d74064403b807600244a0845d08ca024449e403b889a007201bc01d0b8a171c026893a8013005400e853b011200dc2378f5d224a04ec24c849d0012058c228801c806f0224059803701ca035a01bcf5d002b00740088453002a00dc1288980806f08e400e4015817e007400a801100d6001400e803b002a0044025805d0816368c3b08d95006e04ec4ba8f5108ba039400484988097018402e4015802200748178015003a14ec09c804b12ce23ac49f80df0a3223240ec80a3803a14ec7da87611b2a1da43908e530a3223242b28305224e261425285cf1c9a0f8c22e806712ea0ffc26b90bc809700742298010807700444c5803788a6007200ac015003b00740278037014e004201bc03b005a00dc042801d009e453c3b885d100860f4c02580051c6e01cc05883a1010d012e06b801d808604ec237801d0022113c4398070803b11bc0258037010a00ec01685651d721dc438287730e42))) (q (q (ReplayFast.packedGroup 4 0x1b242e9800708ea02d415280c5105e0152005c087001300240068003002e05e400c80130092038401d80da8013006449f4007800200240078003002a001c0af8078800f00040048093000e035c005802501e9002e0038029001e003400b800b0132032400d81131ac612246ae401b8002003c06480070052002c00180d7002a006c01b854d009a013a00dc05f002d0026003800f002e002c020801d0052006c06480090226017a004c00100110076007801700f2006e7ae80c2800f00040108017000e002600e80c2800f00040038119028203dc011800f00420e9c08f80010016010406480790006006c545810302920ec2003c0010016008c020800f004201e406b8003087a10fc2fd85ef002a0024008812b01f205341be814b011e381c6ed815500f6044409180cd000d008e0008003002a035c21f843d01e2053402e402181ae10f421f800101ba006e0008017000600540a680c2801f002c06b800f05f600dc0208051102a107c065400f802e035c00580a70022038c00080d70006005c00580a70022006c2f7800f033a053a007c00f01c601fc186815a803738d47cd91a900fa029409a400b802e08e400c80d700360bb401f800b127d006e00080d7000604ac00c800d0002016c464893f1d6e260a009c00100b6012a006c027007a) (ReplayFast.packedGroup 2 0x2600380090016007c01b400b801e002c00180150012001c23a8069013e010c00080070242003405b801708c218bc3b986b5002601b404d844f0022053411181168027005c006846104da01c41e885cd0486022a007c00b0006005400480430142001c00b800f058a11f402a400f802e003423087350ee2)) (q (ReplayFast.packedGroup 1 0x5740008009000e000c002805d002a053400681ff08ea002c0a98053007100360008003000e00540a685df037a002e000837d08ea107408b4005800a) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25090 : (runProg 6 (evenMask 217) (s25090,get4 s25090 0) p25090).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h74 h77 h78 h79 h96 h103 h104 h110 h122 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u73 := (R u79 (R u78 (R u77 Z626 77) 78) 79)
  have u69 := (R u79 (R u78 (R u77 Z627 77) 78) 79)
  have u93 := (R u79 (R u78 (R u77 Z628 77) 78) 79)
  have u109 := (R u79 (R u78 (R u77 Z629 77) 78) 79)
  have u14 := (R u78 Z652 78)
  have u15 := (R u79 Z705 79)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s25090 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4442 u32 32) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1118,(R Z6098 u64 64),Z1118,Z1118⟩,⟨Z2207,(R Z7156 u74 74),Z2207,Z2207⟩,(R u124 (R Z3100 u122 122) 124)⟩,⟨⟨(R u78 Z274 78),Z4654,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1305,(R Z6510 u104 104),Z1305,Z1305⟩,⟨(R u46 Z2458 46),Z7416,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3420⟩,⟨⟨(R u79 (R u77 Z732 77) 79),Z5389,(R u79 (R u77 Z732 77) 79),(R u79 (R u77 Z732 77) 79)⟩,⟨Z1568,Z6780,Z1568,Z1568⟩,⟨(R u124 Z2703 124),Z7586,(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3692⟩,⟨⟨Z938,(R (R (R Z5625 u32 32) u96 96) u109 109),Z938,Z938⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z6981 u64 64),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R (R Z7822 u64 64) u104 104),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩,(R (R Z4138 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u73 73),(R (R Z4464 u32 32) u96 96),(R (R (R u65 Z34 65) u69 69) u73 73),(R (R (R u65 Z34 65) u69 69) u73 73)⟩,⟨Z1151,Z6194,Z1151,Z1151⟩,⟨Z2242,(R Z7196 u104 104),Z2242,Z2242⟩,(R (R Z3207 u110 110) u122 122)⟩,⟨⟨(R u4 Z346 4),(R (R Z5118 u32 32) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1358,(R Z6567 u64 64),Z1358,Z1358⟩,⟨Z2507,(R Z7447 u104 104),Z2507,Z2507⟩,Z3498⟩,⟨⟨(R u79 Z748 79),(R (R Z5437 u32 32) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1729,Z6827,Z1729,Z1729⟩,⟨(R u117 Z2740 117),Z7665,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3778⟩,⟨⟨Z969,(R (R Z5645 u32 32) u96 96),Z969,Z969⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z7041 u74 74),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,(R u57 Z2918 57),Z4236⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4508,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1180,Z6361,Z1180,Z1180⟩,⟨(R u124 Z2285 124),(R Z7237 u64 64),(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3292⟩,⟨⟨Z464,(R Z5231 u93 93),Z464,Z464⟩,⟨Z1392,(R Z6652 u64 64),Z1392,Z1392⟩,⟨Z2598,Z7480,Z2598,Z2598⟩,Z3563⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5514 u32 32) u93 93) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1787 u39 39),(R Z6882 u64 64),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u53 Z2758 53),(R Z7699 u104 104),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3809⟩,⟨⟨(R u68 Z1008 68),Z5707,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2047,(R (R Z7081 u64 64) u74 74),Z2047,Z2047⟩,(R (R u121 Z2945 121) u122 122),Z4324⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4598,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1230 u96 96),(R Z6426 u104 104),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2404,(R (R Z7282 u64 64) u104 104),Z2404,Z2404⟩,Z3359⟩,⟨⟨(R u4 Z560 4),Z5325,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1471 u13 13),(R Z6730 u64 64),(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨Z2663,Z7529,Z2663,Z2663⟩,Z3595⟩,⟨⟨Z892,(R (R Z5596 u32 32) u96 96),Z892,Z892⟩,⟨(R u4 Z1831 4),Z6933,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2805,(R (R Z7758 u64 64) u104 104),Z2805,Z2805⟩,Z3873⟩,⟨⟨Z1076,Z5846,Z1076,Z1076⟩,⟨Z2145,(R (R Z7117 u64 64) u74 74),Z2145,Z2145⟩,(R u124 (R u121 Z3029 121) 124),(R Z4394 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4446 u32 32) u96 96),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1124,(R Z6118 u74 74),Z1124,Z1124⟩,⟨Z2216,(R (R (R Z7162 u64 64) u74 74) u104 104),Z2216,Z2216⟩,Z3105⟩,⟨⟨(R Z304 u39 39),Z4670,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1316,Z6533,Z1316,Z1316⟩,⟨(R u46 Z2465 46),Z7424,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3427⟩,⟨⟨(R u79 Z736 79),Z5401,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u79 Z1598 79),(R Z6787 u104 104),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2715,(R Z7604 u64 64),Z2715,Z2715⟩,Z3725⟩,⟨⟨Z945,(R (R (R Z5630 u32 32) u96 96) u109 109),Z945,Z945⟩,⟨Z1931,(R Z7000 u64 64),Z1931,Z1931⟩,⟨(R Z2881 u64 64),(R Z7840 u104 104),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z4154⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4468 u32 32) u96 96),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1158,(R Z6232 u64 64),Z1158,Z1158⟩,⟨(R Z2267 u60 60),Z7204,(R Z2267 u60 60),(R Z2267 u60 60)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u4 Z353 4),(R (R Z5122 u32 32) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1368,(R Z6597 u64 64),Z1368,Z1368⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7455 u104 104),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3506⟩,⟨⟨Z758,(R (R Z5442 u32 32) u96 96),Z758,Z758⟩,⟨Z1740,(R Z6838 u64 64),Z1740,Z1740⟩,⟨(R u117 Z2744 117),(R Z7673 u104 104),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3784⟩,⟨⟨(R u4 Z978 4),(R (R Z5652 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u103 Z2016 103),(R Z7048 u74 74),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u57 Z2928 57),Z4274⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4560 u109 109),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1195,Z6374,Z1195,Z1195⟩,⟨(R u46 Z2349 46),(R Z7251 u104 104),(R u46 Z2349 46),(R u46 Z2349 46)⟩,(R u124 Z3302 124)⟩,⟨⟨(R Z515 u15 15),(R (R (R Z5239 u32 32) u96 96) u109 109),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1415 u32 32),(R (R Z6670 u64 64) u104 104),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2608 u122 122),Z7492,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3575⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5519 u32 32) u93 93) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1791 u39 39),(R Z6887 u74 74),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u53 Z2762 53),Z7710,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3828⟩,⟨⟨(R u68 Z1015 68),Z5770,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2055 u39 39),(R Z7087 u74 74),(R Z2055 u39 39),(R Z2055 u39 39)⟩,(R u57 Z2954 57),Z4344⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4624 u109 109),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1235,(R Z6448 u64 64),Z1235,Z1235⟩,⟨(R u103 Z2432 103),(R Z7292 u64 64),(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3378⟩,⟨⟨(R u4 Z566 4),(R (R Z5343 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1505,(R Z6740 u74 74),Z1505,Z1505⟩,⟨Z2669,Z7544,Z2669,Z2669⟩,Z3633⟩,⟨⟨Z899,(R (R Z5610 u32 32) u96 96),Z899,Z899⟩,⟨(R u4 Z1837 4),(R Z6940 u104 104),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2817 53),(R Z7767 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3877⟩,⟨⟨Z1093,Z5914,Z1093,Z1093⟩,⟨(R u46 Z2154 46),(R Z7126 u74 74),(R u46 Z2154 46),(R u46 Z2154 46)⟩,(R u121 Z3039 121),(R (R Z4423 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4451 u32 32) u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1128,(R Z6130 u74 74),Z1128,Z1128⟩,⟨Z2230,Z7188,Z2230,Z2230⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u103 Z317 103),Z4694,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R (R Z1337 u74 74) u122 122),Z6541,(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨Z2486,Z7429,Z2486,Z2486⟩,Z3471⟩,⟨⟨(R u79 Z740 79),(R (R (R Z5418 u32 32) u93 93) u96 96),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u1 Z1663 1),(R Z6800 u104 104),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2728 53),Z7635,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3732⟩,⟨⟨Z954,(R (R Z5634 u32 32) u96 96),Z954,Z954⟩,⟨(R u46 Z1939 46),(R Z7025 u104 104),(R u46 Z1939 46),(R u46 Z1939 46)⟩,Z2900,Z4174⟩⟩,⟨⟨⟨Z88,(R Z4484 u109 109),Z88,Z88⟩,⟨Z1163,Z6318,Z1163,Z1163⟩,⟨Z2272,(R Z7221 u104 104),Z2272,Z2272⟩,Z3237⟩,⟨⟨(R u68 Z371 68),(R Z5130 u109 109),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1375,Z6610,Z1375,Z1375⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7462 u104 104),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3534⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),Z5493,(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨Z1749,(R Z6857 u104 104),Z1749,Z1749⟩,⟨(R u117 Z2749 117),Z7679,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3793⟩,⟨⟨(R u4 Z986 4),Z5668,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z7069 u74 74),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,(R u121 Z2937 121),Z4287⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4570,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1209,(R Z6398 u64 64),Z1209,Z1209⟩,⟨(R u46 Z2354 46),(R Z7264 u64 64),(R u46 Z2354 46),(R u46 Z2354 46)⟩,Z3331⟩,⟨⟨(R u79 Z538 79),(R (R Z5245 u32 32) u96 96),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u124 Z1424 124),(R Z6688 u64 64),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2623,(R Z7506 u104 104),Z2623,Z2623⟩,Z3583⟩,⟨⟨Z864,(R Z5571 u93 93),Z864,Z864⟩,⟨(R u103 Z1803 103),(R Z6899 u74 74),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u117 Z2782 117),(R Z7735 u104 104),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3835⟩,⟨⟨(R u53 Z1027 53),(R Z5794 u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u57 Z2089 57),(R Z7098 u74 74),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3011 57),Z4356⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4632 u109 109),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1265 121),(R Z6470 u104 104),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u79 Z2437 79),Z7403,(R u79 Z2437 79),(R u79 Z2437 79)⟩,Z3385⟩,⟨⟨(R u68 Z589 68),(R (R Z5347 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u78 Z1543 78),Z6749,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2679,(R Z7555 u104 104),Z2679,Z2679⟩,Z3641⟩,⟨⟨Z908,(R (R Z5615 u32 32) u96 96),Z908,Z908⟩,⟨(R u68 Z1854 68),(R Z6958 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2834 117),(R (R Z7786 u64 64) u104 104),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3883⟩,⟨⟨Z1104,Z5998,Z1104,Z1104⟩,⟨(R (R Z2186 u74 74) u122 122),(R Z7135 u74 74),(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,(R u124 Z3086 124),(R (R Z4432 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4456 u32 32) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1135,(R Z6162 u74 74),Z1135,Z1135⟩,⟨Z2238,Z7192,Z2238,Z2238⟩,(R Z3180 u64 64)⟩,⟨⟨(R u4 Z339 4),(R (R Z5089 u32 32) u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1341,Z6557,Z1341,Z1341⟩,⟨(R (R Z2502 u104 104) u110 110),Z7434,(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,Z3489⟩,⟨⟨(R u79 (R u77 Z744 77) 79),(R (R Z5433 u32 32) u96 96),(R u79 (R u77 Z744 77) 79),(R u79 (R u77 Z744 77) 79)⟩,⟨(R u65 Z1700 65),Z6820,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2736 53),(R Z7646 u104 104),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3756⟩,⟨⟨Z964,(R (R Z5639 u32 32) u96 96),Z964,Z964⟩,⟨Z1969,(R Z7036 u64 64),Z1969,Z1969⟩,(R Z2908 u104 104),(R (R Z4203 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4494,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1176,(R Z6346 u64 64),Z1176,Z1176⟩,⟨(R u124 Z2280 124),Z7230,(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3259⟩,⟨⟨(R u1 Z389 1),(R (R Z5209 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1388,(R Z6630 u104 104),Z1388,Z1388⟩,⟨Z2581,(R Z7474 u104 104),Z2581,Z2581⟩,Z3547⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R (R (R Z5509 u32 32) u93 93) u96 96),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨Z1762,(R Z6871 u104 104),Z1762,Z1762⟩,⟨(R u53 Z2754 53),Z7688,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3800⟩,⟨⟨(R u68 Z999 68),(R Z5685 u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2042,(R Z7074 u74 74),Z2042,Z2042⟩,(R u121 Z2941 121),(R (R Z4317 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4584,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1218,Z6414,Z1218,Z1218⟩,⟨(R u46 Z2362 46),(R Z7272 u104 104),(R u46 Z2362 46),(R u46 Z2362 46)⟩,Z3352⟩,⟨⟨(R u4 Z551 4),Z5297,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u124 Z1436 124),(R Z6713 u74 74),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2646,(R Z7516 u104 104),Z2646,Z2646⟩,Z3589⟩,⟨⟨Z888,(R (R Z5591 u32 32) u96 96),Z888,Z888⟩,⟨(R u4 Z1822 4),Z6905,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2786 117),(R Z7753 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3854⟩,⟨⟨(R u117 Z1053 117),(R Z5831 u109 109),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u121 Z2123 121),(R Z7110 u74 74),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3015 57),(R Z4374 u93 93)⟩⟩,⟨⟨⟨(R Z253 u14 14),(R Z4646 u109 109),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1288,Z6493,Z1288,Z1288⟩,⟨(R u103 (R u79 Z2447 79) 103),Z7411,(R u103 (R u79 Z2447 79) 103),(R u103 (R u79 Z2447 79) 103)⟩,Z3413⟩,⟨⟨(R u78 (R u77 Z681 77) 78),Z5356,(R u78 (R u77 Z681 77) 78),(R u78 (R u77 Z681 77) 78)⟩,⟨(R (R Z1548 u93 93) u96 96),Z6756,(R (R Z1548 u93 93) u96 96),(R (R Z1548 u93 93) u96 96)⟩,⟨(R u124 Z2694 124),Z7576,(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3651⟩,⟨⟨Z915,(R (R Z5620 u32 32) u96 96),Z915,Z915⟩,⟨Z1871,Z6973,Z1871,Z1871⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7806 u104 104),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩,Z3910⟩,⟨⟨Z1114,Z6042,Z1114,Z1114⟩,⟨Z2194,(R (R Z7144 u64 64) u74 74),Z2194,Z2194⟩,(R u124 Z3096 124),(R (R (R Z4438 u32 32) u96 96) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4443 u32 32) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1119,(R Z6100 u64 64),Z1119,Z1119⟩,⟨Z2210,(R (R Z7158 u74 74) u104 104),Z2210,Z2210⟩,(R u124 (R Z3101 u122 122) 124)⟩,⟨⟨(R Z277 u69 69),Z4658,(R Z277 u69 69),(R Z277 u69 69)⟩,⟨Z1310,Z6526,Z1310,Z1310⟩,⟨Z2459,(R Z7417 u104 104),Z2459,Z2459⟩,Z3422⟩,⟨⟨(R u79 (R u77 Z733 77) 79),(R Z5390 u109 109),(R u79 (R u77 Z733 77) 79),(R u79 (R u77 Z733 77) 79)⟩,⟨Z1571,Z6781,Z1571,Z1571⟩,⟨(R u124 Z2707 124),(R Z7596 u64 64),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3696⟩,⟨⟨Z940,(R (R (R Z5626 u32 32) u96 96) u109 109),Z940,Z940⟩,⟨Z1924,(R Z6986 u104 104),Z1924,Z1924⟩,⟨Z2859,(R Z7834 u104 104),Z2859,Z2859⟩,(R (R Z4140 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4465 u32 32) u96 96),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1153,Z6202,Z1153,Z1153⟩,⟨Z2243,Z7200,Z2243,Z2243⟩,(R (R Z3209 u110 110) u122 122)⟩,⟨⟨(R u4 Z347 4),(R (R (R Z5119 u32 32) u96 96) u109 109),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1363,(R Z6568 u64 64),Z1363,Z1363⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7448,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3500⟩,⟨⟨(R u79 Z749 79),(R (R Z5438 u32 32) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1734,(R Z6828 u64 64),Z1734,Z1734⟩,⟨(R u117 Z2741 117),(R Z7666 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3780⟩,⟨⟨Z970,(R (R Z5646 u32 32) u96 96),Z970,Z970⟩,⟨(R Z1975 u110 110),(R Z7042 u74 74),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u57 Z2920 57),(R (R Z4262 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4510,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1181,Z6362,Z1181,Z1181⟩,⟨(R u124 Z2287 124),(R Z7242 u104 104),(R u124 Z2287 124),(R u124 Z2287 124)⟩,(R u124 Z3295 124)⟩,⟨⟨(R Z466 u14 14),(R (R Z5235 u32 32) u96 96),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1393,(R Z6654 u104 104),Z1393,Z1393⟩,⟨Z2599,Z7481,Z2599,Z2599⟩,Z3566⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5515 u32 32) u93 93) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1788 u39 39),(R Z6883 u64 64),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u53 Z2759 53),Z7703,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3823⟩,⟨⟨(R u68 Z1010 68),(R Z5761 u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2050,(R Z7083 u74 74),Z2050,Z2050⟩,(R u57 Z2951 57),Z4334⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4602,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1232 u96 96),Z6430,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2407,Z7285,Z2407,Z2407⟩,Z3373⟩,⟨⟨(R u4 Z561 4),(R (R (R Z5327 u32 32) u93 93) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1472 u13 13),(R Z6733 u74 74),(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨Z2665,(R Z7530 u64 64),Z2665,Z2665⟩,Z3596⟩,⟨⟨Z894,(R (R Z5597 u32 32) u96 96),Z894,Z894⟩,⟨(R u4 Z1833 4),Z6934,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2807 53),Z7760,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3874⟩,⟨⟨Z1087,Z5855,Z1087,Z1087⟩,⟨(R u46 Z2147 46),(R Z7118 u74 74),(R u46 Z2147 46),(R u46 Z2147 46)⟩,(R u121 Z3036 121),(R Z4402 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4448 u32 32) u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1125,(R Z6122 u74 74),Z1125,Z1125⟩,⟨Z2217,(R Z7165 u74 74),Z2217,Z2217⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z4678,(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨Z1319,Z6536,Z1319,Z1319⟩,⟨(R u46 Z2467 46),Z7426,(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3428⟩,⟨⟨(R u79 Z737 79),Z5402,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u79 Z1599 79),Z6791,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u53 Z2721 53),(R Z7606 u104 104),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3726⟩,⟨⟨Z947,(R (R (R Z5631 u32 32) u96 96) u109 109),Z947,Z947⟩,⟨(R u46 Z1933 46),(R Z7010 u104 104),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R Z2883 u64 64),(R (R Z7841 u64 64) u104 104),(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R Z4158 u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4476,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1160,Z6294,Z1160,Z1160⟩,⟨(R Z2268 u60 60),(R Z7209 u104 104),(R Z2268 u60 60),(R Z2268 u60 60)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u68 Z361 68),(R (R Z5123 u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1370,(R Z6600 u64 64),Z1370,Z1370⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7456,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3527⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z5452,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1743,(R Z6847 u64 64),Z1743,Z1743⟩,⟨(R u117 Z2745 117),(R Z7675 u104 104),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3786⟩,⟨⟨(R u4 Z980 4),(R Z5664 u109 109),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u103 Z2022 103),(R Z7051 u74 74),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u57 Z2929 57),Z4278⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4562,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1203 u32 32),(R Z6378 u104 104),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u46 Z2350 46),Z7255,(R u46 Z2350 46),(R u46 Z2350 46)⟩,(R u124 Z3307 124)⟩,⟨⟨Z517,(R (R Z5240 u32 32) u96 96),Z517,Z517⟩,⟨(R Z1418 u60 60),(R (R Z6672 u64 64) u104 104),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R Z2610 u122 122),Z7501,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3577⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5520 u32 32) u93 93) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u103 Z1796 103),(R Z6889 u74 74),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u53 Z2763 53),(R Z7712 u104 104),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3829⟩,⟨⟨(R u68 Z1016 68),Z5772,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2056,(R (R Z7089 u74 74) u104 104),Z2056,Z2056⟩,(R u57 Z2955 57),Z4346⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4626 u109 109),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u57 Z1239 57),Z6450,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u79 Z2434 79),Z7399,(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3380⟩,⟨⟨(R u68 Z577 68),(R (R (R Z5344 u32 32) u96 96) u109 109),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1507,(R (R Z6742 u74 74) u104 104),Z1507,Z1507⟩,⟨Z2670,(R Z7545 u64 64),Z2670,Z2670⟩,Z3635⟩,⟨⟨Z901,(R (R Z5611 u32 32) u96 96),Z901,Z901⟩,⟨(R u4 Z1838 4),Z6944,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2819 53),(R Z7768 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3880⟩,⟨⟨Z1098,Z5923,Z1098,Z1098⟩,⟨Z2164,(R (R Z7127 u64 64) u74 74),Z2164,Z2164⟩,(R u121 Z3040 121),(R (R Z4424 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4452 u32 32) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1129,(R Z6138 u74 74),Z1129,Z1129⟩,⟨Z2235,Z7189,Z2235,Z2235⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u103 (R u79 Z327 79) 103),Z4708,(R u103 (R u79 Z327 79) 103),(R u103 (R u79 Z327 79) 103)⟩,⟨(R (R Z1338 u74 74) u122 122),Z6542,(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨Z2487,Z7431,Z2487,Z2487⟩,Z3472⟩,⟨⟨(R u79 Z741 79),(R Z5424 u93 93),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R u65 Z1689 65),Z6804,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2729 53),(R Z7637 u104 104),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3735⟩,⟨⟨Z956,(R (R Z5636 u32 32) u96 96),Z956,Z956⟩,⟨(R u46 Z1942 46),(R (R Z7026 u64 64) u104 104),(R u46 Z1942 46),(R u46 Z1942 46)⟩,Z2903,Z4182⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4486,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1165,(R Z6326 u104 104),Z1165,Z1165⟩,⟨(R u124 Z2274 124),Z7227,(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3246⟩,⟨⟨(R u68 Z372 68),Z5179,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1377,Z6622,Z1377,Z1377⟩,⟨Z2560,Z7466,Z2560,Z2560⟩,Z3538⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z5494,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1755,Z6860,Z1755,Z1755⟩,⟨(R u117 Z2750 117),(R Z7681 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3794⟩,⟨⟨(R u4 Z987 4),Z5670,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z7070 u74 74),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R u121 Z2938 121),Z4288⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4574,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1211,(R Z6400 u64 64),Z1211,Z1211⟩,⟨(R u46 Z2356 46),(R Z7266 u104 104),(R u46 Z2356 46),(R u46 Z2356 46)⟩,Z3337⟩,⟨⟨(R Z543 u73 73),(R (R Z5246 u32 32) u96 96),(R Z543 u73 73),(R Z543 u73 73)⟩,⟨(R u124 Z1429 124),Z6702,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2634,Z7510,Z2634,Z2634⟩,Z3585⟩,⟨⟨Z882,(R (R Z5588 u32 32) u96 96),Z882,Z882⟩,⟨(R u103 Z1808 103),(R (R Z6900 u64 64) u74 74),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u117 Z2783 117),Z7736,(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3837⟩,⟨⟨(R u53 Z1032 53),(R Z5817 u109 109),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u57 Z2095 57),(R (R Z7101 u74 74) u104 104),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3012 57),Z4362⟩⟩,⟨⟨⟨Z228,(R Z4634 u109 109),Z228,Z228⟩,⟨(R u121 Z1270 121),Z6486,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u103 Z2444 103),(R Z7405 u104 104),(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3386⟩,⟨⟨(R u68 Z590 68),(R (R Z5348 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1544,Z6750,Z1544,Z1544⟩,⟨Z2689,(R (R Z7556 u64 64) u104 104),Z2689,Z2689⟩,Z3642⟩,⟨⟨Z911,(R (R Z5616 u32 32) u96 96),Z911,Z911⟩,⟨(R u68 Z1859 68),Z6959,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z7790 u64 64),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩,Z3884⟩,⟨⟨Z1105,(R Z6006 u104 104),Z1105,Z1105⟩,⟨(R (R (R Z2187 u74 74) u110 110) u122 122),(R (R Z7136 u64 64) u74 74),(R (R (R Z2187 u74 74) u110 110) u122 122),(R (R (R Z2187 u74 74) u110 110) u122 122)⟩,(R u124 Z3087 124),(R (R Z4433 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4461 u32 32) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1136,(R (R Z6166 u64 64) u74 74),Z1136,Z1136⟩,⟨Z2239,Z7193,Z2239,Z2239⟩,Z3199⟩,⟨⟨(R u4 Z340 4),(R (R (R Z5102 u32 32) u93 93) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1346,Z6561,Z1346,Z1346⟩,⟨(R Z2503 u110 110),Z7435,(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3491⟩,⟨⟨(R u79 (R u77 Z745 77) 79),(R (R Z5434 u32 32) u96 96),(R u79 (R u77 Z745 77) 79),(R u79 (R u77 Z745 77) 79)⟩,⟨(R u65 Z1703 65),Z6821,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2737 117),(R Z7651 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3763⟩,⟨⟨Z966,(R (R Z5641 u32 32) u96 96),Z966,Z966⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z7038 u74 74),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,(R Z2909 u104 104),(R (R Z4204 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4498,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1177,(R Z6348 u64 64),Z1177,Z1177⟩,⟨Z2281,Z7231,Z2281,Z2281⟩,Z3260⟩,⟨⟨(R u1 Z396 1),Z5215,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1389,Z6634,Z1389,Z1389⟩,⟨Z2582,(R Z7476 u104 104),Z2582,Z2582⟩,Z3548⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R (R (R Z5511 u32 32) u93 93) u96 96),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨Z1763,(R Z6872 u104 104),Z1763,Z1763⟩,⟨(R u53 Z2755 53),(R Z7691 u104 104),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3801⟩,⟨⟨(R u68 Z1002 68),Z5689,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2044,(R Z7075 u74 74),Z2044,Z2044⟩,(R u121 Z2942 121),(R (R Z4318 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4586,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1221,Z6416,Z1221,Z1221⟩,⟨(R u46 Z2365 46),Z7276,(R u46 Z2365 46),(R u46 Z2365 46)⟩,Z3353⟩,⟨⟨(R u4 Z554 4),Z5305,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1441 u96 96),Z6716,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2649,Z7520,Z2649,Z2649⟩,Z3591⟩,⟨⟨Z889,(R (R Z5592 u32 32) u96 96),Z889,Z889⟩,⟨(R u4 Z1825 4),Z6906,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2787 117),(R Z7754 u104 104),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3861⟩,⟨⟨(R u117 Z1056 117),(R Z5837 u109 109),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R Z2131 u73 73) u109 109),(R (R Z7112 u74 74) u104 104),(R (R Z2131 u73 73) u109 109),(R (R Z2131 u73 73) u109 109)⟩,(R u124 (R u121 Z3026 121) 124),(R Z4382 u93 93)⟩⟩,⟨⟨⟨(R Z254 u14 14),(R Z4648 u109 109),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1299,Z6494,Z1299,Z1299⟩,⟨Z2454,Z7412,Z2454,Z2454⟩,Z3415⟩,⟨⟨(R u78 (R u77 Z686 77) 78),Z5380,(R u78 (R u77 Z686 77) 78),(R u78 (R u77 Z686 77) 78)⟩,⟨Z1553,(R Z6758 u104 104),Z1553,Z1553⟩,⟨(R u124 Z2697 124),(R Z7577 u64 64),(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3677⟩,⟨⟨Z916,(R (R Z5621 u32 32) u96 96),Z916,Z916⟩,⟨(R u53 Z1879 53),(R Z6976 u104 104),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2845 117),(R (R Z7807 u64 64) u104 104),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3914⟩,⟨⟨Z1115,Z6061,Z1115,Z1115⟩,⟨Z2196,(R (R Z7146 u74 74) u104 104),Z2196,Z2196⟩,(R u124 Z3097 124),(R (R (R Z4439 u32 32) u96 96) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4444 u32 32) u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1120,(R Z6102 u74 74),Z1120,Z1120⟩,⟨Z2212,(R (R Z7160 u74 74) u104 104),Z2212,Z2212⟩,(R u124 (R Z3102 u122 122) 124)⟩,⟨⟨Z281,Z4668,Z281,Z281⟩,⟨Z1313,(R Z6530 u64 64),Z1313,Z1313⟩,⟨Z2461,Z7421,Z2461,Z2461⟩,Z3424⟩,⟨⟨(R u79 (R u77 Z734 77) 79),(R Z5396 u109 109),(R u79 (R u77 Z734 77) 79),(R u79 (R u77 Z734 77) 79)⟩,⟨(R u79 Z1596 79),Z6782,(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨(R u124 Z2709 124),Z7597,(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3719⟩,⟨⟨Z941,(R (R (R Z5627 u32 32) u96 96) u109 109),Z941,Z941⟩,⟨Z1928,Z6990,Z1928,Z1928⟩,⟨Z2878,(R Z7835 u104 104),Z2878,Z2878⟩,Z4142⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4466 u32 32) u96 96),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1156,(R Z6210 u104 104),Z1156,Z1156⟩,⟨Z2264,(R Z7201 u64 64),Z2264,Z2264⟩,Z3211⟩,⟨⟨(R u4 Z351 4),(R (R Z5120 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1364,Z6570,Z1364,Z1364⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7450,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3501⟩,⟨⟨(R u79 Z751 79),(R (R Z5439 u32 32) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1735,(R Z6833 u104 104),Z1735,Z1735⟩,⟨(R u117 Z2742 117),(R Z7667 u104 104),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3782⟩,⟨⟨(R u4 Z973 4),(R (R Z5648 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z7043 u74 74),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,(R u57 Z2922 57),(R (R Z4264 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4512,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1182,Z6364,Z1182,Z1182⟩,⟨Z2290,Z7246,Z2290,Z2290⟩,(R u124 Z3296 124)⟩,⟨⟨Z493,(R (R Z5237 u32 32) u96 96),Z493,Z493⟩,⟨Z1394,(R Z6662 u104 104),Z1394,Z1394⟩,⟨Z2602,(R Z7482 u64 64),Z2602,Z2602⟩,Z3568⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5516 u32 32) u93 93) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1789,(R Z6884 u74 74),Z1789,Z1789⟩,⟨(R u53 Z2760 53),(R Z7704 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3826⟩,⟨⟨(R u68 Z1012 68),(R Z5766 u109 109),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2052 u39 39),(R Z7084 u74 74),(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R u57 Z2952 57),(R Z4338 u109 109)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4618,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1233 u96 96),Z6442,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2413,(R Z7286 u64 64),Z2413,Z2413⟩,Z3375⟩,⟨⟨(R u4 Z563 4),(R (R Z5340 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1473 u13 13),(R Z6734 u74 74),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨Z2666,(R Z7538 u64 64),Z2666,Z2666⟩,Z3613⟩,⟨⟨Z895,(R (R Z5608 u32 32) u96 96),Z895,Z895⟩,⟨(R u4 Z1834 4),Z6935,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2808 53),Z7761,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3875⟩,⟨⟨Z1088,Z5868,Z1088,Z1088⟩,⟨(R u46 Z2149 46),(R Z7119 u74 74),(R u46 Z2149 46),(R u46 Z2149 46)⟩,(R u121 Z3037 121),(R (R Z4421 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4449 u32 32) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1126,(R Z6126 u74 74),Z1126,Z1126⟩,⟨Z2220,(R Z7170 u74 74),Z2220,Z2220⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u79 Z315 79),Z4680,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1325,Z6537,Z1325,Z1325⟩,⟨(R u46 Z2469 46),Z7427,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3469⟩,⟨⟨(R u79 Z738 79),Z5403,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R (R Z1601 u93 93) u96 96),(R Z6792 u64 64),(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨(R u53 Z2725 53),Z7616,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3727⟩,⟨⟨Z948,(R (R Z5632 u32 32) u96 96),Z948,Z948⟩,⟨(R u46 Z1935 46),(R Z7015 u64 64),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2890,(R (R Z7842 u64 64) u104 104),Z2890,Z2890⟩,Z4166⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4478,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1161,Z6298,Z1161,Z1161⟩,⟨Z2269,Z7212,Z2269,Z2269⟩,(R Z3234 u64 64)⟩,⟨⟨(R u68 Z365 68),(R (R Z5125 u32 32) u96 96),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1373,Z6602,Z1373,Z1373⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7459,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3530⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z5472,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1744,Z6848,Z1744,Z1744⟩,⟨(R u117 Z2747 117),(R Z7676 u104 104),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3787⟩,⟨⟨(R u4 Z982 4),Z5665,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z7052 u64 64) u74 74),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,(R u121 Z2935 121),(R Z4282 u109 109)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4564,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1205,Z6382,Z1205,Z1205⟩,⟨(R u46 Z2351 46),(R Z7256 u64 64),(R u46 Z2351 46),(R u46 Z2351 46)⟩,(R Z3314 u96 96)⟩,⟨⟨(R Z518 u15 15),(R (R Z5241 u32 32) u96 96),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R (R Z1419 u32 32) u60 60),Z6682,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R Z2611 u122 122),Z7503,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3581⟩,⟨⟨(R u65 Z854 65),(R Z5530 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u103 Z1797 103),(R Z6890 u74 74),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u117 Z2780 117),(R Z7721 u104 104),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3830⟩,⟨⟨Z1018,Z5773,Z1018,Z1018⟩,⟨Z2083,(R Z7093 u74 74),Z2083,Z2083⟩,(R u57 Z2956 57),Z4350⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4628 u109 109),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u57 Z1242 57),Z6453,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u103 Z2435 103),Z7400,(R u103 Z2435 103),(R u103 Z2435 103)⟩,Z3382⟩,⟨⟨(R u68 Z580 68),(R (R Z5345 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1509,(R Z6746 u74 74),Z1509,Z1509⟩,⟨Z2673,(R Z7546 u104 104),Z2673,Z2673⟩,Z3637⟩,⟨⟨Z903,(R (R Z5612 u32 32) u96 96),Z903,Z903⟩,⟨(R u68 Z1848 68),(R Z6945 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2821 53),(R Z7781 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3881⟩,⟨⟨Z1101,Z5962,Z1101,Z1101⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z7128 u74 74),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,(R u121 Z3041 121),(R (R Z4429 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4453 u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1130,(R Z6142 u74 74),Z1130,Z1130⟩,⟨Z2236,Z7190,Z2236,Z2236⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z334,(R (R Z5060 u32 32) u96 96),Z334,Z334⟩,⟨(R (R Z1339 u74 74) u122 122),(R Z6545 u104 104),(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨Z2490,Z7432,Z2490,Z2490⟩,Z3475⟩,⟨⟨(R u79 (R u77 Z742 77) 79),(R Z5427 u93 93),(R u79 (R u77 Z742 77) 79),(R u79 (R u77 Z742 77) 79)⟩,⟨(R u65 Z1692 65),(R Z6805 u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2732 53),Z7641,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3739⟩,⟨⟨Z958,(R (R Z5637 u32 32) u96 96),Z958,Z958⟩,⟨Z1947,(R Z7030 u64 64),Z1947,Z1947⟩,(R Z2906 u104 104),(R (R Z4201 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4488,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1166,Z6330,Z1166,Z1166⟩,⟨(R u124 Z2276 124),Z7228,(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3247⟩,⟨⟨(R u68 Z377 68),(R (R Z5195 u32 32) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1381,(R Z6626 u64 64),Z1381,Z1381⟩,⟨Z2575,(R Z7468 u104 104),Z2575,Z2575⟩,Z3540⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z5495,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1760,(R Z6862 u64 64),Z1760,Z1760⟩,⟨(R u117 Z2751 117),(R Z7686 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3797⟩,⟨⟨(R u4 Z989 4),(R Z5680 u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z7071 u74 74),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,(R u121 Z2939 121),Z4290⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4576,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1212,Z6409,Z1212,Z1212⟩,⟨(R u46 Z2359 46),Z7269,(R u46 Z2359 46),(R u46 Z2359 46)⟩,Z3341⟩,⟨⟨Z546,Z5276,Z546,Z546⟩,⟨(R u124 Z1430 124),(R Z6706 u64 64),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2635,(R Z7511 u64 64),Z2635,Z2635⟩,Z3586⟩,⟨⟨Z885,(R (R Z5589 u32 32) u96 96),Z885,Z885⟩,⟨Z1815,Z6902,Z1815,Z1815⟩,⟨(R u117 Z2784 117),(R Z7740 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3839⟩,⟨⟨(R u53 Z1038 53),(R Z5821 u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u121 Z2112 121),(R Z7105 u74 74),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z3013 57),(R (R (R Z4369 u32 32) u93 93) u96 96)⟩⟩,⟨⟨⟨(R Z249 u14 14),(R Z4642 u109 109),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u121 Z1276 121),(R Z6490 u64 64),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u103 (R u79 Z2445 79) 103),Z7409,(R u103 (R u79 Z2445 79) 103),(R u103 (R u79 Z2445 79) 103)⟩,Z3390⟩,⟨⟨(R u68 Z592 68),(R (R Z5350 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u78 Z1545 78),Z6752,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R Z2690 u60 60),Z7567,(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3645⟩,⟨⟨Z913,(R (R (R Z5617 u32 32) u96 96) u109 109),Z913,Z913⟩,⟨(R u68 Z1860 68),(R Z6970 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2836 117),(R Z7796 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3885⟩,⟨⟨Z1107,Z6018,Z1107,Z1107⟩,⟨(R (R (R Z2188 u74 74) u110 110) u122 122),(R (R Z7139 u74 74) u104 104),(R (R (R Z2188 u74 74) u110 110) u122 122),(R (R (R Z2188 u74 74) u110 110) u122 122)⟩,(R u124 Z3088 124),(R (R Z4434 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4462 u32 32) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1137,(R (R Z6168 u64 64) u74 74),Z1137,Z1137⟩,⟨Z2240,Z7194,Z2240,Z2240⟩,(R (R Z3205 u110 110) u122 122)⟩,⟨⟨(R u4 Z341 4),(R (R Z5115 u32 32) u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1347,Z6562,Z1347,Z1347⟩,⟨(R (R Z2504 u104 104) u110 110),(R Z7438 u104 104),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,Z3493⟩,⟨⟨(R u79 (R u77 Z746 77) 79),(R (R (R Z5435 u32 32) u96 96) u109 109),(R u79 (R u77 Z746 77) 79),(R u79 (R u77 Z746 77) 79)⟩,⟨Z1712,(R Z6823 u104 104),Z1712,Z1712⟩,⟨(R u117 Z2738 117),(R Z7659 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3775⟩,⟨⟨Z967,(R (R Z5642 u32 32) u96 96),Z967,Z967⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z7039 u74 74),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,(R u57 Z2914 57),Z4220⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4500,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1178,Z6350,Z1178,Z1178⟩,⟨(R u124 Z2282 124),(R Z7232 u104 104),(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3263⟩,⟨⟨(R Z461 u14 14),(R (R (R Z5222 u32 32) u93 93) u96 96),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1390,Z6646,Z1390,Z1390⟩,⟨Z2583,(R Z7477 u104 104),Z2583,Z2583⟩,Z3550⟩,⟨⟨(R u78 Z799 78),(R (R (R Z5512 u32 32) u93 93) u96 96),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1764,(R (R Z6873 u64 64) u104 104),Z1764,Z1764⟩,⟨(R u53 Z2756 53),Z7695,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3803⟩,⟨⟨(R u68 Z1004 68),Z5691,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2045,(R (R Z7076 u74 74) u104 104),Z2045,Z2045⟩,(R u121 Z2943 121),(R (R Z4319 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4590 u109 109),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1224,Z6418,Z1224,Z1224⟩,⟨Z2401,(R Z7278 u104 104),Z2401,Z2401⟩,Z3355⟩,⟨⟨(R u4 Z555 4),(R (R Z5314 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1469,Z6719,Z1469,Z1469⟩,⟨Z2660,Z7522,Z2660,Z2660⟩,Z3593⟩,⟨⟨Z890,(R (R Z5593 u32 32) u96 96),Z890,Z890⟩,⟨(R u4 Z1827 4),(R Z6911 u104 104),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2788 117),(R Z7756 u104 104),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3866⟩,⟨⟨(R u117 Z1062 117),Z5839,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2136,(R Z7113 u74 74),Z2136,Z2136⟩,(R u124 (R u121 Z3027 121) 124),(R (R Z4390 u93 93) u109 109)⟩⟩,⟨⟨⟨(R u78 Z268 78),Z4650,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1300,Z6502,Z1300,Z1300⟩,⟨(R u46 Z2455 46),Z7414,(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3417⟩,⟨⟨(R u78 Z692 78),(R Z5382 u109 109),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1564,Z6762,Z1564,Z1564⟩,⟨(R u124 Z2700 124),Z7579,(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3690⟩,⟨⟨Z917,(R (R Z5623 u32 32) u96 96),Z917,Z917⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6977,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7818 u104 104),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩,Z4130⟩,⟨⟨Z1116,Z6070,Z1116,Z1116⟩,⟨Z2198,(R Z7150 u74 74),Z2198,Z2198⟩,(R u124 Z3098 124),(R (R (R Z4440 u32 32) u96 96) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4445 u32 32) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1123,(R Z6114 u74 74),Z1123,Z1123⟩,⟨Z2214,(R (R Z7161 u74 74) u104 104),Z2214,Z2214⟩,(R u124 (R Z3104 u122 122) 124)⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z4669,(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨Z1315,(R Z6532 u64 64),Z1315,Z1315⟩,⟨Z2463,Z7423,Z2463,Z2463⟩,Z3425⟩,⟨⟨(R u79 (R u77 Z735 77) 79),Z5398,(R u79 (R u77 Z735 77) 79),(R u79 (R u77 Z735 77) 79)⟩,⟨Z1597,Z6785,Z1597,Z1597⟩,⟨(R u124 Z2710 124),(R Z7599 u104 104),(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3722⟩,⟨⟨Z943,(R (R (R Z5628 u32 32) u96 96) u109 109),Z943,Z943⟩,⟨(R u46 Z1929 46),(R Z6991 u64 64),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R Z2880 u64 64),(R (R Z7836 u64 64) u104 104),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z4150⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4467 u32 32) u96 96),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1157,Z6226,Z1157,Z1157⟩,⟨(R Z2266 u60 60),Z7203,(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3229⟩,⟨⟨(R u4 Z352 4),(R (R Z5121 u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1367,(R Z6578 u104 104),Z1367,Z1367⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7452 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3505⟩,⟨⟨(R u79 Z756 79),(R (R Z5441 u32 32) u96 96),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨Z1736,Z6837,Z1736,Z1736⟩,⟨(R u117 Z2743 117),(R Z7672 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3783⟩,⟨⟨(R u4 Z976 4),(R (R Z5649 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u103 Z2014 103),(R (R Z7047 u74 74) u104 104),(R u103 Z2014 103),(R u103 Z2014 103)⟩,(R u57 Z2927 57),Z4266⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4558 u109 109),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1186,Z6370,Z1186,Z1186⟩,⟨(R Z2321 u13 13),(R Z7247 u64 64),(R Z2321 u13 13),(R Z2321 u13 13)⟩,(R u124 Z3301 124)⟩,⟨⟨(R Z514 u15 15),(R (R Z5238 u32 32) u96 96),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1396,(R Z6666 u104 104),Z1396,Z1396⟩,⟨(R Z2607 u122 122),(R Z7488 u64 64),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3574⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5517 u32 32) u93 93) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1790 u39 39),(R Z6886 u74 74),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u53 Z2761 53),(R Z7706 u104 104),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3827⟩,⟨⟨(R u68 Z1013 68),Z5768,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z2053 u39 39),(R Z7086 u74 74),(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R u57 Z2953 57),Z4342⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4622 u109 109),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1234 u96 96),(R Z6446 u64 64),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R (R Z2426 u15 15) u39 39),Z7290,(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,Z3376⟩,⟨⟨(R u4 Z564 4),(R (R Z5342 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1500,(R Z6736 u74 74),Z1500,Z1500⟩,⟨Z2667,(R Z7540 u104 104),Z2667,Z2667⟩,Z3620⟩,⟨⟨Z897,(R (R (R Z5609 u32 32) u96 96) u109 109),Z897,Z897⟩,⟨(R u4 Z1836 4),Z6936,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2810 53),(R Z7762 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3876⟩,⟨⟨Z1090,Z5899,Z1090,Z1090⟩,⟨Z2151,(R (R Z7122 u74 74) u104 104),Z2151,Z2151⟩,(R u121 Z3038 121),(R (R Z4422 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4450 u32 32) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1127,(R Z6129 u74 74),Z1127,Z1127⟩,⟨Z2224,(R (R Z7172 u64 64) u74 74),Z2224,Z2224⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u103 (R u79 Z316 79) 103),Z4686,(R u103 (R u79 Z316 79) 103),(R u103 (R u79 Z316 79) 103)⟩,⟨(R Z1336 u122 122),Z6538,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2472,(R Z7428 u104 104),Z2472,Z2472⟩,Z3470⟩,⟨⟨(R u79 Z739 79),Z5410,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1659,Z6794,Z1659,Z1659⟩,⟨(R u53 Z2726 53),(R Z7621 u104 104),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3729⟩,⟨⟨Z952,(R (R Z5633 u32 32) u96 96),Z952,Z952⟩,⟨Z1937,(R Z7021 u64 64),Z1937,Z1937⟩,⟨Z2896,(R Z7852 u64 64),Z2896,Z2896⟩,Z4170⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4482 u109 109),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1162,Z6309,Z1162,Z1162⟩,⟨(R u124 Z2271 124),Z7213,(R u124 Z2271 124),(R u124 Z2271 124)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u68 Z366 68),(R (R Z5126 u32 32) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1374,(R Z6606 u104 104),Z1374,Z1374⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7461,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3531⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z5479,(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨Z1746,(R Z6855 u64 64),Z1746,Z1746⟩,⟨(R u117 Z2748 117),(R (R Z7677 u64 64) u104 104),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3789⟩,⟨⟨(R u4 Z984 4),Z5666,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z7068 u74 74),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,(R u121 Z2936 121),Z4286⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4566,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1207 u32 32),Z6394,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u46 Z2353 46),(R Z7259 u104 104),(R u46 Z2353 46),(R u46 Z2353 46)⟩,Z3321⟩,⟨⟨Z529,(R (R Z5243 u32 32) u96 96),Z529,Z529⟩,⟨(R (R Z1420 u32 32) u60 60),(R Z6686 u64 64),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2613,Z7504,Z2613,Z2613⟩,Z3582⟩,⟨⟨Z859,(R Z5555 u93 93),Z859,Z859⟩,⟨(R u103 Z1802 103),(R (R Z6895 u74 74) u104 104),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u117 Z2781 117),Z7730,(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3833⟩,⟨⟨Z1023,Z5784,Z1023,Z1023⟩,⟨(R u57 Z2086 57),(R Z7097 u74 74),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3010 57),Z4354⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4630 u109 109),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u57 Z1248 57),Z6462,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u103 (R u79 Z2436 79) 103),Z7401,(R u103 (R u79 Z2436 79) 103),(R u103 (R u79 Z2436 79) 103)⟩,Z3384⟩,⟨⟨(R u68 Z581 68),(R (R Z5346 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1518,(R (R Z6747 u64 64) u74 74),Z1518,Z1518⟩,⟨Z2678,Z7550,Z2678,Z2678⟩,Z3639⟩,⟨⟨Z905,(R (R Z5613 u32 32) u96 96),Z905,Z905⟩,⟨(R u68 Z1853 68),Z6957,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2833 117),(R Z7782 u104 104),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3882⟩,⟨⟨Z1103,Z5989,Z1103,Z1103⟩,⟨(R (R (R Z2185 u74 74) u110 110) u122 122),(R (R Z7131 u74 74) u104 104),(R (R (R Z2185 u74 74) u110 110) u122 122),(R (R (R Z2185 u74 74) u110 110) u122 122)⟩,(R u124 Z3084 124),(R (R Z4430 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4454 u32 32) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1134,(R (R Z6146 u74 74) u104 104),Z1134,Z1134⟩,⟨Z2237,Z7191,Z2237,Z2237⟩,Z3158⟩,⟨⟨(R u4 Z335 4),(R (R Z5075 u32 32) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1340 u74 74) u122 122),Z6549,(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,⟨Z2499,(R Z7433 u64 64),Z2499,Z2499⟩,Z3488⟩,⟨⟨(R u79 (R u77 Z743 77) 79),(R (R Z5431 u32 32) u96 96),(R u79 (R u77 Z743 77) 79),(R u79 (R u77 Z743 77) 79)⟩,⟨(R u65 Z1694 65),Z6818,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2735 53),(R Z7642 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3750⟩,⟨⟨Z961,(R (R Z5638 u32 32) u96 96),Z961,Z961⟩,⟨Z1957,(R Z7035 u64 64),Z1957,Z1957⟩,Z2907,(R (R Z4202 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4490,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1167,Z6342,Z1167,Z1167⟩,⟨(R u124 Z2278 124),Z7229,(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3258⟩,⟨⟨(R Z384 u104 104),Z5206,(R Z384 u104 104),(R Z384 u104 104)⟩,⟨Z1387,(R Z6628 u64 64),Z1387,Z1387⟩,⟨Z2576,Z7472,Z2576,Z2576⟩,Z3546⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z5504,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨Z1761,(R Z6869 u104 104),Z1761,Z1761⟩,⟨(R u117 Z2752 117),(R Z7687 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3799⟩,⟨⟨(R u4 Z990 4),(R Z5681 u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u103 Z2029 103),(R Z7072 u74 74),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u121 Z2940 121),Z4298⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4582,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1215,Z6410,Z1215,Z1215⟩,⟨(R u46 Z2360 46),Z7270,(R u46 Z2360 46),(R u46 Z2360 46)⟩,Z3351⟩,⟨⟨(R u4 Z548 4),Z5283,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u124 Z1435 124),(R Z6710 u64 64),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2639,Z7513,Z2639,Z2639⟩,Z3587⟩,⟨⟨Z887,(R (R (R Z5590 u32 32) u96 96) u109 109),Z887,Z887⟩,⟨Z1818,Z6903,Z1818,Z1818⟩,⟨(R u117 Z2785 117),(R Z7747 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3841⟩,⟨⟨(R u53 Z1041 53),(R Z5822 u109 109),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u121 Z2117 121),(R Z7107 u74 74),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z3014 57),(R (R (R Z4370 u32 32) u93 93) u96 96)⟩⟩,⟨⟨⟨(R Z250 u14 14),(R Z4644 u109 109),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R (R Z1282 u73 73) u93 93),(R Z6492 u64 64),(R (R Z1282 u73 73) u93 93),(R (R Z1282 u73 73) u93 93)⟩,⟨(R u79 Z2446 79),(R Z7410 u64 64),(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3412⟩,⟨⟨(R u78 (R u77 Z680 77) 78),(R (R Z5351 u32 32) u96 96),(R u78 (R u77 Z680 77) 78),(R u78 (R u77 Z680 77) 78)⟩,⟨(R u78 Z1546 78),Z6753,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R Z2691 u60 60),(R Z7572 u104 104),(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3647⟩,⟨⟨Z914,(R (R Z5618 u32 32) u96 96),Z914,Z914⟩,⟨(R u68 Z1864 68),Z6971,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2843 117),(R Z7805 u104 104),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3886⟩,⟨⟨Z1113,(R Z6028 u64 64),Z1113,Z1113⟩,⟨Z2189,(R Z7143 u74 74),Z2189,Z2189⟩,(R u124 Z3095 124),(R (R (R Z4437 u32 32) u96 96) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4463 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1146,Z6193,Z1146,Z1146⟩,⟨Z2241,Z7195,Z2241,Z2241⟩,(R Z3206 u122 122)⟩,⟨⟨(R u4 Z345 4),(R (R Z5117 u32 32) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1349,(R Z6565 u64 64),Z1349,Z1349⟩,⟨(R (R Z2506 u104 104) u110 110),Z7442,(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,Z3495⟩,⟨⟨(R u79 (R u77 Z747 77) 79),(R (R Z5436 u32 32) u96 96),(R u79 (R u77 Z747 77) 79),(R u79 (R u77 Z747 77) 79)⟩,⟨Z1724,Z6824,Z1724,Z1724⟩,⟨(R u117 Z2739 117),(R Z7661 u104 104),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3776⟩,⟨⟨Z968,(R (R Z5643 u32 32) u96 96),Z968,Z968⟩,⟨(R Z1973 u104 104),(R Z7040 u74 74),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u57 Z2917 57),(R Z4224 u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4506,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1179,Z6358,Z1179,Z1179⟩,⟨(R u124 Z2284 124),Z7233,(R u124 Z2284 124),(R u124 Z2284 124)⟩,(R u124 Z3291 124)⟩,⟨⟨(R Z462 u14 14),(R Z5228 u93 93),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1391,(R Z6650 u64 64),Z1391,Z1391⟩,⟨Z2585,(R (R Z7478 u64 64) u104 104),Z2585,Z2585⟩,Z3551⟩,⟨⟨Z811,(R (R (R (R Z5513 u32 32) u93 93) u96 96) u109 109),Z811,Z811⟩,⟨Z1765,Z6876,Z1765,Z1765⟩,⟨(R u53 Z2757 53),(R Z7696 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3806⟩,⟨⟨(R u68 Z1006 68),Z5703,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2046,(R Z7080 u74 74),Z2046,Z2046⟩,(R u121 Z2944 121),Z4322⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4594,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1229 u96 96),Z6422,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2402,(R Z7281 u104 104),Z2402,Z2402⟩,Z3357⟩,⟨⟨(R u4 Z557 4),Z5322,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1470 u13 13),(R Z6725 u104 104),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨Z2661,(R Z7525 u104 104),Z2661,Z2661⟩,Z3594⟩,⟨⟨Z891,(R (R Z5594 u32 32) u96 96),Z891,Z891⟩,⟨(R u4 Z1828 4),(R Z6916 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2789 117),(R Z7757 u104 104),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3868⟩,⟨⟨(R (R Z1070 u69 69) u93 93),Z5843,(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,⟨(R u46 Z2137 46),(R Z7116 u74 74),(R u46 Z2137 46),(R u46 Z2137 46)⟩,(R u124 (R u121 Z3028 121) 124),(R (R Z4392 u93 93) u109 109)⟩⟩,⟨⟨⟨(R u78 Z269 78),Z4652,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1302,Z6506,Z1302,Z1302⟩,⟨(R u46 Z2456 46),Z7415,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3418⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u110 110),Z5383,(R (R u78 (R Z704 u74 74) 78) u110 110),(R (R u78 (R Z704 u74 74) 78) u110 110)⟩,⟨Z1566,Z6779,Z1566,Z1566⟩,⟨(R u124 Z2701 124),(R Z7582 u104 104),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3691⟩,⟨⟨Z935,(R (R Z5624 u32 32) u96 96),Z935,Z935⟩,⟨(R u117 Z1903 117),Z6980,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2847 117),(R Z7821 u104 104),(R u117 Z2847 117),(R u117 Z2847 117)⟩,(R (R Z4137 u32 32) u96 96)⟩,⟨⟨Z1117,(R Z6078 u104 104),Z1117,Z1117⟩,⟨Z2200,(R (R Z7152 u74 74) u104 104),Z2200,Z2200⟩,(R u124 (R Z3099 u122 122) 124),(R (R Z4441 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25090 ok25090)
