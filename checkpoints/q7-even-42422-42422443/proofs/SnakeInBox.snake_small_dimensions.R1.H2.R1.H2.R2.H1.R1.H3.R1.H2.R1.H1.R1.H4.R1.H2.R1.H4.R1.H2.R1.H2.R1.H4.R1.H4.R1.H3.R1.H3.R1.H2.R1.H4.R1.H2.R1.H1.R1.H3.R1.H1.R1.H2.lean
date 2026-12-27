import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s28645 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 11543814188) (lf 90117) (lf 90117)) (node (lf 15503515811) (lf 8855464078357723643962) (lf 15503515811) (lf 15503515811)) (node (lf 8707854109071898132620) (lf 127558584303704) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980484301) (lf 1044939577892519968) (lf 16980484301) (lf 16980484301))) (node (node (lf 1646737) (lf 16107233392) (lf 1646737) (lf 1646737)) (node (lf 62125695672361) (lf 1080981566367072342) (lf 62125695672361) (lf 62125695672361)) (node (lf 135804250415303) (lf 7231817309306648477710) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114783975) (lf 8117540266714912718896) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013756563) (lf 123156845821996) (lf 12013756563) (lf 12013756563)) (node (lf 101716906541208) (lf 127558583746580) (lf 101716906541208) (lf 101716906541208)) (node (lf 8523620447) (lf 1044953870738587668) (lf 8523620447) (lf 8523620447)) (node (lf 3277077) (lf 1044957174105358428) (lf 3277077) (lf 3277077))) (node (node (lf 120956615032972) (lf 9372080995515052818484) (lf 120956615032972) (lf 120956615032972)) (node (lf 12027736550504384708614) (lf 1022431475763118118) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9003056068993060733092) (lf 8117504223624242528278) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3277145))) (node (node (node (lf 1138823) (lf 981883683873701940) (lf 1138823) (lf 1138823)) (node (lf 12416589993) (lf 9371927886321861476428) (lf 12416589993) (lf 12416589993)) (node (lf 122059348295822) (lf 7010483400919983849484) (lf 122059348295822) (lf 122059348295822)) (node (lf 16175145169) (lf 8191345248612301635616) (lf 16175145169) (lf 16175145169))) (node (node (lf 1155085) (lf 1144031962157006934) (lf 1155085) (lf 1155085)) (node (lf 3959857203) (lf 1022395190134030348) (lf 3959857203) (lf 3959857203)) (node (lf 12691900403601495359512) (lf 7010501416418004992014) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2072701) (lf 1044953873154506808) (lf 2072701) (lf 2072701))) (node (node (lf 963853893275631750) (lf 9298167914032467279916) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9224227823600260169882) (lf 1022405086678351898) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332690051153) (lf 7010483406417541988374) (lf 53332690051153) (lf 53332690051153)) (lf 3309861)) (node (node (lf 6375563279) (lf 15033172022) (lf 6375563279) (lf 6375563279)) (node (lf 14027399367) (lf 1022431476971077688) (lf 14027399367) (lf 14027399367)) (node (lf 132506789404873) (lf 7969822186842263846938) (lf 132506789404873) (lf 132506789404873)) (lf 3375461))) (node (node (node (lf 1220741) (lf 139646903238710) (lf 1220741) (lf 1220741)) (node (lf 12550758539) (lf 131956025983066) (lf 12550758539) (lf 12550758539)) (node (lf 16174948553) (lf 7010591487311040937996) (lf 16174948553) (lf 16174948553)) (node (lf 2007251) (lf 855774093315112996) (lf 2007251) (lf 2007251))) (node (node (lf 1171595) (lf 810742494550982700) (lf 1171595) (lf 1171595)) (node (lf 93091568025198314593337364) (lf 1022439170599796748) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 104576584816600607743361050) (lf 1044956069359222798) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 17114587327) (lf 999917870841004092) (lf 17114587327) (lf 17114587327))) (node (node (lf 12416393367) (lf 102266661453876) (lf 12416393367) (lf 12416393367)) (node (lf 17114325179) (lf 1022408385615937568) (lf 17114325179) (lf 17114325179)) (node (lf 123710025179345) (lf 8191102048734865047574) (lf 123710025179345) (lf 123710025179345)) (lf 3440955)) (node (node (lf 1335331) (lf 125352379449398) (lf 1335331) (lf 1335331)) (node (lf 1663171) (lf 138003608223804) (lf 1663171) (lf 1663171)) (node (lf 811083) (lf 7674584212968361459744) (lf 811083) (lf 811083)) (lf 3457393))) (node (node (node (lf 204817) (lf 14362386518) (lf 204817) (lf 204817)) (node (lf 1062944631225090188) (lf 139653412798566) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430134467) (lf 7969660050658608447502) (lf 14430134467) (lf 14430134467)) (node (lf 8389566565) (lf 8117396146029278461990) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805715085) (lf 102266124582956) (lf 10805715085) (lf 10805715085)) (node (lf 34638441930791) (lf 1130525561790906382) (lf 34638441930791) (lf 34638441930791)) (node (lf 1567305453124927564) (lf 7010501419716539875348) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 3211529) (lf 8191327254005001420868) (lf 3211529) (lf 3211529))) (node (node (lf 14698111115) (lf 12080578612) (lf 14698111115) (lf 14698111115)) (node (lf 14161584323) (lf 1130525562998865952) (lf 14161584323) (lf 14161584323)) (node (lf 843875) (lf 990874387568099350) (lf 843875) (lf 843875)) (lf 3342663)) (node (node (lf 88255274414891845003001860) (lf 12483231802) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 114912724082829) (lf 127558584139844) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389533805) (lf 7969822190140798730272) (lf 8389533805) (lf 8389533805)) (lf 3416479)))) (node (node (node (node (lf 155655) (lf 1080958476085460999) (lf 155655) (lf 155655)) (node (lf 3288670247) (lf 1135009369001230394) (lf 3288670247) (lf 3288670247)) (node (lf 14966989003) (lf 127558584352862) (lf 14966989003) (lf 14966989003)) (node (lf 7584211047) (lf 1044942876427452448) (lf 7584211047) (lf 7584211047))) (node (node (lf 7379454317793767374980) (lf 16912539772) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1450157) (lf 9298167939321234718810) (lf 1450157) (lf 1450157)) (node (lf 135804653068439) (lf 8117261024846317568014) (lf 135804653068439) (lf 135804653068439)) (node (lf 66528305946681) (lf 936849882932019256) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10182836929063844724740) (lf 11543707692) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 94905178124558541550665770) (lf 1022413882503069718) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8523604055) (lf 7010456384819777716246) (lf 8523604055) (lf 8523604055)) (lf 3277079)) (node (node (lf 4228128795) (lf 102262634922038) (lf 4228128795) (lf 4228128795)) (node (lf 15503777987) (lf 1022418282294476848) (lf 15503777987) (lf 15503777987)) (node (lf 13208400242012121219110) (lf 1044953870872805398) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3473755))) (node (node (node (lf 1204363) (lf 1135006070465789959) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 1144026463994839116) (lf 1400875) (lf 1400875)) (node (lf 62127843418129) (lf 8117288045344570212364) (lf 62127843418129) (lf 62127843418129)) (node (lf 1085497268139327664) (lf 1044926384021225508) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 81000834017446539126980612) (lf 119855828107354) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12148170915) (lf 1022405085738827788) (lf 12148170915) (lf 12148170915)) (node (lf 1008925627905540248) (lf 8191183109130111352846) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 14020088513050675216444) (lf 936853181466918972) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1677910037) (lf 9298194935630231552044) (lf 1677910037) (lf 1677910037)) (node (lf 68723570810925) (lf 1022421579353014298) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332689952801) (lf 7969714098252183502870) (lf 53332689952801) (lf 53332689952801)) (lf 3211569)) (node (node (lf 6375858199) (lf 16912449590) (lf 6375858199) (lf 6375858199)) (node (lf 14564270277) (lf 1022439173552586808) (lf 14564270277) (lf 14564270277)) (node (lf 1080992019110461608) (lf 999883785980313626) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3506533))) (node (node (node (lf 122887) (lf 12483354682) (lf 122887) (lf 122887)) (node (lf 26941055082509) (lf 125359358771296) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085556937) (lf 7969849200743446724620) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023635) (lf 990882084149493796) (lf 2023635) (lf 2023635))) (node (node (lf 3288473615) (lf 8043591158634331406380) (lf 3288473615) (lf 3288473615)) (node (lf 99517816152213) (lf 1022399588314824718) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610245066907) (lf 7969669061156398088212) (lf 122610245066907) (lf 122610245066907)) (node (lf 2089185) (lf 7969930293024530235454) (lf 2089185) (lf 2089185))) (node (node (lf 12416458905) (lf 8855274923874838855732) (lf 12416458905) (lf 12416458905)) (node (lf 12819243169) (lf 137999447195680) (lf 12819243169) (lf 12819243169)) (node (lf 15101321377) (lf 8191147084731138834454) (lf 15101321377) (lf 15101321377)) (lf 3244349)) (node (node (lf 11476967587) (lf 1144040757645852726) (lf 11476967587) (lf 11476967587)) (node (lf 14698504331) (lf 1130517868430622782) (lf 14698504331) (lf 14698504331)) (node (lf 1941731) (lf 7010510433512864399392) (lf 1941731) (lf 1941731)) (lf 3424627))) (node (node (node (lf 598041) (lf 14630469639) (lf 598041) (lf 598041)) (node (lf 11879637135) (lf 16912449656) (lf 11879637135) (lf 11879637135)) (node (lf 981902380672499858) (lf 6789077437138304417806) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16980549813) (lf 8117423167627042734118) (lf 16980549813) (lf 16980549813))) (node (node (lf 14027202705) (lf 8855274919476792344620) (lf 14027202705) (lf 14027202705)) (node (lf 93696104730989123407855654) (lf 1022407285298987028) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14832853197) (lf 792714902304587796) (lf 14832853197) (lf 14832853197)) (node (lf 3326217) (lf 8117540278809540624454) (lf 3326217) (lf 3326217))) (node (node (lf 10805797005) (lf 8265105214304626065460) (lf 10805797005) (lf 10805797005)) (node (lf 55530505183301) (lf 1022418281489170468) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859747) (lf 7674701301061115166742) (lf 1859747) (lf 1859747)) (lf 3490125)) (node (node (lf 99517413531813) (lf 8265105217603160948794) (lf 99517413531813) (lf 99517413531813)) (node (lf 121510062301381) (lf 127558584156230) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315693645) (lf 882793492458733600) (lf 7315693645) (lf 7315693645)) (lf 3539325)))) (node (node (node (node (lf 286731) (lf 1144008871808172039) (lf 286731) (lf 286731)) (node (lf 3825606697) (lf 119860458373196) (lf 3825606697) (lf 3825606697)) (node (lf 14966988943) (lf 666609714691473420) (lf 14966988943) (lf 14966988943)) (node (lf 1657386792662171728) (lf 1044943975939096608) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 9597722763) (lf 17046757502) (lf 9597722763) (lf 9597722763)) (node (lf 1974449) (lf 1144034160576233562) (lf 1974449) (lf 1974449)) (node (lf 9076770979996205891734) (lf 720654009731645454) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1024123) (lf 7674701319752812838968) (lf 1024123) (lf 1024123))) (node (node (lf 12147925139) (lf 8265105209906579554348) (lf 12147925139) (lf 12147925139)) (node (lf 94905178124557991190806554) (lf 1022424877619511318) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 17114603743) (lf 7969687076654419230742) (lf 17114603743) (lf 17114603743)) (lf 3178785)) (node (node (lf 6375612439) (lf 981896874993221686) (lf 6375612439) (lf 6375612439)) (node (lf 1646665) (lf 1022431476434206768) (lf 1646665) (lf 1646665)) (node (lf 128108608413863) (lf 720660606801412122) (lf 128108608413863) (lf 128108608413863)) (lf 3277149))) (node (node (node (lf 1597587) (lf 102263641554998) (lf 1597587) (lf 1597587)) (node (lf 1417387) (lf 125358687682646) (lf 1417387) (lf 1417387)) (node (lf 12396644407632368042000) (lf 7674584201973245181964) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 958515) (lf 7969786163542802956324) (lf 958515) (lf 958515))) (node (node (lf 13758472331) (lf 1135030260460388448) (lf 13758472331) (lf 13758472331)) (node (lf 837768498751226002) (lf 1022418279878557708) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 123159866572952) (lf 7674701296663068655630) (lf 123159866572952) (lf 123159866572952)) (node (lf 1139548161054703836) (lf 127556502716476) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 2214797333) (lf 837768490630168628) (lf 2214797333) (lf 2214797333)) (node (lf 4228341815) (lf 1130517866014703642) (lf 4228341815) (lf 4228341815)) (node (lf 53332287299617) (lf 6789140491931134230550) (lf 53332287299617) (lf 53332287299617)) (lf 3424565)) (node (node (lf 10551960982613441822734) (lf 1144031961552699446) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 15638143177) (lf 124807723647036) (lf 15638143177) (lf 15638143177)) (node (lf 1080992018976014504) (lf 8191210137324945391642) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3424615))) (node (node (node (lf 1171591) (lf 963882479503720524) (lf 1171591) (lf 1171591)) (node (lf 90673421238057828838834188) (lf 138553498501216) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8855446076609772716176) (lf 8117504218126684389388) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1859795) (lf 1044939578160955428) (lf 1859795) (lf 1859795))) (node (node (lf 5435957261) (lf 9297969755648862617644) (lf 5435957261) (lf 5435957261)) (node (lf 134702322458773) (lf 1022413881966198798) (lf 134702322458773) (lf 134702322458773)) (node (lf 9224371956933029609626) (lf 6789122476433113088020) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139654890127584) (lf 8117540274411494113342) (lf 139654890127584) (lf 139654890127584))) (node (node (lf 1269787) (lf 8265060178308352278580) (lf 1269787) (lf 1269787)) (node (lf 1515697) (lf 1022425977802244128) (lf 1515697) (lf 1515697)) (node (lf 15101305041) (lf 7969822184643240591382) (lf 15101305041) (lf 15101305041)) (lf 3547567)) (node (node (lf 8338730055520019054755) (lf 112162668904506) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 51132727140421) (lf 1022439173955239998) (lf 51132727140421) (lf 51132727140421)) (node (lf 1859787) (lf 7674638256163890004000) (lf 1859787) (lf 1859787)) (lf 3408249))) (node (node (node (lf 1253511) (lf 15033171975) (lf 1253511) (lf 1253511)) (node (lf 12819193999) (lf 8412697199984778100822) (lf 12819193999) (lf 12819193999)) (node (lf 52232775720983) (lf 7305586271203111387150) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523817079) (lf 855780690384879664) (lf 8523817079) (lf 8523817079))) (node (node (lf 1812111379) (lf 8043699245025388494892) (lf 1812111379) (lf 1812111379)) (node (lf 31339772813353) (lf 1022421578950361108) (lf 31339772813353) (lf 31339772813353)) (node (lf 16980353229) (lf 855765297222090772) (lf 16980353229) (lf 16980353229)) (node (lf 3260685) (lf 8117540284307098763344) (lf 3260685) (lf 3260685))) (node (node (lf 14832328845) (lf 9298140896832749518900) (lf 14832328845) (lf 14832328845)) (node (lf 918844288368394372) (lf 1022431475628900388) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 130307766132933) (lf 1044939577221431318) (lf 130307766132933) (lf 130307766132933)) (lf 3342673)) (node (node (lf 8412490009117514285188) (lf 9298122885732774887482) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 130306155323533) (lf 1130524466708447312) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315497005) (lf 990879885126238240) (lf 7315497005) (lf 7315497005)) (lf 3441023)))) (node (node (node (node (lf 548899) (lf 12080021511) (lf 548899) (lf 548899)) (node (lf 15637749927) (lf 131955086458956) (lf 15637749927) (lf 15637749927)) (node (lf 122059750981830) (lf 8117243009348296425484) (lf 122059750981830) (lf 122059750981830)) (node (lf 1657386792527724592) (lf 1044949473497317408) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 10403045515) (lf 1035945571099918422) (lf 10403045515) (lf 10403045515)) (node (lf 16174686377) (lf 9372081019704308629600) (lf 16174686377) (lf 16174686377)) (node (lf 66526963769431) (lf 7674566188674247294990) (lf 66526963769431) (lf 66526963769431)) (node (lf 2072827) (lf 7969930289725995352120) (lf 2072827) (lf 2072827))) (node (node (lf 47832447000599) (lf 8486484153190006341676) (lf 47832447000599) (lf 47832447000599)) (node (lf 1126004372998078634) (lf 1022435872735952918) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 17114587351) (lf 6125039690877872898070) (lf 17114587351) (lf 17114587351)) (lf 3178789)) (node (node (lf 1812127759) (lf 1135019264605519926) (lf 1812127759) (lf 1812127759)) (node (lf 5436416069) (lf 1130525564072607792) (lf 5436416069) (lf 5436416069)) (node (lf 1044962122311188646) (lf 7674566195271317061658) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3440993))) (node (node (node (lf 172037) (lf 119855827861558) (lf 172037) (lf 172037)) (node (lf 1400995) (lf 139652339056726) (lf 1400995) (lf 1400995)) (node (lf 15101206733) (lf 7010555458514021908492) (lf 15101206733) (lf 15101206733)) (node (lf 111830139851395718072385586) (lf 7674674287159932289060) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7527046280383705464964) (lf 1144046255673950320) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 33538930286613) (lf 1022425976460066828) (lf 33538930286613) (lf 33538930286613)) (node (lf 52232909905947) (lf 8117540248023215046670) (lf 52232909905947) (lf 52232909905947)) (node (lf 14093884496544902398014) (lf 990906273405468732) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 5972959257) (lf 1080962874132054068) (lf 5972959257) (lf 5972959257)) (node (lf 1432213954964701238) (lf 1022439171539320858) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 12986944728738332016672) (lf 6789149499130388987926) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3227961)) (node (node (lf 1319065) (lf 1135026961187029046) (lf 1319065) (lf 1319065)) (node (lf 1679563) (lf 124809065988156) (lf 1679563) (lf 1679563)) (node (lf 892971) (lf 738678303845810208) (lf 892971) (lf 892971)) (lf 3285391))) (node (node (node (lf 57349) (lf 1080976069815566412) (lf 57349) (lf 57349)) (node (lf 130303739076749) (lf 138553766936676) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839151123) (lf 8191345237617185357836) (lf 5839151123) (lf 5839151123)) (node (lf 2007157) (lf 1044956070835617828) (lf 2007157) (lf 2007157))) (node (node (lf 9731956877) (lf 981879282806997036) (lf 9731956877) (lf 9731956877)) (node (lf 9002839869819446395028) (lf 1022431474152505358) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332555817037) (lf 7969714097152671875092) (lf 53332555817037) (lf 53332555817037)) (node (lf 3416479) (lf 1044956072580448318) (lf 3416479) (lf 3416479))) (node (node (lf 6107389979) (lf 123157382692916) (lf 6107389979) (lf 6107389979)) (node (lf 4765294659) (lf 1130522264463933472) (lf 4765294659) (lf 4765294659)) (node (lf 15101272225) (lf 882787994900594710) (lf 15101272225) (lf 15101272225)) (lf 3342661)) (node (node (lf 55528894308389) (lf 123157785346106) (lf 55528894308389) (lf 55528894308389)) (node (lf 100344827939109294114947140) (lf 1022431477776384068) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1663147) (lf 1044931881311010848) (lf 1663147) (lf 1663147)) (lf 3187075))) (node (node (node (lf 1384581) (lf 15436144742) (lf 1384581) (lf 1384581)) (node (lf 104465417191566) (lf 8412724221582542372950) (lf 104465417191566) (lf 104465417191566)) (node (lf 103367511405016791359471638) (lf 8191029986742780477454) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8523800679) (lf 127555160473648) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161191059) (lf 9298077842039919706156) (lf 14161191059) (lf 14161191059)) (node (lf 66524279119913) (lf 1022435872601735188) (lf 66524279119913) (lf 66524279119913)) (node (lf 69825498701915) (lf 999880487445430292) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211535) (lf 1044956073788407888) (lf 3211535) (lf 3211535))) (node (node (lf 14832279693) (lf 9371954894725486215220) (lf 14832279693) (lf 14832279693)) (node (lf 1026932878649892996) (lf 1022413883576811558) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 130307497435301) (lf 7969885235038023893014) (lf 130307497435301) (lf 130307497435301)) (lf 3490135)) (node (node (lf 1368103) (lf 9298140900131284402234) (lf 1368103) (lf 1368103)) (node (lf 130306960629901) (lf 1022438076188426328) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175177901) (lf 7674701306558673305632) (lf 16175177901) (lf 16175177901)) (lf 112159246352389))))) (node (node (node (node (node (lf 155653) (lf 11543085063) (lf 155653) (lf 155653)) (node (lf 1035920284480454790) (lf 9371972912422530613306) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8707854107422429315212) (lf 1022439175968505948) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980484269) (lf 7674728328156437577760) (lf 16980484269) (lf 16980484269))) (node (node (lf 1384601) (lf 1089656) (lf 1384601) (lf 1384601)) (node (lf 1369121227708629008) (lf 1135024762164019286) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 119311441649815) (lf 7305604285601620901902) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783959) (lf 8191327243009885143088) (lf 17114783959) (lf 17114783959))) (node (node (lf 14161240211) (lf 125355869110316) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 1022401787874983958) (lf 1531963) (lf 1531963)) (node (lf 69825364451415) (lf 8191345242015231868948) (lf 69825364451415) (lf 69825364451415)) (lf 3293461)) (node (node (lf 120957017686156) (lf 12482723894) (lf 120957017686156) (lf 120957017686156)) (node (lf 14430052551) (lf 1022438072832983078) (lf 14430052551) (lf 14430052551)) (node (lf 9003074083391570215076) (lf 8191291199919214952470) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3359067))) (node (node (node (lf 1204359) (lf 1008905279020367879) (lf 1204359) (lf 1204359)) (node (lf 15637815465) (lf 9371954907919625748556) (lf 15637815465) (lf 15637815465)) (node (lf 1712209) (lf 7231844329804901122060) (lf 1712209) (lf 1712209)) (node (lf 16175145137) (lf 1044956070567182368) (lf 16175145137) (lf 16175145137))) (node (node (lf 42334217707533) (lf 1008926172358901850) (lf 42334217707533) (lf 42334217707533)) (node (lf 3557187619) (lf 1022398488668962828) (lf 3557187619) (lf 3557187619)) (node (lf 12691900407449987383320) (lf 7674638246268285353998) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 68727329235005) (lf 8191345261806441168952) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 117657945956486) (lf 9371954890327439704108) (lf 117657945956486) (lf 117657945956486)) (node (lf 33539064504365) (lf 1130491477735243802) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332690051105) (lf 7231844335302459260950) (lf 53332690051105) (lf 53332690051105)) (lf 3162407)) (node (node (lf 6375858203) (lf 15301640246) (lf 6375858203) (lf 6375858203)) (node (lf 14564270279) (lf 1130517868027969592) (lf 14564270279) (lf 14564270279)) (node (lf 132506789388489) (lf 855768595756974106) (lf 132506789388489) (lf 132506789388489)) (lf 3391845))) (node (node (node (lf 1351813) (lf 139647037456438) (lf 1351813) (lf 1351813)) (node (lf 1417261) (lf 14630715482) (lf 1417261) (lf 1417261)) (node (lf 16175079633) (lf 855760899175579660) (lf 16175079633) (lf 16175079633)) (node (lf 2007219) (lf 882795691481989156) (lf 2007219) (lf 2007219))) (node (node (lf 1187857) (lf 7527082324569524437036) (lf 1187857) (lf 1187857)) (node (lf 93091568025196665124454420) (lf 1130525561656688652) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 104576584825607806998102042) (lf 5903633724897170210836) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1148555360443547838) (lf 127557845057596) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 14563877015) (lf 7896044232040197341236) (lf 14563877015) (lf 14563877015)) (node (lf 12819308721) (lf 1022413883174158368) (lf 12819308721) (lf 12819308721)) (node (lf 15101321433) (lf 6789194535126662774806) (lf 15101321433) (lf 15101321433)) (lf 3506491)) (node (node (lf 2617548835) (lf 1144039658134208566) (lf 2617548835) (lf 2617548835)) (node (lf 1794251) (lf 15571116092) (lf 1794251) (lf 1794251)) (node (lf 811051) (lf 7969732118148251156512) (lf 811051) (lf 811051)) (lf 3482023))) (node (node (node (lf 335889) (lf 14362402902) (lf 335889) (lf 335889)) (node (lf 1062946280693858444) (lf 16107110512) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430134419) (lf 8191020979543525720078) (lf 14430134419) (lf 14430134419)) (node (lf 8389566517) (lf 1044936279760240678) (lf 8389566517) (lf 8389566517))) (node (node (lf 11879456909) (lf 7896044227642150830124) (lf 11879456909) (lf 11879456909)) (node (lf 34638441930775) (lf 127558583697422) (lf 34638441930775) (lf 34638441930775)) (node (lf 1567320846489067596) (lf 7674584206371291693076) (lf 1567320846489067596) (lf 1567320846489067596)) (node (lf 3227913) (lf 1044953873959813188) (lf 3227913) (lf 3227913))) (node (node (lf 14698373275) (lf 138550545711156) (lf 14698373275) (lf 14698373275)) (node (lf 8338874188302428700867) (lf 127558583844896) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876195) (lf 999881586957058070) (lf 1876195) (lf 1876195)) (lf 3375437)) (node (node (lf 99517145063587) (lf 138550948364346) (lf 99517145063587) (lf 99517145063587)) (node (lf 121509793849541) (lf 1022431477910601798) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584194637) (lf 8191183119025716002848) (lf 7584194637) (lf 7584194637)) (lf 3441021)))) (node (node (node (node (lf 286727) (lf 94566053412871) (lf 286727) (lf 286727)) (node (lf 3825541159) (lf 1144016568390189114) (lf 3825541159) (lf 3825541159)) (node (lf 14027415695) (lf 5903597691702104670220) (lf 14027415695) (lf 14027415695)) (node (lf 8523751535) (lf 7674737335355692335136) (lf 8523751535) (lf 8523751535))) (node (node (lf 1138699) (lf 17046683653) (lf 1138699) (lf 1138699)) (node (lf 16174686381) (lf 9371954915616207143002) (lf 16174686381) (lf 16174686381)) (node (lf 9076798002144061571270) (lf 8191048001141289992206) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1693419988264583256) (lf 972878680487854136) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1243006692703223812) (lf 138550008840236) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 94905178124558541550665754) (lf 82470016352278) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123710025195735) (lf 7231817313704694988822) (lf 123710025195735) (lf 123710025195735)) (lf 3326231)) (node (node (lf 6375612443) (lf 1135009369000722486) (lf 6375612443) (lf 6375612443)) (node (lf 127008023044291) (lf 124806381404208) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214782563297027211302) (lf 8191345243114743496726) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3490139))) (node (node (node (lf 1335435) (lf 1144013269854748677) (lf 1335435) (lf 1335435)) (node (lf 3959791659) (lf 9372081008709192351820) (lf 3959791659) (lf 3959791659)) (node (lf 62128917192777) (lf 8191075021639542636556) (lf 62128917192777) (lf 62128917192777)) (node (lf 974965) (lf 6789194542823244169252) (lf 974965) (lf 974965))) (node (node (lf 9887797121270329483268) (lf 1135026961925505114) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12148170899) (lf 1022407284762116108) (lf 12148170899) (lf 12148170899)) (node (lf 123159866687640) (lf 855761998687207438) (lf 123159866687640) (lf 123159866687640)) (node (lf 14020088513050138345532) (lf 972881979022753852) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 2214797335) (lf 1135001672419835948) (lf 2214797335) (lf 2214797335)) (node (lf 1423171021246464044) (lf 1130507970409906202) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 53332555800657) (lf 8117288050842128351254) (lf 53332555800657) (lf 53332555800657)) (lf 3244337)) (node (node (lf 6375858191) (lf 17046683702) (lf 6375858191) (lf 6375858191)) (node (lf 15638012101) (lf 1130525564609478712) (lf 15638012101) (lf 15638012101)) (node (lf 8855486620552901755048) (lf 7674701303260138422298) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3539301))) (node (node (node (lf 188423) (lf 13691297868) (lf 188423) (lf 188423)) (node (lf 33538393350157) (lf 126458870415456) (lf 33538393350157) (lf 33538393350157)) (node (lf 132505178579145) (lf 1044939576550342668) (lf 132505178579145) (lf 132505178579145)) (node (lf 2023603) (lf 999889283538452516) (lf 2023603) (lf 2023603))) (node (node (lf 5435957263) (lf 8264952087519248678956) (lf 5435957263) (lf 5435957263)) (node (lf 101716973625493) (lf 1022401787338113038) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610245001371) (lf 8191029990041315360788) (lf 122610245001371) (lf 122610245001371)) (node (lf 2072817) (lf 8117504245614475083838) (lf 2072817) (lf 2072817))) (node (node (lf 14563942553) (lf 9297996781644673400884) (lf 14563942553) (lf 14563942553)) (node (lf 1564849) (lf 1022421579755667488) (lf 1564849) (lf 1564849)) (node (lf 123709890961617) (lf 1044931880639922198) (lf 123709890961617) (lf 123709890961617)) (lf 3309885)) (node (node (lf 12013838499) (lf 138546787582006) (lf 12013838499) (lf 12013838499)) (node (lf 1679437) (lf 1022435875420307518) (lf 1679437) (lf 1679437)) (node (lf 2056429) (lf 7674593220167616217120) (lf 2056429) (lf 2056429)) (lf 3506547))) (node (node (node (lf 598057) (lf 14630838362) (lf 598057) (lf 598057)) (node (lf 12819243151) (lf 17046683768) (lf 12819243151) (lf 12819243151)) (node (lf 1761367) (lf 675618013457858574) (lf 1761367) (lf 1761367)) (node (lf 16443547829) (lf 828759092486406192) (lf 16443547829) (lf 16443547829))) (node (node (lf 7674638256168252850316) (lf 837764096744439852) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 93696104730989123407855638) (lf 1022413882368851988) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980353243) (lf 7010591491709087449108) (lf 16980353243) (lf 16980353243)) (node (lf 3178765) (lf 8191327255104513048646) (lf 3178765) (lf 3178765))) (node (node (lf 14832378011) (lf 9298122882434240004148) (lf 14832378011) (lf 14832378011)) (node (lf 11953832472922519257092) (lf 124805576097828) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1876069) (lf 7969849206241004863510) (lf 1876069) (lf 1876069)) (lf 3211601)) (node (node (lf 125906229469349) (lf 8412679170193105797178) (lf 125906229469349) (lf 125906229469349)) (node (lf 130306155323589) (lf 1022435876628267088) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315693613) (lf 891800691847692320) (lf 7315693613) (lf 7315693613)) (lf 3359103)))) (node (node (node (node (lf 548875) (lf 918833285130780679) (lf 548875) (lf 548875)) (node (lf 11342766245) (lf 123158993305676) (lf 11342766245) (lf 11342766245)) (node (lf 14966939847) (lf 675616913946230796) (lf 14966939847) (lf 14966939847)) (node (lf 1657386792662171696) (lf 7969930276531855818784) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 10403029131) (lf 981902375571374166) (lf 10403029131) (lf 10403029131)) (node (lf 11879686313) (lf 9372081016405773746266) (lf 11879686313) (lf 11879686313)) (node (lf 9076798002144061472918) (lf 7010483402019495477262) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1040507) (lf 8117423177522647384120) (lf 1040507) (lf 1040507))) (node (node (lf 12147957909) (lf 9298122878036193493036) (lf 12147957909) (lf 12147957909)) (node (lf 105015911276699) (lf 1022431474689376278) (lf 105015911276699) (lf 105015911276699)) (node (lf 14967070935) (lf 8117261029244364079126) (lf 14967070935) (lf 14967070935)) (lf 3211553)) (node (node (lf 4228128783) (lf 1008918473160097846) (lf 4228128783) (lf 4228128783)) (node (lf 4899528773) (lf 1022435874480783408) (lf 4899528773) (lf 4899528773)) (node (lf 135805189808295) (lf 7010483408616565243930) (lf 135805189808295) (lf 135805189808295)) (lf 3318163))) (node (node (node (lf 1597603) (lf 112159246352438) (lf 1597603) (lf 1597603)) (node (lf 11611234467) (lf 131955757547606) (lf 11611234467) (lf 11611234467)) (node (lf 12396716465226405969936) (lf 7969732107153134878732) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 974931) (lf 8191147092427720228900) (lf 974931) (lf 974931))) (node (node (lf 11611021453) (lf 1035953265466703879) (lf 11611021453) (lf 11611021453)) (node (lf 1482805) (lf 124803965485068) (lf 1482805) (lf 1482805)) (node (lf 1794139) (lf 7969849201842958352398) (lf 1794139) (lf 1794139)) (node (lf 2089087) (lf 972886377069330492) (lf 2089087) (lf 2089087))) (node (node (lf 3825410069) (lf 12080037940) (lf 3825410069) (lf 3825410069)) (node (lf 69823216705591) (lf 1022435873004388378) (lf 69823216705591) (lf 69823216705591)) (node (lf 12986944728738600517712) (lf 738672806287671318) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3473717)) (node (node (lf 1318945) (lf 1008926169741606966) (lf 1318945) (lf 1318945)) (node (lf 8560262142083443769540) (lf 124807857881148) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 909421) (lf 8191327230915257237530) (lf 909421) (lf 909421)) (lf 3457383))) (node (node (node (lf 1237127) (lf 981896878013235276) (lf 1237127) (lf 1237127)) (node (lf 97318390292621) (lf 139653010145376) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728595) (lf 8191291194421656813580) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 8117504231320823922724) (lf 1859763) (lf 1859763))) (node (node (lf 3288604689) (lf 9371756731943835041836) (lf 3288604689) (lf 3288604689)) (node (lf 828761849185206420) (lf 124804099702798) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9224362949183415074970) (lf 720657308266528788) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162371) (lf 8191327250706466537534) (lf 3162371) (lf 3162371))) (node (node (lf 3959644179) (lf 9298077846437966217268) (lf 3959644179) (lf 3959644179)) (node (lf 1515681) (lf 1022431475360464928) (lf 1515681) (lf 1515681)) (node (lf 15101304993) (lf 8117396137233185439766) (lf 15101304993) (lf 15101304993)) (lf 3195205)) (node (node (lf 1351717) (lf 9298077849736501100602) (lf 1351717) (lf 1351717)) (node (lf 44535388872717) (lf 1130525565012131902) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859755) (lf 7969786161343779700768) (lf 1859755) (lf 1859755)) (lf 3424633))) (node (node (node (lf 1384583) (lf 15033491552) (lf 1384583) (lf 1384583)) (node (lf 12819161231) (lf 981902374564741206) (lf 12819161231) (lf 12819161231)) (node (lf 48934106488855) (lf 7674521152677973508110) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147495) (lf 936845484885508144) (lf 8121147495) (lf 8121147495))) (node (node (lf 10134659219) (lf 8265060173910305767468) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136309) (lf 1022424877485293588) (lf 66524279136309) (lf 66524279136309)) (node (lf 1135030266232520908) (lf 936830091722719252) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3293453) (lf 8191327260602071187536) (lf 3293453) (lf 3293453))) (node (node (lf 10805747853) (lf 9371927873127721943092) (lf 10805747853) (lf 10805747853)) (node (lf 8412634141899923931268) (lf 1022438072698765348) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 130307766132901) (lf 7674728322658879438870) (lf 130307766132901) (lf 130307766132901)) (lf 3359063)) (node (node (lf 8412526037914533249156) (lf 8265123232001670463546) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 130306960629957) (lf 1022439175163199568) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175177957) (lf 999887084515196960) (lf 16175177957) (lf 16175177957)) (lf 3473791)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12080701492) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879653541) (lf 13691191372) (lf 11879653541) (lf 11879653541)) (node (lf 114362766901390) (lf 6051252709085342334988) (lf 114362766901390) (lf 114362766901390)) (node (lf 16175177961) (lf 8117540257918819696672) (lf 16175177961) (lf 16175177961))) (node (node (lf 11476787339) (lf 1080981567373705302) (lf 11476787339) (lf 11476787339)) (node (lf 16174686353) (lf 1144039658134372452) (lf 16174686353) (lf 16174686353)) (node (lf 66526426882073) (lf 7969714093854136991758) (lf 66526426882073) (lf 66526426882073)) (node (lf 2089211) (lf 8191291218610912624696) (lf 2089211) (lf 2089211))) (node (node (lf 5838921751) (lf 8855419034664868462636) (lf 5838921751) (lf 5838921751)) (node (lf 1126004372998078618) (lf 1022438071759241238) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1144037465621479638) (lf 6493974572352735019030) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3195173)) (node (node (lf 4228079639) (lf 1144026463994478646) (lf 4228079639) (lf 4228079639)) (node (lf 5973286981) (lf 127558583975984) (lf 5973286981) (lf 5973286981)) (node (lf 1108012517094375590) (lf 7969714100451206758426) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3473761))) (node (node (node (lf 303109) (lf 126452897726518) (lf 303109) (lf 303109)) (node (lf 1532075) (lf 123159932829786) (lf 1532075) (lf 1532075)) (node (lf 16174948557) (lf 7674638245168773726220) (lf 16174948557) (lf 16174948557)) (node (lf 2023669) (lf 7969822192339821985828) (lf 2023669) (lf 2023669))) (node (node (lf 1171471) (lf 1144046255808168048) (lf 1171471) (lf 1171471)) (node (lf 31339638464533) (lf 1022431474018287628) (lf 31339638464533) (lf 31339638464533)) (node (lf 104576584825608357357961290) (lf 8191327224318187470862) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 14093884496544365527102) (lf 999913472794427452) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 5973155865) (lf 1135006070465806388) (lf 5973155865) (lf 5973155865)) (node (lf 1564859) (lf 1130525562596212762) (lf 1564859) (lf 1564859)) (node (lf 123710025212121) (lf 747680005542428694) (lf 123710025212121) (lf 123710025212121)) (lf 3309881)) (node (node (lf 15100813465) (lf 1144034160575987766) (lf 15100813465) (lf 15100813465)) (node (lf 13758980291) (lf 138003205521468) (lf 13758980291) (lf 13758980291)) (node (lf 909411) (lf 7010501426313609642016) (lf 909411) (lf 909411)) (lf 3375473))) (node (node (node (lf 139271) (lf 112159246712908) (lf 139271) (lf 139271)) (node (lf 792728653582860428) (lf 139653278580836) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107586627) (lf 5534689832924518449166) (lf 6107586627) (lf 6107586627)) (node (lf 8389599349) (lf 1044957170347261988) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805715087) (lf 1135001672419295276) (lf 10805715087) (lf 10805715087)) (node (lf 1098977826827436180) (lf 1022435872199081998) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 68725987057755) (lf 8191075026037589147668) (lf 68725987057755) (lf 68725987057755)) (node (lf 3514795) (lf 1044957172092092478) (lf 3514795) (lf 3514795))) (node (node (lf 12550627475) (lf 125356405981236) (lf 12550627475) (lf 12550627475)) (node (lf 5570601027) (lf 1022438072430329888) (lf 5570601027) (lf 5570601027)) (node (lf 15101206689) (lf 891795194289553430) (lf 15101206689) (lf 15101206689)) (lf 3162439)) (node (node (lf 55528894341157) (lf 125356808634426) (lf 55528894341157) (lf 55528894341157)) (node (lf 100344827939109294114947084) (lf 1022435875822960708) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1126029664382959786) (lf 828750296393383968) (lf 1126029664382959786) (lf 1126029664382959786)) (lf 3219847))) (node (node (node (lf 1646725) (lf 16107044869) (lf 1646725) (lf 1646725)) (node (lf 104465417158798) (lf 8855446079352376918102) (lf 104465417158798) (lf 104465417158798)) (node (lf 119311441748167) (lf 1044917586451677198) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523800663) (lf 8117423173124600873008) (lf 8523800663) (lf 8523800663))) (node (node (lf 10403111059) (lf 9371864818334892130348) (lf 10403111059) (lf 10403111059)) (node (lf 11511025036863824265240) (lf 1022438071625023508) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6510338139) (lf 8191210134026410508308) (lf 6510338139) (lf 6510338139)) (node (lf 3178773) (lf 8191345279398627213400) (lf 3178773) (lf 3178773))) (node (node (lf 87971266199692) (lf 9371972909123995729972) (lf 87971266199692) (lf 87971266199692)) (node (lf 1630279) (lf 124805710315558) (lf 1630279) (lf 1630279)) (node (lf 134705543946405) (lf 8117459187627968741398) (lf 134705543946405) (lf 134705543946405)) (lf 3178841)) (node (node (lf 10846928731713944436742) (lf 9371927876426256826426) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 8707854109071898132676) (lf 1130524467245318232) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16980484325) (lf 7969849211738563002400) (lf 16980484325) (lf 16980484325)) (lf 1105925))))) (node (node (node (node (node (lf 548869) (lf 11543830572) (lf 548869) (lf 548869)) (node (lf 1384489) (lf 9298239979323086733370) (lf 1384489) (lf 1384489)) (node (lf 8707854109071898083468) (lf 1130525567025397852) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906480301) (lf 8117450185926272122912) (lf 15906480301) (lf 15906480301))) (node (node (lf 1646745) (lf 1106040) (lf 1646745) (lf 1646745)) (node (lf 1369155862660448272) (lf 9372081014206750490710) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 135804250415255) (lf 7674539167076483022862) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577781975) (lf 8191345257408394657840) (lf 16577781975) (lf 16577781975))) (node (node (lf 7748434236364146507923) (lf 126455380754476) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638710399003) (lf 1022405086409916438) (lf 34638710399003) (lf 34638710399003)) (node (lf 6376087639) (lf 5903651740395191353366) (lf 6376087639) (lf 6376087639)) (lf 3326229)) (node (node (lf 2214813719) (lf 981886979388424246) (lf 2214813719) (lf 2214813719)) (node (lf 15503794375) (lf 1130525563401519142) (lf 15503794375) (lf 15503794375)) (node (lf 1892455) (lf 8117540252421261557782) (lf 1892455) (lf 1892455)) (lf 3391835))) (node (node (node (lf 1335431) (lf 1026919677798285319) (lf 1335431) (lf 1335431)) (node (lf 15637881001) (lf 9371972922318135263308) (lf 15637881001) (lf 15637881001)) (node (lf 62128917192781) (lf 7674566187574735667212) (lf 62128917192781) (lf 62128917192781)) (node (lf 132506789224625) (lf 1044957170078826528) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 9887652990688889487364) (lf 1035947770123173978) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3959873587) (lf 1022399588180606988) (lf 3959873587) (lf 3959873587)) (node (lf 123709622509721) (lf 1044931880103051278) (lf 123709622509721) (lf 123709622509721)) (node (lf 14020088513050675347548) (lf 1044956072177795128) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 117657878806662) (lf 8855464070661142249516) (lf 117657878806662) (lf 117657878806662)) (node (lf 68723570860085) (lf 1022413882771505178) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690018385) (lf 7305631311597431685142) (lf 53332690018385) (lf 53332690018385)) (lf 3440941)) (node (node (lf 4228046863) (lf 16107044918) (lf 4228046863) (lf 4228046863)) (node (lf 15638012103) (lf 1022435875017654328) (lf 15638012103) (lf 15638012103)) (node (lf 132506789388457) (lf 936833390257602586) (lf 132506789388457) (lf 132506789388457)) (lf 3424613))) (node (node (node (lf 1613957) (lf 918836587625283642) (lf 1613957) (lf 1613957)) (node (lf 26941055131685) (lf 138553095848026) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101206673) (lf 972854491232043020) (lf 15101206673) (lf 15101206673)) (node (lf 2056439) (lf 936838887815741476) (lf 2056439) (lf 2056439))) (node (node (lf 1140973581) (lf 98967589650476) (lf 1140973581) (lf 1140973581)) (node (lf 101716973740197) (lf 127558583681036) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610379350171) (lf 6789077440436839301140) (lf 122610379350171) (lf 122610379350171)) (node (lf 2089213) (lf 999920069864292412) (lf 2089213) (lf 2089213))) (node (node (lf 12416393365) (lf 8043618184630142189620) (lf 12416393365) (lf 12416393365)) (node (lf 12819308705) (lf 1022418281220735008) (lf 12819308705) (lf 12819308705)) (node (lf 15101321425) (lf 792716001816215574) (lf 15101321425) (lf 15101321425)) (lf 3522875)) (node (node (lf 2885984291) (lf 126451891093558) (lf 2885984291) (lf 2885984291)) (node (lf 1663115) (lf 1022424880303865918) (lf 1663115) (lf 1663115)) (node (lf 614443) (lf 8191093047033168429088) (lf 614443) (lf 614443)) (lf 3359091))) (node (node (node (lf 598033) (lf 14630469637) (lf 598033) (lf 598033)) (node (lf 11879669903) (lf 138554572243056) (lf 11879669903) (lf 11879669903)) (node (lf 14698569923) (lf 5682272792713718054926) (lf 14698569923) (lf 14698569923)) (node (lf 7852564533) (lf 855775192826740774) (lf 7852564533) (lf 7852564533))) (node (node (lf 14026940557) (lf 8043618180232095678508) (lf 14026940557) (lf 14026940557)) (node (lf 31339772698647) (lf 1022399588717477908) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101305051) (lf 8117306064141126238228) (lf 15101305051) (lf 15101305051)) (node (lf 3260681) (lf 8191345268403510935620) (lf 3260681) (lf 3260681))) (node (node (lf 981886983751221386) (lf 139650057355316) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1613893) (lf 1022408385884373028) (lf 1613893) (lf 1613893)) (node (lf 1892579) (lf 127553415643158) (lf 1892579) (lf 1892579)) (lf 3440973)) (node (node (lf 99517413499043) (lf 139650460008506) (lf 99517413499043) (lf 99517413499043)) (node (lf 112713566560397) (lf 1022435875957178438) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194605) (lf 1044936279357587488) (lf 7584194605) (lf 7584194605)) (lf 3473789)))) (node (node (node (node (lf 548871) (lf 94567060668460) (lf 548871) (lf 548871)) (node (lf 3288670245) (lf 9372080998813587701818) (lf 3288670245) (lf 3288670245)) (node (lf 14966988999) (lf 6493893502061884063756) (lf 14966988999) (lf 14966988999)) (node (lf 8523735143) (lf 7969885240535582031904) (lf 8523735143) (lf 8523735143))) (node (node (lf 1006739467) (lf 17046741118) (lf 1006739467) (lf 1006739467)) (node (lf 1450153) (lf 9371972930014716657754) (lf 1450153) (lf 1450153)) (node (lf 8191327264458147414166) (lf 6493974567954688507918) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1693419988264583224) (lf 990893079265771576) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 10182836929063844724740) (lf 139649520484396) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 94905178124558541550600218) (lf 124804636573718) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101321435) (lf 7305604289999667413014) (lf 15101321435) (lf 15101321435)) (lf 3440927)) (node (node (lf 2214780943) (lf 1144016568389681206) (lf 2214780943) (lf 2214780943)) (node (lf 15503909063) (lf 1022424879364341808) (lf 15503909063) (lf 15503909063)) (node (lf 135805324288199) (lf 1044956069896093718) (lf 135805324288199) (lf 135805324288199)) (lf 3539291))) (node (node (node (lf 1597579) (lf 1144013270325116980) (lf 1597579) (lf 1597579)) (node (lf 3959775267) (lf 119861129461846) (lf 3959775267) (lf 3959775267)) (node (lf 62128917192721) (lf 1044923083875680268) (lf 62128917192721) (lf 62128917192721)) (node (lf 958563) (lf 792723698397610020) (lf 958563) (lf 958563))) (node (node (lf 112709673787531) (lf 1144034161180262490) (lf 112709673787531) (lf 112709673787531)) (node (lf 12550824099) (lf 1022408384273760268) (lf 12550824099) (lf 12550824099)) (node (lf 119311374549144) (lf 972855590743670798) (lf 119311374549144) (lf 119311374549144)) (node (lf 114852565098911132447113276) (lf 999903577189630012) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 3825410071) (lf 1144008871808794668) (lf 3825410071) (lf 3825410071)) (node (lf 1423205656064065580) (lf 1022424877887946778) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 53332555800609) (lf 8191075027137100775446) (lf 53332555800609) (lf 53332555800609)) (lf 3260721)) (node (node (lf 10551960982613844508694) (lf 1035945568885194806) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 14564335817) (lf 127558584041528) (lf 14564335817) (lf 14564335817)) (node (lf 1049465172316979368) (lf 7969849208440028119066) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3359079))) (node (node (node (lf 319495) (lf 13690830855) (lf 319495) (lf 319495)) (node (lf 33538124849165) (lf 131956428636256) (lf 33538124849165) (lf 33538124849165)) (node (lf 123709085556881) (lf 8191237151226128269324) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056403) (lf 7674701308757696561188) (lf 2056403) (lf 2056403))) (node (node (lf 2214731789) (lf 8486313016404165951532) (lf 2214731789) (lf 2214731789)) (node (lf 134702591025317) (lf 1022405085873045518) (lf 134702591025317) (lf 134702591025317)) (node (lf 9224371956933029675210) (lf 7969687075554907602964) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2072801) (lf 8191291221909447508030) (lf 2072801) (lf 2072801))) (node (node (lf 14564139161) (lf 9371783757939645825076) (lf 14564139161) (lf 14564139161)) (node (lf 1564833) (lf 1130507970812559392) (lf 1564833) (lf 1564833)) (node (lf 15101305049) (lf 828744798835245078) (lf 15101305049) (lf 15101305049)) (lf 3162431)) (node (node (lf 12013854883) (lf 139646433427510) (lf 12013854883) (lf 12013854883)) (node (lf 44535388921925) (lf 1130522266477199422) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941707) (lf 792721499374354464) (lf 1941707) (lf 1941707)) (lf 3252619))) (node (node (node (lf 79791760605869320014184452) (lf 15033171973) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12819194023) (lf 139654889193596) (lf 12819194023) (lf 12819194023)) (node (lf 48934106587207) (lf 7010438366023221690382) (lf 48934106587207) (lf 48934106587207)) (node (lf 138554908639412) (lf 8191183127821809025072) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 1204243) (lf 9371783753541599313964) (lf 1204243) (lf 1204243)) (node (lf 93696104730988573316399126) (lf 1022418280415428628) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101305037) (lf 7674674278363839266836) (lf 15101305037) (lf 15101305037)) (node (lf 3195149) (lf 1044953874094030918) (lf 3195149) (lf 3195149))) (node (node (lf 10403094669) (lf 9371909858729212428340) (lf 10403094669) (lf 10403094669)) (node (lf 125907840311491) (lf 1022424878559035428) (lf 125907840311491) (lf 125907840311491)) (node (lf 13134604257418382426180) (lf 8117423158830949711894) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3244369)) (node (node (lf 125906229502117) (lf 8855401027962940342330) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912724033677) (lf 1130522267685158992) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389501005) (lf 936836688792485920) (lf 8389501005) (lf 8389501005)) (lf 3383707)))) (node (node (node (node (lf 286739) (lf 918833289090400308) (lf 286739) (lf 286739)) (node (lf 11879653543) (lf 125358016593996) (lf 11879653543) (lf 11879653543)) (node (lf 14966939791) (lf 7231799293808627335180) (lf 14966939791) (lf 14966939791)) (node (lf 13577312605488510795824) (lf 8117504229121800667168) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11476770955) (lf 1008923973335646294) (lf 11476770955) (lf 11476770955)) (node (lf 11879686289) (lf 9371972933313251541088) (lf 11879686289) (lf 11879686289)) (node (lf 9076798001593970114710) (lf 7231844330904412749838) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007707) (lf 8191210153817619808312) (lf 1007707) (lf 1007707))) (node (node (lf 810731505810817156) (lf 9371909854331165917228) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015911211163) (lf 1130517865746268182) (lf 105015911211163) (lf 105015911211163)) (node (lf 140202699612375) (lf 8191048005539336503318) (lf 140202699612375) (lf 140202699612375)) (lf 3244321)) (node (node (lf 6375612431) (lf 1035940071326974006) (lf 6375612431) (lf 6375612431)) (node (lf 5436416071) (lf 1022438073504071728) (lf 5436416071) (lf 5436416071)) (node (lf 1108013067185963206) (lf 7231844337501482516506) (lf 1108013067185963206) (lf 1108013067185963206)) (lf 3375457))) (node (node (node (lf 7158066364012550996100) (lf 1089590) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550774955) (lf 14362280022) (lf 12550774955) (lf 12550774955)) (node (lf 12396716473473078755344) (lf 8191093036038052151308) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 974899) (lf 1044931881579446308) (lf 974899) (lf 974899))) (node (node (lf 13758505101) (lf 125353386246244) (lf 13758505101) (lf 13758505101)) (node (lf 31339638579237) (lf 1022421578413490188) (lf 31339638579237) (lf 31339638579237)) (node (lf 52233044189211) (lf 8117423154432903200782) (lf 52233044189211) (lf 52233044189211)) (node (lf 14093884496544902529118) (lf 999907975236206652) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 5972893717) (lf 981883680853508148) (lf 5972893717) (lf 5972893717)) (node (lf 8523341883) (lf 1130522264061280282) (lf 8523341883) (lf 8523341883)) (node (lf 12986944728738600517664) (lf 7010501420816051503126) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3408183)) (node (node (lf 6509830169) (lf 1035947767908483126) (lf 6509830169) (lf 6509830169)) (node (lf 1663051) (lf 124808529051708) (lf 1663051) (lf 1663051)) (node (lf 893027) (lf 8191345245313766752282) (lf 893027) (lf 893027)) (lf 3391851))) (node (node (node (lf 1368199) (lf 1008918475777507404) (lf 1368199) (lf 1368199)) (node (lf 97318390243469) (lf 131956697071716) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107619411) (lf 8117540246923703418892) (lf 6107619411) (lf 6107619411)) (node (lf 1728691) (lf 8117540260117842952228) (lf 1728691) (lf 1728691))) (node (node (lf 5436088337) (lf 837764092583657516) (lf 5436088337) (lf 5436088337)) (node (lf 1098979476296319140) (lf 1022424877082640398) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9224371956382669815962) (lf 7010483405318030360596) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195139) (lf 1044953873557159998) (lf 3195139) (lf 3195139))) (node (node (lf 6107127827) (lf 117659824472116) (lf 6107127827) (lf 6107127827)) (node (lf 1450145) (lf 1130517866417356832) (lf 1450145) (lf 1450145)) (node (lf 15101272273) (lf 8191183113528157863958) (lf 15101272273) (lf 15101272273)) (lf 3227973)) (node (node (lf 55528357404707) (lf 117660227125306) (lf 55528357404707) (lf 55528357404707)) (node (lf 51132727140365) (lf 127558584090686) (lf 51132727140365) (lf 51132727140365)) (node (lf 2056395) (lf 8117360113933724549152) (lf 2056395) (lf 2056395)) (lf 3449251))) (node (node (node (lf 1646727) (lf 15301910628) (lf 1646727) (lf 1646727)) (node (lf 104465417191590) (lf 9298140915524447191126) (lf 104465417191590) (lf 104465417191590)) (node (lf 52232641372183) (lf 7969669057857863204878) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147479) (lf 972874282441343024) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403094675) (lf 8412634126500250615852) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136297) (lf 1022431474555158548) (lf 66524279136297) (lf 66524279136297)) (node (lf 1826911) (lf 972858889278554132) (lf 1826911) (lf 1826911)) (node (lf 3326221) (lf 1044953874765119568) (lf 3326221) (lf 3326221))) (node (node (lf 14832378005) (lf 8412724202890844700724) (lf 14832378005) (lf 14832378005)) (node (lf 1026930679425286276) (lf 1022439172210409508) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 134705812644037) (lf 8117450180428713984022) (lf 134705812644037) (lf 134705812644037)) (lf 3408215)) (node (node (lf 8412526040113556504708) (lf 8855419042361449857082) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 121509793800333) (lf 1130525566220091472) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980517101) (lf 7231979448788838760480) (lf 16980517101) (lf 16980517101)) (lf 3506559)))) (node (node (node (node (lf 1138821) (lf 963869285364187188) (lf 1138821) (lf 1138821)) (node (lf 12416524453) (lf 138552156323916) (lf 12416524453) (lf 12416524453)) (node (lf 122059750981774) (lf 6493974566855176880140) (lf 122059750981774) (lf 122059750981774)) (node (lf 16175177937) (lf 8191327234213792120864) (lf 16175177937) (lf 16175177937))) (node (node (lf 11476885643) (lf 117656804851798) (lf 11476885643) (lf 11476885643)) (node (lf 1466419) (lf 1135033558257041510) (lf 1466419) (lf 1466419)) (node (lf 66526963769369) (lf 8117288046444081840142) (lf 66526963769369) (lf 66526963769369)) (node (lf 2056411) (lf 8117540271112959230008) (lf 2056411) (lf 2056411))) (node (node (lf 84023517546404981246148614) (lf 9298140892434703007788) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1126004372998013082) (lf 1130525562327777302) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1843297) (lf 6789122477532624715798) (lf 1843297) (lf 1843297)) (lf 3227941)) (node (node (lf 6375563287) (lf 14362001462) (lf 6375563287) (lf 6375563287)) (node (lf 5973352521) (lf 124806918275128) (lf 5973352521) (lf 5973352521)) (node (lf 132506789404901) (lf 8117288053041151606810) (lf 132506789404901) (lf 132506789404901)) (lf 3490145))) (node (node (node (lf 565253) (lf 131950455947318) (lf 565253) (lf 565253)) (node (lf 1400971) (lf 125358956118106) (lf 1400971) (lf 1400971)) (node (lf 14027432081) (lf 7969786150348663422988) (lf 14027432081) (lf 14027432081)) (node (lf 2056437) (lf 8117396144929766834212) (lf 2056437) (lf 2056437))) (node (node (lf 1215980696489771014) (lf 139647037456504) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 33538661720085) (lf 1022435872064864268) (lf 33538661720085) (lf 33538661720085)) (node (lf 104576584825608357357961242) (lf 1044953870335934478) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 115457101795695841518534718) (lf 127557308121148) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10268893333) (lf 1144013269854765108) (lf 10268893333) (lf 10268893333)) (node (lf 17114325179) (lf 127558583795738) (lf 17114325179) (lf 17114325179)) (node (lf 15101321437) (lf 7305658333195195957270) (lf 15101321437) (lf 15101321437)) (lf 3359035)) (node (node (lf 1319057) (lf 1135030259721961526) (lf 1319057) (lf 1319057)) (node (lf 14698520779) (lf 124809334456380) (lf 14698520779) (lf 14698520779)) (node (lf 909387) (lf 7231862355198526914592) (lf 909387) (lf 909387)) (lf 3408241))) (node (node (node (lf 204807) (lf 1135019265344110668) (lf 204807) (lf 204807)) (node (lf 1062946280693907620) (lf 131956831289446) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6107586579) (lf 5903624714399380570126) (lf 6107586579) (lf 6107586579)) (node (lf 8121131109) (lf 1044931881713664038) (lf 8121131109) (lf 8121131109))) (node (node (lf 11879456911) (lf 1144008871808253996) (lf 11879456911) (lf 11879456911)) (node (lf 1098979476296204436) (lf 1022438071222370318) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 68725718605901) (lf 1044923084412551188) (lf 68725718605901) (lf 68725718605901)) (node (lf 3383707) (lf 7674737355146901635140) (lf 3383707) (lf 3383707))) (node (node (lf 14698111123) (lf 126455917625396) (lf 14698111123) (lf 14698111123)) (node (lf 13356277955) (lf 1130524463487221792) (lf 13356277955) (lf 13356277955)) (node (lf 8302034753247350751392) (lf 936831191234347030) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3211591)) (node (node (lf 88253503491431971867082756) (lf 126456320278586) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 100344827939107644646129676) (lf 1022438074846249028) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941613) (lf 7010591498306157215776) (lf 1941613) (lf 1941613)) (lf 3375485))) (node (node (node (lf 1253521) (lf 16107217008) (lf 1253521) (lf 1253521)) (node (lf 104465014505614) (lf 9371954913417183887446) (lf 104465014505614) (lf 104465014505614)) (node (lf 122610110881991) (lf 5903651735997144842254) (lf 122610110881991) (lf 122610110881991)) (node (lf 8523800631) (lf 7969930285327948841008) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013723795) (lf 117659287601196) (lf 12013723795) (lf 12013723795)) (node (lf 12416622761) (lf 1022439171136667668) (lf 12416622761) (lf 12416622761)) (node (lf 69825498701911) (lf 8117540251321749930004) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195157) (lf 1044956074325278808) (lf 3195157) (lf 3195157))) (node (node (lf 120957017735316) (lf 1035926878395613236) (lf 120957017735316) (lf 120957017735316)) (node (lf 56630687883331) (lf 1022424878693253158) (lf 56630687883331) (lf 56630687883331)) (node (lf 9003074085041039229124) (lf 8191246163922941165590) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3211609)) (node (node (lf 88859811120682653817520134) (lf 8855446063959214129210) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8117504253868195217548) (lf 1022439175700070488) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906676941) (lf 8117423164328507850784) (lf 15906676941) (lf 15906676941)) (lf 810742494416699399))))) (node (node (node (node (node (lf 90119) (lf 1035922479140667399) (lf 90119) (lf 90119)) (node (lf 2751782949) (lf 9372026955618059157562) (lf 2751782949) (lf 2751782949)) (node (lf 14027415751) (lf 127558584336476) (lf 14027415751) (lf 14027415751)) (node (lf 9298240007367613317292) (lf 8191237162221244547104) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1646761) (lf 16912523388) (lf 1646761) (lf 1646761)) (node (lf 11216124826914660876304) (lf 8412724223781565628506) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 122609976533143) (lf 7969687072256372719630) (lf 122609976533143) (lf 122609976533143)) (node (lf 139654554501334) (lf 855785088431390776) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 1220629) (lf 131952938975276) (lf 1220629) (lf 1220629)) (node (lf 33539064422427) (lf 1130491477466808342) (lf 33539064422427) (lf 33539064422427)) (node (lf 8523604059) (lf 693636810013884438) (lf 8523604059) (lf 8523604059)) (lf 3162391)) (node (node (lf 2214813711) (lf 1026922976333217846) (lf 2214813711) (lf 2214813711)) (node (lf 14430036163) (lf 127558583894054) (lf 14430036163) (lf 14430036163)) (node (lf 13208400242012121219142) (lf 8191327228716233981974) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3440987))) (node (node (node (lf 1597575) (lf 1035926877187244039) (lf 1597575) (lf 1597575)) (node (lf 8560118009301034123428) (lf 1035940072535146572) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 53331750395921) (lf 7969714092754625363980) (lf 53331750395921) (lf 53331750395921)) (node (lf 16174948529) (lf 6789149506826970382372) (lf 16174948529) (lf 16174948529))) (node (node (lf 9887797105876965343236) (lf 1080983766396960858) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12550840499) (lf 1022401787203895308) (lf 12550840499) (lf 12550840499)) (node (lf 123159866687688) (lf 7010591488410552565774) (lf 123159866687688) (lf 123159866687688)) (node (lf 14020088513050675347516) (lf 891817184522125372) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1253401) (lf 9298185928430976794668) (lf 1253401) (lf 1253401)) (node (lf 68723570860077) (lf 124804905009178) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690018337) (lf 7674566193072293806102) (lf 53332690018337) (lf 53332690018337)) (lf 3522861)) (node (node (lf 6375530511) (lf 983094) (lf 6375530511) (lf 6375530511)) (node (lf 14027399365) (lf 1022438074040942648) (lf 14027399365) (lf 14027399365)) (node (lf 1080992019110461640) (lf 972862187813437466) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3457381))) (node (node (node (lf 1105927) (lf 12483338298) (lf 1105927) (lf 1105927)) (node (lf 33538393350181) (lf 139652607492186) (lf 33538393350181) (lf 33538393350181)) (node (lf 16174948497) (lf 7674701295563557027852) (lf 16174948497) (lf 16174948497)) (node (lf 2023651) (lf 972867685371576356) (lf 2023651) (lf 2023651))) (node (node (lf 2214731791) (lf 7896017206044386557996) (lf 2214731791) (lf 2214731791)) (node (lf 101716973740181) (lf 1022398488803180558) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510733373595) (lf 675621311992741908) (lf 121510733373595) (lf 121510733373595)) (node (lf 2089201) (lf 127558113525820) (lf 2089201) (lf 2089201))) (node (node (lf 14563877013) (lf 8264979113515059462196) (lf 14563877013) (lf 14563877013)) (node (lf 1564857) (lf 124805307662368) (lf 1564857) (lf 1564857)) (node (lf 123710025113761) (lf 8117360108436166410262) (lf 123710025113761) (lf 123710025113761)) (lf 3195197)) (node (node (lf 11208532131) (lf 1135033558256894006) (lf 11208532131) (lf 11208532131)) (node (lf 14698504387) (lf 1022431477373730878) (lf 14698504387) (lf 14698504387)) (node (lf 109412288176133264657432618) (lf 6789149504627947126816) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3391859))) (node (node (node (lf 335897) (lf 14630821978) (lf 335897) (lf 335897)) (node (lf 12819243175) (lf 139654083887216) (lf 12819243175) (lf 12819243175)) (node (lf 14698569875) (lf 5903633721598635327502) (lf 14698569875) (lf 14698569875)) (node (lf 16980549861) (lf 972868784883204134) (lf 16980549861) (lf 16980549861))) (node (node (lf 14027071633) (lf 8264979109117012951084) (lf 14027071633) (lf 14027071633)) (node (lf 34638307581975) (lf 1022405086275698708) (lf 34638307581975) (lf 34638307581975)) (node (lf 139103053766861) (lf 6789194534027151147028) (lf 139103053766861) (lf 139103053766861)) (node (lf 3293449) (lf 1044949476047454278) (lf 3293449) (lf 3293449))) (node (node (lf 10805797013) (lf 8043744285419708792884) (lf 10805797013) (lf 10805797013)) (node (lf 55530505150531) (lf 1022413883442593828) (lf 55530505150531) (lf 55530505150531)) (node (lf 1859779) (lf 7305766419586253045782) (lf 1859779) (lf 1859779)) (lf 3457357)) (node (node (lf 125906229436579) (lf 8043744288718243676218) (lf 125906229436579) (lf 125906229436579)) (node (lf 121509793849485) (lf 1022438074980466758) (lf 121509793849485) (lf 121509793849485)) (node (lf 8389501029) (lf 855771894291857440) (lf 8389501029) (lf 8389501029)) (lf 3506557)))) (node (node (node (node (lf 155659) (lf 1135001672419213319) (lf 155659) (lf 155659)) (node (lf 3825541157) (lf 117661435084876) (lf 3825541157) (lf 3825541157)) (node (lf 14027382927) (lf 7674485122781442850828) (lf 14027382927) (lf 14027382927)) (node (lf 1974385) (lf 8191246169420499304480) (lf 1974385) (lf 1974385))) (node (node (lf 1812045835) (lf 17046683655) (lf 1812045835) (lf 1812045835)) (node (lf 1450129) (lf 1135026961187274842) (lf 1450129) (lf 1450129)) (node (lf 9076798002144061571222) (lf 6789122473134578204686) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13872496543863466033208) (lf 999900278654730296) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1243022086067363844) (lf 8043744281021662281772) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 94905178115550791936065562) (lf 137998776107030) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101321431) (lf 7674539171474529533974) (lf 15101321431) (lf 15101321431)) (lf 3490079)) (node (node (lf 4228128791) (lf 13690830902) (lf 4228128791) (lf 4228128791)) (node (lf 8486466154191170060422) (lf 1022425978875985968) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 135805324288167) (lf 1044957169407737878) (lf 135805324288167) (lf 135805324288167)) (lf 3195229))) (node (node (node (lf 1335443) (lf 1144013269854748679) (lf 1335443) (lf 1335443)) (node (lf 3959775243) (lf 123159664394326) (lf 3959775243) (lf 3959775243)) (node (lf 12396716473473078755400) (lf 7010501415318493364236) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 958547) (lf 7010555471708161441828) (lf 958547) (lf 958547))) (node (node (lf 11610988683) (lf 1035951068658057312) (lf 11610988683) (lf 11610988683)) (node (lf 12550824083) (lf 1022413881831981068) (lf 12550824083) (lf 12550824083)) (node (lf 1008925627905540248) (lf 999877188910546958) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16980549853) (lf 127556100014140) (lf 16980549853) (lf 16980549853))) (node (node (lf 5972893719) (lf 9372080991117006307372) (lf 5972893719) (lf 5972893719)) (node (lf 1564735) (lf 1022431474957811738) (lf 1564735) (lf 1564735)) (node (lf 53332555735073) (lf 1044923084546768918) (lf 53332555735073) (lf 53332555735073)) (lf 3309873)) (node (node (lf 10551960982613844508686) (lf 1135024762163740726) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 15638077641) (lf 124807320944700) (lf 15638077641) (lf 15638077641)) (node (lf 1080992019110232232) (lf 8117423161029972967450) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3408231))) (node (node (node (lf 581639) (lf 13691314252) (lf 581639) (lf 581639)) (node (lf 90673421238059478307651620) (lf 15033368672) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 132505178579089) (lf 7969930265536739541004) (lf 132505178579089) (lf 132505178579089)) (node (lf 2056371) (lf 8117423166527531106340) (lf 2056371) (lf 2056371))) (node (node (lf 3288473613) (lf 8855247897879028072492) (lf 3288473613) (lf 3288473613)) (node (lf 134702591025301) (lf 1022407284896333838) (lf 134702591025301) (lf 134702591025301)) (node (lf 9224371956933029675162) (lf 6051252713483388846100) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1974497) (lf 1044949475510583358) (lf 1974497) (lf 1974497))) (node (node (lf 7969822190145161576596) (lf 112162266251316) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12416589985) (lf 1022424878290599968) (lf 12416589985) (lf 12416589985)) (node (lf 123709890961569) (lf 7010591492808599076886) (lf 123709890961569) (lf 123709890961569)) (lf 3350935)) (node (node (lf 12013887651) (lf 1144052852273938486) (lf 12013887651) (lf 12013887651)) (node (lf 51132727140427) (lf 1022438074443595838) (lf 51132727140427) (lf 51132727140427)) (node (lf 1941675) (lf 7010555469509138186272) (lf 1941675) (lf 1941675)) (lf 3375481))) (node (node (node (lf 1187975) (lf 15033475168) (lf 1187975) (lf 1187975)) (node (lf 11476983951) (lf 8265123247394833252438) (lf 11476983951) (lf 11476983951)) (node (lf 52232775721031) (lf 7231799294908138962958) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023543) (lf 1044936280431329328) (lf 2023543) (lf 2023543))) (node (node (lf 1543675923) (lf 112161729380396) (lf 1543675923) (lf 1543675923)) (node (lf 1515577) (lf 124804502355988) (lf 1515577) (lf 1515577)) (node (lf 16980386013) (lf 8117396136133673811988) (lf 16980386013) (lf 16980386013)) (node (lf 3244301) (lf 8191345269503022563398) (lf 3244301) (lf 3244301))) (node (node (lf 14832328853) (lf 8265123228703135580212) (lf 14832328853) (lf 14832328853)) (node (lf 125907840344261) (lf 1022425978070679588) (lf 125907840344261) (lf 125907840344261)) (node (lf 13134604257418382426148) (lf 8191210135125922136086) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3260753)) (node (node (lf 6641602578041397330052) (lf 963872582892437562) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 121510062301325) (lf 1022438075651555408) (lf 121510062301325) (lf 121510062301325)) (node (lf 8389500973) (lf 972865486348320800) (lf 8389500973) (lf 8389500973)) (lf 3408255)))) (node (node (node (node (lf 548883) (lf 12080685108) (lf 548883) (lf 548883)) (node (lf 12416524455) (lf 126457528238156) (lf 12416524455) (lf 12416524455)) (node (lf 14966907023) (lf 7674521151578461880332) (lf 14966907023) (lf 14966907023)) (node (lf 1657386792661942320) (lf 8191291205416773091360) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 13624254603) (lf 1026938371845161046) (lf 13624254603) (lf 13624254603)) (node (lf 16174686381) (lf 9371981940512506298464) (lf 16174686381) (lf 16174686381)) (node (lf 1777753) (lf 7305631307199385174030) (lf 1777753) (lf 1777753)) (node (lf 1007675) (lf 1044939579503132728) (lf 1007675) (lf 1007675))) (node (node (lf 1237015) (lf 8265123224305089069100) (lf 1237015) (lf 1237015)) (node (lf 102816351084699) (lf 972859989528608790) (lf 102816351084699) (lf 102816351084699)) (node (lf 17114587355) (lf 6051252714582900473878) (lf 17114587355) (lf 17114587355)) (lf 3277089)) (node (node (lf 6375858209) (lf 112158239719478) (lf 6375858209) (lf 6375858209)) (node (lf 5973286983) (lf 1022439173015715888) (lf 5973286983) (lf 5973286983)) (node (lf 1108013067185963174) (lf 7305631313796454940698) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3408225))) (node (node (node (lf 106501) (lf 1105974) (lf 106501) (lf 106501)) (node (lf 11611234443) (lf 138552827412566) (lf 11611234443) (lf 11611234443)) (node (lf 14027432137) (lf 1044925282898968588) (lf 14027432137) (lf 14027432137)) (node (lf 679987) (lf 7010591500505180471332) (lf 679987) (lf 679987))) (node (node (lf 13758734477) (lf 1135039056553410672) (lf 13758734477) (lf 13758734477)) (node (lf 33538930286629) (lf 1022424876948422668) (lf 33538930286629) (lf 33538930286629)) (node (lf 51133398278171) (lf 8191210130727875624974) (lf 51133398278171) (lf 51133398278171)) (node (lf 14093884496544902529086) (lf 972891874627551292) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3825475609) (lf 1026919677798301748) (lf 3825475609) (lf 3825475609)) (node (lf 8523341879) (lf 1022438072027676698) (lf 8523341879) (lf 8523341879)) (node (lf 12986944728738600452128) (lf 8191093041535610290198) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3424567)) (node (node (lf 1297089471455625232) (lf 119854821228598) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 6107537483) (lf 138002668585020) (lf 6107537483) (lf 6107537483)) (node (lf 893003) (lf 6789140497428692369440) (lf 893003) (lf 893003)) (lf 3457387))) (node (node (node (lf 1630343) (lf 1035940073541779532) (lf 1630343) (lf 1630343)) (node (lf 130304007577741) (lf 15301804132) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839151171) (lf 8191327223218675843084) (lf 5839151171) (lf 5839151171)) (node (lf 9224480056518695862450) (lf 8191327236412815376420) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5436219409) (lf 11543167020) (lf 5436219409) (lf 5436219409)) (node (lf 1098979476296319124) (lf 1022425976594284558) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1810525) (lf 7674566191972782178324) (lf 1810525) (lf 1810525)) (node (lf 3227907) (lf 8191345265104976052286) (lf 3227907) (lf 3227907))) (node (node (lf 6107127819) (lf 119858847760436) (lf 6107127819) (lf 6107127819)) (node (lf 104465954111648) (lf 1022435873407041568) (lf 104465954111648) (lf 104465954111648)) (node (lf 123709622460577) (lf 855766396733718550) (lf 123709622460577) (lf 123709622460577)) (lf 3260741)) (node (node (lf 55528357437477) (lf 119859250413626) (lf 55528357437477) (lf 55528357437477)) (node (lf 51132458639373) (lf 1022425980218163268) (lf 51132458639373) (lf 51132458639373)) (node (lf 2056363) (lf 8191147090228696973344) (lf 2056363) (lf 2056363)) (lf 3473785))) (node (node (node (lf 1253509) (lf 15301927012) (lf 1253509) (lf 1253509)) (node (lf 96768433111182) (lf 9371927891819419615318) (lf 96768433111182) (lf 96768433111182)) (node (lf 103367511432038939215151126) (lf 8117243010447808053262) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147447) (lf 999895880608219184) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013707411) (lf 8855355984270085161004) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136281) (lf 1130517865612050452) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332690034775) (lf 990873288056471572) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162383) (lf 8191345275000580702288) (lf 3162383) (lf 3162383))) (node (node (lf 14832377997) (lf 9298167918430513791028) (lf 14832377997) (lf 14832377997)) (node (lf 1026932878448541828) (lf 127558583877668) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 128108474179749) (lf 7674737329858134196246) (lf 128108474179749) (lf 128108474179749)) (lf 3424599)) (node (node (lf 8412526040113757855876) (lf 981886981401952314) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 130305886822541) (lf 127558584238160) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175177933) (lf 7305766425083811184672) (lf 16175177933) (lf 16175177933)) (lf 3539327)))) (node (node (node (node (lf 1204357) (lf 981883680853491719) (lf 1204357) (lf 1204357)) (node (lf 15637749925) (lf 139651667968076) (lf 15637749925) (lf 15637749925)) (node (lf 122059750949006) (lf 720652910220017676) (lf 122059750949006) (lf 122059750949006)) (node (lf 16175177905) (lf 1044953871543894048) (lf 16175177905) (lf 16175177905))) (node (node (lf 7453250302387237781643) (lf 1135024762902249558) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3691421747) (lf 9372081023002843512934) (lf 3691421747) (lf 3691421747)) (node (lf 12691792317210438467608) (lf 8191075022739054264334) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2056379) (lf 8191327247407931654200) (lf 2056379) (lf 2056379))) (node (node (lf 83573018345606) (lf 9371927868729675431980) (lf 83573018345606) (lf 83573018345606)) (node (lf 1126002723126591642) (lf 127558583762966) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 53332690051161) (lf 720658407778156566) (lf 53332690051161) (lf 53332690051161)) (lf 3260709)) (node (node (lf 4228079631) (lf 14630469686) (lf 4228079631) (lf 4228079631)) (node (lf 13490512069) (lf 1022424879901212728) (lf 13490512069) (lf 13490512069)) (node (lf 128108608659625) (lf 8191075029336124031002) (lf 128108608659625) (lf 128108608659625)) (lf 3514795))) (node (node (node (lf 1155205) (lf 138547525812278) (lf 1155205) (lf 1155205)) (node (lf 12550758563) (lf 126458467762266) (lf 12550758563) (lf 12550758563)) (node (lf 15101206729) (lf 8191147079233580695564) (lf 15101206729) (lf 15101206729)) (node (lf 2007267) (lf 1044936279626022948) (lf 2007267) (lf 2007267))) (node (node (lf 1187983) (lf 1144052852877934716) (lf 1187983) (lf 1187983)) (node (lf 93091568025198314593337380) (lf 1022438071088152588) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 104576584825608357357895706) (lf 8191345238716696985614) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17114783967) (lf 990910671452045372) (lf 17114783967) (lf 17114783967))) (node (node (lf 10805780631) (lf 7527109350565335220276) (lf 10805780631) (lf 10805780631)) (node (lf 2089151) (lf 1022407286104293408) (lf 2089151) (lf 2089151)) (node (lf 123710025212065) (lf 8117315072439892623382) (lf 123710025212065) (lf 123710025212065)) (lf 3391803)) (node (node (lf 1843361) (lf 1144037459110920246) (lf 1843361) (lf 1843361)) (node (lf 13758980235) (lf 124809468690492) (lf 13758980235) (lf 13758980235)) (node (lf 909355) (lf 7305649331493499338784) (lf 909355) (lf 909355)) (lf 3441009))) (node (node (node (lf 598023) (lf 1144026464598868044) (lf 598023) (lf 598023)) (node (lf 1062946280693907596) (lf 138553901154406) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14698602707) (lf 7674512145478718750734) (lf 14698602707) (lf 14698602707)) (node (lf 8121131061) (lf 828753594928267302) (lf 8121131061) (lf 8121131061))) (node (node (lf 14026940559) (lf 7527109346167288709164) (lf 14026940559) (lf 14026940559)) (node (lf 31339772796967) (lf 1022439170734014478) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057741) (lf 6493992585651732906004) (lf 68725987057741) (lf 68725987057741)) (node (lf 3178761) (lf 8191291225207982391364) (lf 3178761) (lf 3178761))) (node (node (lf 12550627467) (lf 131953475846196) (lf 12550627467) (lf 12550627467)) (node (lf 13624713411) (lf 1022439171941974048) (lf 13624713411) (lf 13624713411)) (node (lf 827491) (lf 972859988790181910) (lf 827491) (lf 827491)) (lf 3260743)) (node (node (lf 88255274378863047984037892) (lf 131953878499386) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 114912724082885) (lf 1022439174357893188) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584194661) (lf 7674674284960909033504) (lf 7584194661) (lf 7584194661)) (lf 3391869))) (node (node (node (lf 1384593) (lf 16107044871) (lf 1384593) (lf 1384593)) (node (lf 1450033) (lf 9371972927815693402198) (lf 1450033) (lf 1450033)) (node (lf 122610110881943) (lf 7010456380421731205134) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986667575) (lf 8117504237917893689392) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161207443) (lf 119858310889516) (lf 14161207443) (lf 14161207443)) (node (lf 12416622745) (lf 1130525562193559572) (lf 12416622745) (lf 12416622745)) (node (lf 6510338135) (lf 8191327227616722354196) (lf 6510338135) (lf 6510338135)) (node (lf 3227925) (lf 1044957173836922968) (lf 3227925) (lf 3227925))) (node (node (lf 120957017735308) (lf 9298194940028278063156) (lf 120957017735308) (lf 120957017735308)) (node (lf 12027664485213765386246) (lf 1022425978204897318) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 9003074085041039229092) (lf 7969930271034297679894) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3227993)) (node (node (lf 11342766243) (lf 9298167921729048674362) (lf 11342766243) (lf 11342766243)) (node (lf 8707800064226900869260) (lf 1130525566756962392) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906676909) (lf 8191210140623480274976) (lf 15906676909) (lf 15906676909)) (lf 11543085061))))))
set_option maxRecDepth 524288 in
private def p28645 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16562b2859483df010c0f741f7808607da0f9c04303e507d602181f486e701141b94371808a0dc21bbc04506ed0dd6022837486f301141bc431b8d3e0c6a18ec69f06390c7e34f831e9e331a4478c45838ac6160a358c6990d61009602180249f771a747dd4f0b864e056479d8f0a8da71b4c00d410980da042437e86e0a033174c120823f0cae405e23084630069027e2e985d1013e3e2280ac18302fa024c05c50138c1a1622808c05100aa09da807c5eb03b6093a806c5010a0e2a22805c057091940261d183a906c536561dc841c9a47371466d82bb1bc50096039802503e5325664a8d2303323652803cd9d1a56066464e50059e121e8235bc6910d6d400e33085e70d4f1a443534f6b8082010c5778b6b05762e72354c6910d511ade3538f6b0d6d400628186b49fff0ac432b47a7857e1cce3d387c30e651c963d287d50e493cde79b86389ffb076c5b54ffb840e2e1a7f7cfef00d93fe60368fef01553fde3e187a69feb18342c346e38f9a1b8c0364ff38f4a1f543f147078fb21c1a3e3c7e10f8e18e2372c6e500d93d263be86fd8fb61bf2511c4dd14451bb63768f49050d239e19288e69fe3234c19288ec9fdf3f843704fed8e2a06da7f4c4db1fd13fae26e84db10a93fa626e8a129fcf291452884d914393f960a1811e9fc71fc439bc7d50e6d1f263ea87c90c711dfe3e6877e8def1f6437b46bd8cf2183420e841b09ea0dec35e8f8d0b0d3f863ed86ec9fbf014402b841a81cf039c0444a7189f229c2372c6e502161ee43804f6780da3d9c3c0471d8f9a1c727eec0df01113f6e14d829901113f6614582789faf08340ee4fd58d3a0f0c361864909993f4e7dd84d30bb6119c23282371fa308cc01a4fcf855e0ab47c84fcd8d2a0a940ac8f27097a1d163a287510f193cbe34b83330f391e0e29b8f2f0f053ee633f8fb88eef1f543bb4fcb8ea21d127b7c28904e91ece3e187b28fd71a5c1998f6e8e7b1a5c152833106111ade3f5873d0d261adc31a83089f933ccc3ee4fc7876e3f0a7e2c45509ee12ea7e1c69702b213ec25f4fc182c63eaa7dfc1631e213ef633c860d0d693eee2e8865109a53ee608d82ec9f171e147c54fb78876106a7dac3b907f53c161d580889e071a7c781831f1e0a0ab41578f949f673d9c0364f038d3e176411f82411e051ce638a87cd0e711cee3c9873a9f63115423b4faf8b2216b27d6c60b0db91ede30586b48b8f1edc2e34f938786176a3efc69f0caa0ab41578f9309a91b6636c87de9eff1a541db85ed1efd3eae34f823b06760c727d4c23b0bb51b7634a87850dba3e2a7d3c4390ab90c6634f823b06820c6432586c29f4718147d14fa5846a3e8e05b825e8dbb1e0c35a86dd0c561f743524fa18fda1e0a7c5c695097e12f42de8f8a8d771a4c35d479d8cfa1ae23c2c6910fd61fbc36e86d90fba1e147d046db8db61e727d0c4bf097a16dc31786a4895703ec09244a784fe0d5a249c4a7010a12aa246c4930c9212321e2c3c5078200d27cfc6930d4a3dd47cec6930cf2183435b458b8ac2162a7cdc565071a1a142cd4f3987723e02783c219042615fa3c5c78b1e0e3ce27ccc6db0f153e5e3f087849f2b0f247c9c3c700693e461df83bb00693cb679687849f1f180c12e4f8d8f621fc27c5c6330d693e262b3856900693e1e3f287678f861d9a7c2c7df0fc21ef27c1cf090f753e063028f569eff1fbc36c87850fd61b743ee84dd0d4a18bc25d4f7d8c163dee34986b69ef317f42ed4f77847609e27bacf6b0fd51ec63ea87b09ee70a5c12e4f71816e09827b7c2a506111ad634986b49edb1e0c7b5c7ed0fb93da607981149ecf1ee437242dd8086084c0e381f285a70b4c32182dc81ef03e407b86569ecb0a9c18c4e0d8c9619542454e0b9c1638341ca8e129bcb37641088de49c170e5c1ce8e0a9ec701040a280889ec316441d28f469ebf071c0f84f5d842a084c12e4f5b9c120e6470c4f598bfa17dc2d5441388263d641c7840d06ba0fea7acc39f07420fea7abc69f046a176a7aac3b90bb53d4e01f825907e202e27a3c0551e8d3d4602a821701113d3e10882fa9e9b05b46694f4b877a176a7a4c7db0e513d1e1018033071d3d1631084509e87015c1d280889e8305cc16d4f3f875e18842d7471b8fb61c6a79ec21300aa071c10140018026001c000806d06fe1b7c3adc7d90eb5112622480889e771a4439e87430dba1b6c3ee878b097a12fc31785b70d593ce6349867d066e1af279bc7c90faa1d02790c69d0a1a3c8279ac07d09513cce3f6873c9e631a4c152867d06223c7435b4f2f8fda1e52796c6d90fdd16a62d484d49e231a7c7884f2b8c06097a2bec5630af93c3e34e8f0e9e531a6430083bd0d6219042694f2782b20c42792cf090f2906b608d81ac9e471a7422f85131e430f0c2664f1f8d3a117c28983c309a93c6633185ef06521a9a78bc6931e3d1cfe3498f190dba1f7478b873f0db21fbc78fc6b90d7618ac2d986a69e2f0c2c3188f169e3b1fbc78dc7e10e7d3c66349873d0fd60c2c31a86b89e2f0c342dc86a69e2b1a7c18c4f138d261e0c3c286dd0db21f743f786a50b661ad2788c23506393c3e1e1845f09a91ed62e387ef0fc21ed2786c2ad04053c2e34a815906193c263f687ea9e0f1b6c3fa4f0589a6195418f4f0389a616a623284670069169e2d380870b51) (ReplayFast.packedGroup 6 0x43460c28fb0a19f08c412f50cd846209e2865c2310bb543260ac830e91ef17b447b49258bce17bc49250c786821b0a862c1ed05b542f608d8a329403280453250ab878a176a500ca01148140a63359028a1231a947ba86b8a11b406418f4a01934a280419b867d0d661ae47bf8a1909da1b4281cc6850cad2a06335857c9403299c4d28a0115021b2426b90390662277a81cd091213229344ef815921564114192895e950318e418c4a0189ae269485e8a0115021a4484c908d2072277a500d0bd0c7226943418a00a187024401a4a018d92135c27986c9149a1b0c84c834b14021a943ee8f331f4242b44ef4a018bba179c2f790ab140223a4860c0b703da098a85ec6390d920cf4153831b0d8618ec3378683217942fe2f786a4a17b054426b9099211a298c0b784bd149a0b5c3c38a3305de1e3c24c868e8c7314f431c50bb867642a285cc5110c7142461529090950319fc33b8a809e273c4c7c547cd854e0c7a3c5c1590f9a12f42df878aa16f07b42bf46398c721b4247bc5ef11ed42d6153831aa1671e1435c50b18b8a12fa857c11b093211da856c331054a056418885c51f8542ae2db85b906620a940ac83110e8a3f0a854c23b1ec918e626b84f30c722992853c11b1ad518e636086391481429611583270e791f4e3c7868e8c73269431c83310fa6428c483503982b20a9481c50a3816e181458bc2310512097a31cd0990a32124c5318a4d13be269433b908d0d22426c51990270236126414e8fb1162e18e2850c185031235aa84fc5b50d4942763a486ff0219426e09284ab01fa0c6a84cc65b14c51b9e37387dc9f730a947dc5097810e020c25850958c7211da849c65b2039424614f8948a0731f3425e85c32071423e2ec825ea11b1154519508b823619fc7d850898286048a843cf6d097d3bbe2398eeea10b01f42285083854e0b5a840c3c3099941fe1a586c2a0fb361c0c68cbaa0f704fc08f5079867e1b0a83bc6fd0dbd41d60f685ff0b0541ce03e84b0a0e317f41ba506f877a414a836c6030d6141ae11a8f14a0d30ef427484d2a0cf0a9c32b50659f321fd435c50638ce2196c82850618fde1b64352505f8bce1984352505d8c0213c4358505b83ca097282cc38d0831415e1b08370a0ab0cec81350538c0a02dc20050519e2612ec2db85bd0d4a3dd435a504f9e1212ec2de86b4a09b125c345504b9eea1a9a0e5c1cb03dd3c0e0b18f02a0930a8419290449fa73f4c3f35047830a11da822c6a71f920c2a31cc7790c71410e340859b0b2a08642d850418fce1a9281fcf97097540f61b5874f00d940ee17782d4a0733e6431c50378db21f4281ac0fb2067050408f5031829a12c2817c65d0d1940b611a831ea05709e413d823904053b5670f8d89031e3b52397c6e10e5e0a12814c1ed05a9409e11d8f14a04b10e4811c3b908314086147828d01111ee626c83b70f71407e26c8fc4a03b137c809c5ed0d493dc61e18f709ff3196c7fac5ed09ba3f347ebcf6d0d493f4e36d85329f9b115426e8fc5876e12ea7b8c4e509990a5611185aa85270a5414980889e9b03ec08f4f31876e12fa793c6e10e5e0a1a785c5ed09be3e7a285c50b08be13323f6c4990d151f8611185ae8fb70d741c746bd8d261af23ecc0371ff11f5634e8fd28fa708ac78547cd86623f322d4c69d0b51104e02b84128f971a5c79347c586663cc23e1c56120251f062b08ff48f731a547e247ad80763f5a3d2c6051ee11e76349879c8f4705a47a6430d8d2e0c322b6c55f0ad9161e2b0858683bf00ec0ef41e1807607820eec03b03b90dae01e836a815300dc05440a5806e0292053c037014d02ae01b80aa823b012c08e410d8072043205ec049017907f602681fc83f701340fd410f8072043a085c03902150dfe027837e8703013c1c046b98d261ae22c4c5610b111e7e3f087a28dcf1fb437347738fda1eb23b7c7ed0ee51d5e3dc87568e3f1ee438f46f18f721bc2396c7b90e591d7e3dc876e8eab1ee43af401b8f9a006a3a8c7cd0ea91bfe3e686fe8e4f1d4439347798f3e1de23b4c79f0ed11c3e3cf870e8b8f1f0c2e347938f861f023c7c7d50fa51cc63ea87308eb31f543d2474f8e9e1d623b8c74f0ee11d863a787608e971e4c3a5472f8f261cba390c7930e411b563ed86d48ea71f6c3c7474d8fb61d4a3a3c7db0e8d1b4e3ec86d28e471f643a646e98fb21c8a31cc7cb0c711b9e3e2863880db1ba403646e18dce01b236fc6e100d91b5e36f806c80371b5c00d46d58daa006a184c69706110c4634b831086171a5c185430f8d2e0c3a352c6910d491ab634886ac8d571a4435544bf8d2a12fa261c695098512ee34a84ba897b1a5425e44c18d2a13022b7c55f0add40262b390089fcb014c7f2501b887636527d2c6051f493f661188fd89fab145c7ea4f078ac63c1a7b4c0411ed13e3e11a8f8e8957014c2554f658d3e3d927afc2131ebd3d8610c8f609ea703947a94f3f844a3cfa101c05504050e3e02b838e8d871a6c36141f1808607c2786c0551e19134634e84d0899f1a7426743218d3e0c8226ac69d09a9133634e84cc89a71a742694f2989ce3ca20e8c56903a10d8e2b383628b3715942cd412180a60482092c0530249048e0298122817300fc05c41158082045208fc053023d15fe2b1857e8b03158c2c045998aca16622cbc5650b2d)) (q (ReplayFast.packedGroup 6 0x19a435841fd87c20fc42ed40bd827a02a6079811e80330e440548dcf017a03a46fc8395073237dc6fa835d06e207f46fd80190dd614ec2a546eb872202a46e780bd01d237e41cc8df51c020e546fb835d0dd6038c7acc3b908011bae2b88374803302a46e780bd01d237e41ca8df703fa37ec00c83910a9611f4254454b8152373c05e80e901ba365205ec0a91b9e07f46fd8019072202f46fa8393073238046fb8df904463d0c01f86eb081a103c203854b0806173c7ac859104f91bae05e8df51c0202a46e783991bf218940fe8dfb07220e062aa8450817b02a46e78019008a1bac6fc83951bee38041118f4281530e440fe8dfb015237dc1ca8df9003202f2054c0a9184207f46fd911908fa120c6ff8d21224a03641c05125803202a46108e01007e09fc7a1822506ad44660fe8dfb00320e44256501b85560c0266ac2a90601129e06c9116815338040548dbb008607f46fd80190722087c2538df522321c84013835d22520222253c0a91b76087c021801907260e646fb8df91e86037c64983931bee07f46fd80190722129c25647218aee0dd2080c1010cad1bde077810a894f07f46fd847d090644946ff40a99c02092405486f719aa1c8411284a68e43010400c83911e8602246fb8055072637246fa81c320351bde12480110ded1bce034806500d6077439087030de643c6086800f0149406e032806b072201440138c9306ea02342b591328def041c70080a9049200641c886f7225e37dc1ca83931bf237d4782805300a2009c6908c9306e203bc80d401180d20194008801521e144be0548e010032015c12486f71e0a37d41c88089003e07f46fd8069225e1c0408580ef1a42120c090512f80ca01ac378871f01560da40ef46f780d201ac10c82251b9237740e182bb021e44ac0ee46eb83fa37ec00c8391017b155425840a99c0202a46fa83991bf2037c649808d0492019405286eb0dee02f2054c24900ca01ac1c880a90022023464980df1bf20e546fb835d06ea0dc42b583cb03be1c7437780aa815302a40fe8dfb00320e441ba837906ba44a66fb83951bf2113425840a980fe0924032806b072215ac89783cb01521bbc37a871d0ee2077c0e18dc9225214742268df9072a10bc6fb860f0b2216ba897c39106e20d746fb912f072a324c06f8df8a267077c38e91318dde0292897c27f014202ec0758445225307f46fd8019072212c2878c0a521e2042a37cc0f1021507f61cb8df700ae0e6c6fa839d1bf2380400c8065081e324c0fe83cb07da10f46108f05011a087c1118dbb1b9e092405e86f9015107f61cb8df7073637d41c8835d06e100661c880191bf60e5c1cd8df71bea0d741ba80191bf60e746fc83971bee10342078dff1926449400c8dfb072e37dc70091290b2237241cd8df50aee36ec0e1856b028204f46ee81fd19a944a600c8dfb073637d41cb8df706ba0e746fc8e0101060e443ed912906e144b607f812483fb0aec0fe51278dfa042a0fec06900d60784895810e803301ac1c88143029a051c6908ddd19aa00648938df9072a0e646fb8df51c021f6c1c485910b0a372417283750ad615dc6dd82bb038607840fe86e90e3144ae3908702a24f155400c84928df33f8437c501b99aa01a403283cb07da3084046810b21e2029a00cc07d094a449c0a18d21028e3354077814d1bba020c8958df5203637e400c8e008703069c6494019887611ac034806b072244a42d785b11bee16142b585771b760aec08686fb0e021d6c38f83810032078280dc3b9225637d40a18d2100e201dc041839116962d341ca8df71c0211ec240847d06ba0e346ff85751eb216bc32b901b0bb6026c0e78035020206746c9512b81060e441c983991c0237dc6fc9129871a10ec2d75127872238048938f451bf1449e1c88395073237dc1c383711be902f604680bc8a9737fc2a583e91bea0e4c6fb840f1926449c0a19124a24f324c6ff83910952120c892c1a71a4115d62ba8374a2473dec890cf1d0611447e10d81f2a23b08740f8511b89b613e48594f05808a3c1200bcfb300da1c243b0811d002e0dfa88cc57706f1445e04880b8a22b0ee42769052a227117c24751118f1e1a32831c50320c5443e332865d12c1443622a8a44a2173b0475b85291bdd2a1e27e8503150d44262d98f7a8c6b18d41844bb7978214945db51078192031c6e8443581aa032c646442f885e019421a5105873a2fda881c455148d4406535865f12c943fe33c8f9d1f1a1f023edc39f0fb543f63c787f0a1f7070c0ee4a7f84aa07c253ccb01057a2dda357c6af0cce0dd41fd4a7194fe29c453c50b98cc23e7a31cc63909ca13ac85c86d0a1f304fc09146398c72290287bc199192542e636290b8a1eb0c841578124a173145c85c50f38cb61aa2878c6f10e0143be33886b8a1db28cc875c49914c5439e07d8120a1bf0a7c1754fc78fea1f9c35d86b90b6618ac3524a018ce2424231cc6391402439c29e8fc6a1ab1e347cc8fcb0fea43527e3c4d709e2437c4ef8a191f8e2932874d0db1349439e86f84d709e228641db90e5897e05447d550df9f321fd486f89a4a1c7074c2b750e18d0a0e342ca50dfa1b6299a86ec1db0cca15ba86dc3370f39436614f87c8940312cc50050d78fde3c6c3e550d5866a1aec35c85bf0c6a0c4231cc4b30d8a18e2869c6730f91) (ReplayFast.packedGroup 6 0x11d41bf524981e60482923c013014d491600f802301110b3600e802101110b1616682c50cad490e1ca8430a1e33f84878524187ea0dc291fc04f06b240f27a2c3af0aa23d12167c2250b590b1e08a82c7059e195a91ec5970fb5025e09886f8812b025404b85daa36700e40db87130e2a1bf4371800902151c861d587208427084c8d946e580721b9288bc14321cd038601f80e101110fc61f89116a477102c2ed4381875a0e023aec39306b20dfc1b5874d0eb948e632d86a6a18f14648634fe986c20dda7f3cfe91fce28ec26f8a109fd33fa47f3523784ca176a1f0c0e507c2025c05c523581e20aec08652338106021c1ba8031022948c6019802f06ea021408a4f49826a042c7a4849ea45f03ec7f24f3581023cd2916c3c309a548ae10381c303c11d56112821d0afd00163aa8fb3000a0dfa914c03d07363eca913c6690cce07ca912c473163d488e55d853115792f2e5e58531178d488660085271811487e04c8f88a43b2ccc2988b2ea427174c909521b95d22da45ce82bd15d948660638ad8a42f0e44900920ea427098488f825ea3eb2b9c09a8b56804b180c31f86b10ba6158c2b28025242647d40bc9216a3eb00949098b470c0618fc3588ae7243247d415982bd05722cfc8e58b44a433158c2e9856502e2485e12f920b16c548561e980d1015547d6012921315ce158c301863f0d6213c42b38377169e174c2b28b2101e22d8c2d3862124162d4c12e8b43073247dc10f80d7168216b4026820907622d5c09a91f4a427180c31f86b10ba605dc1aa825ea4230ae4099810c804b0a24012520f97c20e645fb4ffb9ff62dda906c2bd21f5482e31185a6804b158c301863f0d6213c42b3837709de174c904856504861a8412f825d02e202bc0bc8025213b1b2c2d34af9827204c457c4025804a2f0c9058bad1602087484e520b824e04e4095813115f22b94258849323760eb423f91f2a13b158c2b481f30566482c84e80f101de2c0a905c0531f1203b484e51f78ba615942b48f5d0405009632985630ad218fc17782d703e6009416e8087010608147c484b101da2f0c09b91f717362f845808b871802034c15c810d009a0e6c83b5209808600fc130509da13a0cb2903c08f0149447e2b18569223d48160a384b0a407035c0648ad895d3480c57782b715d1480e15c82bb16d548062a8912897732ed42988bb8a3f747ec36f51ff819a035455d51fd8dc61b7c37790f18dfa43c28fdc6fd021d47e61fa8376a3ef00e401e8af2a3eb00e408451f38ba210628f8c2cb239547be5fb8531180147b65cd8209170d47ae0268b86a3ab0e8c8ea51e9a3d22d5c5af852516a547a68f48beb0a4e2fca8f4c5310a522ff28f3caf90a622bd28f2c14d074612c28a6c5df2299472e2b185692395478e0698f26a3c3191c3288491081a123a8e8d1df16b647445ab51dfa3be14c42978bf8a3bf2fbc2968beaa3bb158c2b4821f03e5476e27b91d988aa12f28ebc5630ace0dd28eac5650ace11f41c751d387d20e9c1b951d18a562d4a8e3c041238d473e1d380e507da1142894c0e52251473616e8274a39708740f951c9968a2cfc15d8ae6a38f03d40498f88a38b199c35851c382c2057401a51c18c1619c47bd50b78cd642da7d7c3a51f5d3d9e7b3849ea37f173c13c47818eaa1e028dec2dd236617fc2be51bb8286120c8dcc3a309593ebe10c8faea36f0d741ba47578eae1e028dac21704053da609e8f68a367071c0f7423f855a08fc78a51b18b06087c2be51af8b9e169431451ad8bfa0db42c151ab8cba15b28d4c62706ad1f7e32a87dea34f176411f82410b51469622a84c28fa71f4c3f851a38cfa3dea8d0c3b9087641628a9d1530f9d467e1de84cca33b08740fb519b805e07ca828c67b08aa41428ccd04b0d69414626d9050a32f06946485195827e04827b6cf6d0981464e33a84db093240de35290370d15464628a86c2a31f0504091518d8ee61f728c5c7e523131e4c30847df89aa0f243ef5187871a1a1424550018cf640027f6c6e31fd9461615b856ea3070d942b651819f961fdc7bd517fa2ca15ba8bec0cf050602947f087288f53459434547698ada0f643b487a8a2f7087c0fb517987560de28bbc36507b145d630585e3084a18428b9c22b061145c613f8612a29b182c338914d1ef545be21c8fb4835b0cdc0d6503b8fe61fc47fb878f0ade1a340e9903aa2db192c16a5155a2aa1fca8b5c1ed0bfe09728b4c79f0f79444688887f0a2cf15bc34691658f3e1f428b1c6110a561a2a8b0cff721c5457e7848f7aa2bb0aac08882d6a2b7044c149515985520b528abc26304be079411b8034a2ab1e4c30951539e121ad28a8c663064a1a9a8a7cf830d6942de2ff90b6a29b3e0c308514b920223fc26d890aa29304848a3c0ff01fa195a8a2c3b90e9d450e11c820104e94506077810c880b10142e683fc87cf0fe41f385daa27f0ab411f831ea27b043417d873b0e051c161c9835902161c141b54f558282085c18046e986ea0dc42fe8f5483f71ba40fd46d7806e034436b513b8ae20fac1b9458d8b1a12041c751398b9e176420051378596045289ac66b0b0535f6027804b1af944ce04184aea25f03a4228512987de1142837c4e920dd4496484849911f91d3e30290ca8e0b1d3c38251198b9a176412e4df585fa0d5a375c6030a97))) (q (q (ReplayFast.packedGroup 6 0xa84801904b0fba16fc66a528b846249262fc85daa22b10e488a52418d4e3dd486d523f8cca48aa7abc5f907863d5a8b2c5eb0cca48ac8b290dca097412c7bd52358bc2198c33891c10fe61fc43f78ff70f1e1b642b7868d056e1a9a8b9c2a1064645ca915c2f30cee1a328d9c1312365423634f908c8d7b158435e47b58d261ed27e8c5e11fa135962f08d6480070e5c001475787361d5a250c1350941484e1c9923e858f051416351f78b9247da89ec13322791abe30086aea0331a7c80c50438cfa410a8ccc671233106b628481ac8f17141c3c5501b854a406a8d1c60b2345070609981c081cf014c073520d826648d28e2c207241946de098810a8c7313d431c51ab8a02436a817c673205d35862fe8d6088f7087c23d43f181b20fc28c0c13d2491431e34190c6a1f7081c87d51598bbe46aa89dc5c9242544de0a2913694ff086c53f51078196441a21ac0d7086923de2f088f6924b178449247c38cf21f0a3e0c6790f81448e1cf91b6a1830ea48eb50758d021b0a830c66b20e93d7e0218f5ea0870ccc8c087eaa03708ac19983088f6b15843da8f9c995306340c88ca89fa341848d14f0785564a426b2d04b2345358627891c49ab302dc2b183bd0faa100c2ed815d02c20db47e84cd59e660c223d2c66b03da1e948d68237046600d4155811105b5304e2759284950349642ca472d8e5a24042f785e519a91cb66098a510bc229345408c1314a2178452682970bda284c6ac8a490e5a17746b089d91aca3c1c80d87810cfa268280dc32f1e8b08c413a4f07854a26826b2c325218225626b0cc1314a2178452682970bda3e945094c139ab2304c5244d598bbe179c66aca4d0d962942396c72d14a2335452485df161d33563968a511827177433386b10d9629342f184f114252c3e3658a4c8e5b1784526872d15031b1c529472d8e5a26823c0c5b30b72448a396c337149e268433e85b31ef607e44d087f30fe21ecc39b872d12b20a7c17982e88e5b07e42d9872d14a217842f385ef149a292448090b70b3a1624525472d8bba19a436586b1149a177c2f285e31492240450981ed20ea0fd411882608e430ec42584709843607ba379c3af0c4a1ba611185b08b1b1f1c39a82e88aeb14ac9454017875a12b2002c46f0a4a00143c0849e800b11bc1bf4003809e11cc00b800500061c2408e447d83de2a040f8447b8aee07ca1f4c0f1026a042a1efc5f90c5102b601e87510dc600341b5406980d235641cd8d5f073235742aa80ac8023004437940ad80d235641cd8d5f072202b425841c18576043a056c0691ab20e646ae839b1abe052c68f8393015a356a035d0430b4d01a60348d5b072a35741cb8d5f0aaa01aa04ec72d0e2d01ae0348d5b1aca0e546ae83971abe0e44035837903823584942809d1fcd07068398f44813b3c8c249406b80d2356c1ca8d5d07d20fb41cb8d5f072212c40a3814b030501a603580691a0e10342078d63034231aa034c069198e49641c8835d00d62c345878d65227603d402b804507be0272034cd65038201ac1ae8057008a0e445878b0d00d244ec04ec5db013a101e11c80348383101c035406986ba01ac0e08c13008a2c3c586802f24b20f2c03483df03c30fac2ed406980ae01a494787010de249b42078c6a838301ac0b48d1f015b1034207809b9ac60654635406ba4b21ba41fb835d072235741ce8d5f1aca15d42c6872100ae01145878b0d236e01ac663814701ee045405a80b11e0a00d43aa915880d70e446ae839d1abe01ac68f814b0ab212c2035c391236e35741ce8d5f06ba1ba49208d6107ee0f946b285750b1a1c846998057008a2c3c586852f252611ec23e865700d60aec6a68755029a335480d8f43015a00d2035cd630ad63594034806b252a026c91581e11a7607047838202813701a45878b0d0e3e1c04086819501da026c635529580ae2c3c58685911a7602542ed922b039e1c7c01a870101da0432949c391236e15ac6b2839d1abe1c84699806900ca496c3ed8d4d0b220aec69d922b0e364932374c35d072235741ce8d5f1aca15d402286e907c60fcc949854d09254a4e1ce8d5f072235942c68b0f161a11ec23e86571ac6098c68f819518d6026c080818b1a0d026e02b85db039e026c01a46e986ba0e445878b0d0dd14a4615480348e430d743908d64a51f1be40858d0701da027401a528d877217dc2ed40e7827e039a945c39907a21d5e3ab836aa0cf1a7c833528989e2152a943c15f02b63e22374c6e906e14a162fd91c4a50741ac30186430d614a067b286690b9e1ac2374d1390dd149fe19f823b06aa09e293ec34d0d8549e62849278a0e341c420043fd87fa10042fe91b6a4f7177c2b64f258f6e3c9429c5279a1b606b438787f4a4ef0a4413c52758bc245428ccc65b23311bde09486f6a4e70dc492c835f083149c606a8feca4df3f8492941038b2e0e3a080c103020149b604680c5014d493e1ac924ea4d70e8c0445269809e3fb2933c6f5224f1dc4218454f811e4952131c54f029612c212dc25b0b9e098a250c4a1224e1df2388c711036d1d5e3ab849ea4cb053418052638b2a080a930c3fb1fcd497e1d58374a4bb0e941c7525b829a0ec4256525986ba0e7c1b85257875212a292ac0d107a6029a929c08f014d494634185190d85493e1ca837ea49b1c4c0db524b86b2) (ReplayFast.packedGroup 6 0x4ed632e85e90add4ece118825ca763126429953af8a023cba53ac50914e94eb6118828b04e916f62de84c2a757176413b53a98cee196c3c053a789f2407a9d2c42522991fae1c684948f030a9419987810d4e1fac9c953a380ee044c95e53a1846209da9cfc4150bb54e7603f807d06014b160b392c501114ab69568310a7373d8c0c153998c1608ac97487c4a72f1cac141529d8b9a17649048289223240440f2929ca5f71a2c308849725f5100605883bf08010db62fe8f9106da00d29cac16326010db61b683faa1bf0bcc86f53938f02412a3f5c7dd0b7e3ccc3f550398aca40e29c8c2a5062103f607e8124a61f1a741e185131e3e3e4c138823908420e1c8e1515f83da4c3a807c115010607ca2dad00f0b6a16ec8af86a4a5374c3c94d538f8ac617fc7c94d658c163592986c12509564c3223dc23308f54e362758f02a717178435246e78abe1b9c82f5389870e0d8a9c3c4b109214a6614b9298a70b0a249bb5369a6d2470281cc45f20714e0e1de84e726621904266538186660a9426684d309ea05449b9d3730d7116362af858ca6ff050c390537d8c163f429bdc45f0a264dc69b88f1ea6f33cf413a5377846245aa9bac22b0f951ea63d49158a6e73c7418853718d0a0e348c3922f092944262df83109e6f17142e08f370f95403e34887c70f921fbc3f191088f0f0cc415281590f0d3cb633887b68e673cb480047258e4a403a161c1db21ba1ccc161536fa2460fea998c6012661411e2849046856b0ad42b7536d86220544916536b9e661e829b4c7ef1e3645ca9b3c69d0bee4c9a9b2c29104f54d8e28d8ed2a6c33c8c0b58f1ea6bf13a4791519f89d2467a9aec5f30af9442688486a4a6b70db41b1535982c20f2426a504da09a461a2c5c60d0b154d5e1448356a6ab123c8f28494a54b13a4952535382fa060c0498164924b249435253518c7e158c7af82d4a69f08c47c9534da2f20de49a5c3a70c514d2627586eaa68f08ac39e5345874e10629a1c4f521214d0622f851509a94cfe2ec84d2a67b058c78f533b89d63c8a99cc5170d8546463419190a66f1f9c80953358b3a4382540c59d150215f2999c1590a0e435425e4a6f8a1229ba998c4e70d614cbe21d8628847b3eec11e84d2a2bf457c3ee532d8bee011401f931ea657058c79453298d363ea2993c3bd09d241a47dd823d88ca119c11e85da9eb317dc21d8f58a64b05bc1695323854e4c52990ccb51ada06346fe531f88760ee41ff531d85164c6e1188fa2a6330e9c1bc4e7d8a5e39f298bd2d908054c561a09026a197180c01290caa6270ea41bc531184fe18622c1c0450086160a987c25b02f20b4a986c46720d14c2e60f8ded07a637a2984c3bd08014c1e0b1823b0f99434e2b090d2a60b0aac981c5d10cad0aae15482aaa60313947ff52ff9e0e195a97ec3c309a14bee211855ca5f3015402b859aa5ef182430952f58bda0edc1ed52f382c611322c4c6090ce61622978c429019a1854977c5bd07b54bb6078810ca5d719cc34652e982a23ffe1e1850d09a1101e01880331ffd08f611e8406a5cf0f241e38f07006a079416a52e58ce6161a89cc0b722723e8a862c45f0cad1d563359061216e07b486290290eaa0eac12d80b31ec54b8e019836d23614a861e1850d099e08e495052e18982171418652898c024a2296fc085010616c28b4d1690c214b762e087c8a5470aa495152db8452171a3c6c0f502291e1e34b87870f1a1f247e585c30621469e1d48370837706ec08991a6a54708cc95152d98b9a17641304e6d877239b296bc5630bfe418496092d2a5ab08e410081d087fb10141cf83fc88d311a40b252d1808600fc12d5135a26a4b442bf52d3a0c242dc968c3ab06e14b3e0188164a18b19ac86252cd84b605b41694f4b8bee3d2a86cc67721b14b2e07180b8a593079413052c79a52069c64d4c919922347c0d38df29aab327469581a71c41026e04d8191031a32ba654cca91aa94b160f482d29aab378c68e81a7191d32a66548d55032a31a28d3c4ed016e060a62eccc319b6069c62e4e6d887210726a1ce6d0322350a3efc23b06390fde8d387df063d0f961f283f70bb54b0e1a0831aa2cf177c8b352c186be176a95fc35f06ed4af60c180e320294ae68d892b906e1449e893806c8f77051c08a438b80ae0e2c01a47738ee61eea950d2a109994aee7068fe509294ae68d88087075607bc2bf52b7880a10040228f9088d300b423451b18b0646c40f752b58ce219ec51a503fa0021154281903f0fdd458632e85df2522470413f87f322c209728b6c63b22d9416e119905aa5670cc44d552b19fee1e4c2b782470c254abe8c78123027a0b5a956c5bf1ef54aae338867d134d3e562f386610add0aae32a82ab1f2a1352954c4e5099f4a9c8e184cf09a2119c1e48034a54f11941e384cca54b0ef405b86050805421e1db84dd210e417a951c1e503a14a8632885da889b0a9c8164449889a112294fc5df1fee1e4c8ac83d10c214a761e383c9238600d4088817c9f933f2432a84cca167141c0ac84dd21654a6e169911904b605b42694fc989a21334320846505aa07948e1473d8d4e3f2439e52998bf208d412e5297a222470294ac65d0cc229a2949c2250b614a4630585df22aa47022fac5f50c06241a947c231051617e413a82dd04b933562f383250cc6)) (q (ReplayFast.packedGroup 6 0x4a5c8a69159277e0bdc2ba44e1a14628521e7c0b303da0d842fa890310061ffc3c54361816607b40ac833323821fbc78d82a506220d84115871086c30ccc8e087f1060f1e3c85740b3837e0ccc0f691c10fde1b6433b87ad0cb635942f0937d22a2135c270879110ca0544183817f02fa02dc05983cf1422253c83092d306be0d849c043cf8cb60ccc6b2830726fa135c2f091c10fe61e4c30586771ffe42dc83092d30226009c1af83611e0a18449c0859f079e1ed451f4fff8cb60ccc0a8937d09ae17848e087ef0db245447ff895690cb0ccc8e087ef1e361fcc3c9860b054a0c44114886519ab45c48b548658bfe48244ab881b0d3a4a823c8c4e10f5a196c0f6833326fa135c0df91c10fe6182c3c8815102fe02dc432929f109a0bd2432c65b066605449be84d71ffe28f23c8c4e10f5a196c0f6833326fa135c2f091c10fde1b648a88f1b0fe21fcc3058677054a1a5c18882290b861f243c8929f05ea4584302884c8f23114c0df895b147a4a7466a44e18f5a196c0f6833326fa17842fa81bf10c90bd632d937d23821fc43c787f31fee182c33b9291252e45348ac93bf253e035c17b82f524521e44270486591fe135c19991c10fe21e3c3f987930c1619dc4324cd58a1a1332432c50d25f51eb621581ed148a13943d6890b10ca4ba4388c42b12c6242c19991c10fde3c6c3f98ff7054a0c2c188832d0b7208b49c287490e222962432c33323821fc43c7842b247e29642ff84e50d3a221c44492a08f5b10ac52284e5273207b23c5c33323821fc43c787f31fee19dc15286970abe19749489297229a45649df87c901ae0bdc17a839b08aa3d9a388c71d0cba4a443d6856e8973097c05784598d3a0f0c7c984d302ba3e2222bc11b118d07b621583330cee0a9422b81ed0972299443e888121324ea42fa86d3064a241c22c8a18897307b422b842b066619dc15288650d9e2944396887310de240432d93a909720c9450987a512b11b4e2f684b883db115c21581ed14a229349d485f5064a24044ac829726ed07b621581ed0d9e299443e888114324ea42fa8325120e11663d2895e83db10ac33b83cb0d9e29945209099275217d42728325120e257c8af90b703da418496987f10756415c1e3878f0d1a134c17782892599115e21583330cee0a94432845708b22944526872d1202196c25c931d1425116621583330cee0a9422c86d30cba17a43c584b989ba424480985b509721f747848f3325591b4e3678a5488af219422b84591202428c50944598d9e241c8518a1888af2194199901b0cba17a422b8a4d1476240414b85f908b21fcc7fb823121c6097222cc69d1f3a292c2b2934e88af19742af842b066619dc1528697037e1b3c5328a4110fe21ec48393a919aa13944af915f0fe21fd439b87c90e1e114c94e9381099a142c117822d060e13d451990bd24f2115c22c82eb03621b4c17b80c70e21457e1998f2f1f3a142452e937b1465406e52a86cf149121962fa842b14a21e2e3678a648beb0c9c9d4442b866621948e087ef1e363e5c2fa878b08564f04942442b8bea1e2c199886522be406c96d914d08561974199914d2522035c8e087f31fee456433b929705ee0bd49bac0ad272d4b6e50a90a31205406e19993692036256c9448a14a2bf47043f78f9721970edc26c8fc28f170ccc43291c10fde3c6c3f8878f0bea0a948af86670bf64a1436684d726ea2404865862f0f15432e43985830cee432c9158958a2bf0ccc43291c10fe21e3c3f98ff70bea19dc152869722be4b6c2af865d252e45649df87c905ee0d6c22a8756a037197419991c10fde3c6c3f9860b0bca406a96dc6cd1491457e43283cb0d9a4b6a432c5f510ca4a1436586cd09ae29348adc4f91e5e1fbc7cb8f1b2159432e85b81ed20c20eac34682ef05a6456c8af48658bea432c27c8f2f0fe21e3c9dc88650cba1b2c50c92892456257a9e0c4d721594ee62fa90cb09f23cbc3f78f1b1f2e136485650cb8d961b3452648658d9629522fac5f52772432c432866720ba284419991c110d31fcc3c9917490cb0ccc9e08a3d10ca21a43fb53c1884a453451e50cb8bea432a9decf09275d4ee62fa86cd1475432e3658a40a15f197c91547f7866647043f98ff70fe219dc15286970abe19749489297229a45643e480d705ee0bd4215835b207917d633b84eb182617d49c18f2925120ef427a84c927023cbc11587f10f1e428c9dc45f58d96304c27586cd066617d430591c125b61fcc3f88777219605449e085cd0bba180c26984d1277a114c22f84f50fee4eec33b90af14614f060a884eb1e3e4f02865c33323821fbc78d87f10f1e13ac152831104564ef430193490d62432c32c922a8beb1b2c60984eb0d9a19dc1528697149a29542af865d0a023cbc3f887c908a648b436686cb149a140479787ef1e3621f4440869906660a940a8816102ba0c447c48229045617d47c953c38c8248b29e0d1c10fe21e3c33b854b0d62432c32c82f3247e1a3c24c8a30a5b70ccc8e087ef1e361fcc305869714921cb496d865d20374ac480d52dba3821fcc7fb860b1492284c39689010abe45348ac8603079a4b6c8b053bf8cba1a2a865c94f274a256a821c69921951fde115901b20863f2c30587f7275e29329dec8ef274a240a9ddc65d25614ee6481923f11894ede26185c50f95) (ReplayFast.packedGroup 6 0x4102806c0fb1fff02640b24ff3847208b2190c2af0641042609a80f102113e9e1dc843b07f500161cb80049f2714147fa4f4ba5de1842797cf99266d3c167ca8ff320bd356607786e499ab194c9a8492f8d3e3ea2493c5fd25c5246e34e8f4a923313e482849058d3a40e22c5c6790b1523d62fb931e91e317ac86e48658cba40ea3ffc2fd0ffd212e14493b28ecb0edc26c83da897312e43b247a78bd643740ed87a6900709a42cc4311865e0c423ffc21f05a51fde3608d868fd70c8c49747c589fe046c6c347b58a2e42023d6c33f26711e4606992f08f1713d483c44e789ce1df6300854a8e930cc418845838bf6160a369d2d10d3a13a46ac45f5810241ca2ddc7970a6516d630486108afb02dc12d4561867e494225bc50f1f4d116e34287ea88570a2c1ef43cf94761264516437386ba0dca117cf1b1f2e4eda059c42b01661474117845b079e10ac22d82a506661fbc78d84b7045608bc3e58a4488b702cc9d7845b045e10ac2da82a50fe2158433b865d0fde3c6c3c7822f016610ac199831102a216ec34544b788b608bc25b456188b608bc21585610afa16d6115890a8afb1fbc78d869d06660a94188815114b2221c44485fd264d158622d822f08561d242da8749052219dc05987f10f1e1fd436d87ef1e361ddc3f9869d08b608bc2158333054a1a5c1888151143a29644858887111217cc2f8857d0b3a297c2b0860d0b8e0ed478f823d146e135c27e84990d1614d431790468afb08bc2158a590be6287415283330fde3c6c18881510fea1b6c22d80b30cee1b4c2be862909ae108c2fa474981661fcc3c9822f085628748ba8a648e23182c308457d866629642be86d30be64e0431483c7074e0dc22dac69d0b691b4e52c857d0be64d2c82b45f58bea1fbc78d87f30ece242c2be85f122ed15f652c890b0be645cc2be866b12c517d61da84d509ea14cc2ddc4991e3e28da2dac2290456249c2b185f31f25167e2f188f889731e3c915445b8462116c34e938f016612e49d790a3045e02cc21583330fe63fdc50e93a5051208c453285f904ba074c9da44b9845e10ac52c445b88b608bc2158a4522b602ca22dd0a3016614742158fe6879f403479742f78772100a117c22f0bea196c1998677054a0bdc26b845b09d216ec1e7445b85ee02cc28e842b08b613ca17bc59f0cb619dc25c83c305ed12e605985f5045e12e426f88ee879f0f0c1e7459f897208bc2fa865b01660ccc33b84e10b3e4df448385b50b7717b447745b585ea42447cf84fd12324cd4487459f897208bc2fa80b3066619dc2cf85ed0bce23d22cfc65b05ea23fa270c4db09be23c225cc22f27520c942fa865b016610ac199867708b61384462866b0b3e12e440285fd0b06170c2dd87c502a24d9a2cfc51d0aeb1acc36842f786660a9417b44e18cb617d41e583330cee200c48187ff0abe1fdc48384b989723cbc7ce84fd120a4dec47e44b9900220141de869d054a1a5c3f887c908a641a49c0816102ba08a47c48f4a88b708bc2fa88ff016608bc33b865b0bea1474215914b08b616cc2dc81590f89116e199937d05ea1a9448d87dd1e12116a22ec5e71205116e1998f2f1f3a13d427e89192342243a1e7c5b508a6424435284f50fba13547848f3309710cb68c183fa85ef16d42299381099a16e49a1422f8cb602cc1998677079e08bc9c290a327520c944a7422f8cb602cc199867708b6179c19680b308b608bc26b905f277a1f72117c45b01660ccc33b90a308ba08bc27e82f689733dec0a8910885ef3c8c507422f854a19dc19980b308b6196c11790a308ba157c34b8f2f0fe21f241448a191096213c22985f905ed117632d85e705ea284222dc65b01660ccc33b84e1079f17b4196436187861352196c4df0a02424217bc23109710bd627c84db212108be32d80b3066619dc30591c10bc24df43f987f10f261e3c8b1422d8d3a3e4a0f6d1c10fe21e3c8a6852b277d02ce215833303da47043f786d9016608b493a8a50845b02cc2158a51045a02cc2fa8900845b10ac0598a51066607b432d82a50cee47043f88737079e02cc11682f526fa135c2f087f30f26182c1178151147621cc4378959149217fc66a85d90fa908be19981ed054a19dc8e087f10e6e0f3c059822d05ea17843f78f1b0fe61e4c30583110452256466a8a48845b056415286770666196c36981ed26fa178405991c10fde3c6c3f987930c160c44114822d19aa15d2116d0a312a102ce059815901660ccc0f691c10fde3c6c7cb82a506221714116862f0a0e130a116c22d054a0ccc0f691c10fde3c6c188822b0b8616e418580b30cee1fc43c786970f921154915832d0e921dfc17b422d845a0a9419981ed23821fbc78d83110b7208a405986d90fe61e4c30586770cb64544369836119aa428c4a7422d854a0ccc0f691c10fde3c6c188822b045a08bc2e185b901661fc433b86970b3e196c3e4845d08b6115433b91c10fe21cdc1e787ff0daa1df417bd1c10fe21e3c3f987930c1619dc308868b252e0e7417b849e8b3f0a9419991c10fde3c6c188822b096f10ac48543cf809a012c1764361816606fc19981ed23821fc433b82a50d2e0f3c1b0865b26fa1b4c26b857502a212dc0bf87c9016e157c50a4575866647043f78f1b0fe21e3c3f98ff70cee0a9434b83110b861f2422d845509c2)))) (q (q (q (ReplayFast.packedGroup 6 0x294c80e87e51fee4ed40e9876709be179c32082450eca0f6c52383b505f6126c28992751e3d126e5298a3909fe3f4a17dcf23099a13d47e94245862207b43348a6d0cb2294c80e87e51fee0c6c9da81c505f6126c1228e730c4239e2122c0a103a60934122449b8cd207140f68a6d14a60c6c1888659203a1f947fb93b50c46189c14b8ebd049a243217dc0a106360c4432c81ed0cd229b4529901d0fca3fdc9da81d304fe0bea0e2c31103da19a453685e70636196453381c514a6407426f84250fca3fdc3b38793276a18647a581d304fe028417dc249048b096c48641c583da19a45368a670622179c79084d720be1f943b38793038a10a430c80cf1e95071618881ed0cd229b42f386590636299c79084d720be1f947fb856d06d2223c3f1878f038a18245308245147219d434692911116126c370873b06220c6c0f6866914da135c82f87e51fee1f8c3c786590cea1a34948849b0d220acc85d82fb13ca0a9437384e5220507160f68311063619a453685e70f2619647fb856d06d24ed43d98691111e222c2af82b30c26184406b820d079a171c0e287190e361d6c36f849b1472493c12292e514c1126e33a849b0d153c860df81ed0cd229b418d8a67062219047908a4709ba417c3ee8fa10fc61e3c3f287930bce19648268a390a1e091453086730c124bea826cfcd148d09160f6831b209a19dc4d541c5841a09140e281dc9fa7294c51c84991fa6417a285c4e50a154b6e97988ee938f271c4ee52c58fca1f8c3d9878f0f860b84817515f866a0c9c82541ed83da14048af52c38a0e28ea8afd15f063607b496180b30a0e267a961d15f03da42ec28389d6a2bf0c6c85d915f255b4ab44ec52b18a0e1424516529fa6de106a127c251019e093a948c20f1f29271e05989c6a09f3e8482751a1870e1062871c4d702c64cfc3e6504d8a1e413239cc137036e1ce417d50b3816626920f6c31b0622196485990e3234207b494f8907066a182c948529f8cb20c4418d8671216646840f680b30bce0cd484886b925621fca948c6710d721fcc7fb85e721220b449489297229a4a7c8ac813b0422035c1ce9374a5630c6c18889a50c164a7c851898e83db46840f686cf06364ab605989a0a343438c18d90b3062242ec47092ad2342277a956c5e71e5a182c3f987ef1fee1e4c36c91591f2a1844309905f06ca0f440e9842304fe135c4e891190c0a0fea8d0d0bb03da1b3c4ec50e3a17607b487189d921c60c6c85983110bce42ec338865923424b0c35a87f325624ab2961c60b255b1b3c4ef51a18622179c32c92411305438e18d90b3062219c419390e3200542ce85d866913c619a418d832d816626a20f6d0bb03d90b463388f2d21fa4efa0f6c31b05a202cc86d87ef0db219a44f1909313a20cdc188867120be07b44ef85f70cb2179c17a89d709ae0ef43f98ff706590b4618d831121661fbc36c91a12126417c801898309b60c6c28e867106220cd40f683270cd2263c1688a41263a452a168c327255a0b44440931d10094ab6996887c85a30b4446b51a18cd226a2859c31b0ce21ae431ac33513050c6e8d08311063618d42f38659255a49044d345bf866a16fa31ad2c323420c44859863f0c7a27841938909052e18d43f28ff7251644640e98f948c6b220c44291a10c6a0c4432c901d20be286c26d82d114854b0e181922aa55b0c6c2808634a55705c41fd527582ba05bc93a82d2861b0cd41864635949e1b3c85945bf8d761ae42df8634a53b058c26a527989ba286a93ac6410c760bfc08f9354a16742cc18d8a631486182c93a927925562784188866914d2220c4428f7b0fde1b6482f84d71e0549e693a831b14c619a453490b31486196432089a726fa359426b83271212428c50d84df1e42293a93ac31b066a48aa859c31b062219a432c922b14d2179c4d392ab066a141c92090b314360c9c8518908a31b182c35d431b86364634527431ba34229ac18886430c760cfc99c86c324a2290c27a8a3509b6115482f87dd1f4212f40a8815906362782915d0bb13c148a61159209864e1cf284ac697054a046c33f9094a34319a4534518d8d9229aa7e6c5051f99460e320863b26721ed428b8347264a1352168c0b70c8218fc31e863b254a41a483782d1074e0b1417f9182a0a3146483c4311862219ac52b47818cfa1e02168c4e9016e41bc95283a720a2060c168811323070a4c12d5051837206f496243118cd6268c1888a3d20a2296c059930713b5414633589a30c760c443d68a3c862319ac1888a5b016642ec4ed43118cd6414418884db0d922922188c6430cd6463482886590c76460c3ee8fa10f160c428c1c66b20a219648c186a4862312f425f863708aa17142db8a310d4a1f7486392511e660c444ed518d82a2056496189daa30717842f685ef14aa285498e8902a09b1964320904ca2ef0e9410f85b0a2d7013c026858aa2c70e1c24a515f8c823dc28adc5f7125d3dc62868f70a22318a42e68418a2130a4431450e38fba3c2419a86b8a1bb11fc24950bd8ce6178481b50738bc216248c686a4a0a319ac3348a58a08f448c20d5041866e262281dc67122223cb281ccf831ef5406e1d1838e9faf0a5c7d1432d88760cb27e3c5ed09b218cc3158fd7203d3e2e26c8f7f1f8e1ae47cc8633274d1e163c28f8b22361aec7cc862b0b66) (ReplayFast.packedGroup 6 0x2d1c09f90f9023e03ec5938f1f1fe10bc69b88b9d0152099c586834b171608444c0856312f6179c330894d05e21cac9a3828285e34dc45ce834b1716084405e8aef026620bc41586ff0dc62f0c1c885ad021a020c076811e84cf4dc45ce85650ad20b945bd820304322f0a054d371173a28342b2856905e22ba45bd820304e6099c79e808315a62e2c5b5921b01522c340cc8b27238e2acc124808d22f92ba69b88b9d0566158c2b482e5161a4ddc08f8083027a07cc574537785664dc45ce80f315d247745e14a0d80a601549bb471d8e3a194c9d29055141a25927f8c15912e528364f2832514d91fae7f88a0d0fd626029ccd37127314e969b885630aca15a401286cb03ea169c9cccbd506964c5a38ed3710ca618fc16a93990c7e4dc432982d5274a4a442b2863f26e2194c16a8f3d0e3a174c8ae8f89018209da9d2d3710ba61724144825f24eb194c38e863f24e94e662b28f3d0ba6158c2b4807300a207c41448276a72f0b5c66a938f817a4dda9c0c1db16d14dde58682e516f54dd62e9865306963c529b8c5d3068e0d449b58274a6df03347f65105a20a30028e9c5630ace474a9b5c5650ad246d29aac24b049a2d9a943c5d30ca64a1a9a8c9cf127a0c944c6534f8ba23f7a9a5c8f126d645ca9a1c2251fb9088e11185aca523158c2b49290a67f2adc1ea8bd8a66f2d0c1238b469fe34cdc7f84f738ba617247b9533786520c9c4a6532d95662ec41e98bb49533288c54c4b0396062b2c0c68b20a64b2cfc5a282b7168d4c7e1d885aca62f17242e9825d262e2e6a98ec20f04222d9a98bc63f0ca60b545d68b7717860adc12388d2a60f15942b38483071d4c1626f8a1ea6070ca47fe5287a50e0c7a5dccbb9168d4bfe26c8a92a5f7194c38e85d30ac617242b4863f05aa45744ce8f89015e097a978c0f301223e22977c6530c7e0b5a974c03b25cb083c7f64a23a5ca136c51152e59516137c5104f218ba21724790529d8ad2159c94e52e38b9218fc0bb86b0a57705dc1fd529da3863eea546c4f715194a4610d81f0a4eb45740578f88a43f03ec90f526b89ea421a724c2b9057639227eec3af0b593e361d68fdc8b173ef47c6858aa30713ec25f506388aa418a8bbc5ed0cb6462c80950bd8cb642f28adc68308be22ea8a2c3c3084143161dc84208b77136c2dd901f9f2e1b6480f862f20053ede02b805107723eda85cc07100ea12c2340c68125f141961d183ad083122e6862933d117122ee0298057092922e685c90c5117222ec284850114f522ee9ca90c4917313d445d88b920c9448632592baa18b42e450390c50a0227f2862c4e52172281c791850913d942e619f90c5217144362928df8a18b13d436183c30c924a7285cd0b924a227b285cc4ff0d9227f2856c05724d50fb608f938686bb0ee41f6835d0835425606d939d06ad41960b183f6a0a30cc4853504d8282439a334c3b90872106a0f2c1e50cd140be21f855ca00713748094fb986623ee2800c187196d1f0e7ce8f8d0f853f4e1d0838e9f8f18c435343c9838a1a742e883c925fd135634e930309a93dee0e2869d08be1454341930526813dbe2f792289e4302c420145ad8aca158c2d646b78d6e3c8431891209e433dec31586b69d7b17843534e7984623dba739c2250601267610f81f08fdb0eec8ad47ad9956379c0c68d5686bf17cc11f892f204e0d7c32191b08b7b3c247d084550a0616f4800478b812600d23b2d065097d1d562f390b88e7b1a74862471d838a010c02082d88cd3079c7af863d8b3645dc2cb45c78a523b221e6c5ff0ea90c6e64d81a51a510c4637f801b00ba043217dc20d05061cac38e86e300160772122c6c11ad5071617d81c50c760f3412287ad13ad09161e6863d048a0c6c18885e705f6071432c863b232641444ea43cd8c7a091418d83110bce071432c863b079a136c8c9905f0fba3e847999051215a26721e6c73d0c7a091418d8311079a071433486590c82171c24d87d10db2417c26b87b51fce428c47f45c78c76071482885c714591cf631e824506360c442f381c50cb218ec115832720061cf43f1878f093641444ce46d582b2432431b84bc8c7b1b5417d83cd13b20914188863d20060c9c85189008c7b0f3436a82fb13b2091431f863d0fba3ccc8a286e1920242944d046d5879a19a436a85c71fcd1b561e68a1305f627641228311038a18ec82f87dd1f42171c51d83b702b21e2c25f4623816e184630293168b8f091418881c50c821ed41e184d7230615b682f81d30fca3fdc7ca442788aa05642614245848a0f3636481c4848b071431d90790cd2071412285171489091633484f514a20714122866909660bec4f1831b0622157c32c910d093242544d442fba6460712122c519146d07b62068362838b07b40e28a1f214607b448681ed062219a453685e70cb242ec4f2832704561cf44d541d5864e24320e2c1d50d9e07120eac3cb062207b43348a6d0bce0c6c32c864114a640743f287e31fee1e3c9da856d03a6091421383cd093628e417d81d5148d126e33a87ec85f70bec79141d58bce40743f28ff70ada0d9c1b493b50fba3e843f1878f09be223c44584fb1f8e3f0c843868b0d1a27940a8815502ae04ec948844d0dbe24340ea86d485f713cc2898f1f26e205bc53082d305de40ba122c31b062219640f6866914da)) (q (ReplayFast.packedGroup 6 0x2345cf8133020e2c345b682bb241a043459680ed243e01dc08f482381ae03545c68355169d02ae0e08bd90e3e02ac3b4c0d701963fc45c68ad504d22df2055c1c117b20fa40468b9f026600e47d9804f17ae02ac1d28be0815700e40e08bd907d202345cf81331f66012456a804f17ae4c1c20b8bdb17be14940268b7d011a2e7c09985630ed20b745b682bb0156208c0db81bf169d1da608386530aca18fc79e82d887d30e441ce8395164e2f6a0e0c08d07d207045968769169e05260c5818702911da61aa8b8d0ed22db40e08b2d01e202345cf8133050a0434380871f1086091c5d84843a1f62df41338be08ed3070459680f1011a2e7c0998285021a1c0c39d81070ac62c3416e8b8d16fa3d3c170834d1789029604780cf01490a16046872b173d07060468b9f0e56023408386530c7e070455b828516da0b645d8913b049a2312142c1c1011a041c2e985630b9215a4586876904be07d20e0c1c102d22d3a0e0c1c1019a031c55b8ad5007e0144208921f17be064458841c1811a2e7c14281c10e570ae45d842858ac61594102821117c22e3431283af0b5507061428bc503821cac421834b011a041c329863f05b22db45c68ae91762091c4624ae98ba6172412e4843811a041c2b18569161a2e343b481f504860a0a3b4c08d07d3041c97741c1811a2e7c09986ff021d02ae38986fd03810236055808d169e0d1c5e28285832e064c0a4cbdf08222b52073c5e90ed102360a48b8d01ce02ac1428fe10ba219442e4863f02d205ac5d88ab708062f74358824b019e02940468ad5082213342ad8fe68293039c14286fd0ac615a40a48ab7007e024c53f8b6d17620af40b48b4f0262043407680ef1f12014c5884149850a3f841f4814915aa02340528243252221045b6414987d20524142917d16da0d3c5a7813121e221061268bb087d303347b541498566472c42040e782922d3c1428fe1165a039c55b83e9069e2e321f4c0cf1086481a0a4cb2d02620522073cb2d07d22ba45c680e702932ec407882850dfa043415982bd23962db2073c1490156039401f82850e3604d40948bdb16220eb47a880e716fa08745b68bb1048e4712574c0ab007e03c414286fd04422ba4086813502522f6c58883ad01cd2ba62b4856314fe21065b682bd17610fa65a78b2d07d2061c56a43e9969e2cb4055841103162f7a055c2850e3600e49b58b7d009a3fc44208b8d041202ac5a7813119aa2f2c39740ab90822e34142871b26d62df47f886fd1fc217442e480ab156e05a459692e302ee2f741fd8fbb07d22ba47f340ab8142210c90380ab165a4cfc0b58bdc9087158c2b48243049244745b64841850a1c6c9b58b7d1fe23f844218ad510822adc04680a504864a447c28b6c908315a42b18a7f16da4dac5be82850e361bf45d882bd238a090c4208093165a03c408681311ed521062e885c925960fec0b88177165a2d3c078884090870a1438d936b16fa3fc437e805122fa2db44218b4f02623ff401f80911f1203b45d892bb857a04327fed36b16fa0a1438d8ff122fa3ff45b6517d80a208841428fe10ac615a402191cb03e229fc1598243156e43c49038129165a487c5884843850a1c6c9b58b7d16da210c7fecab71f0b2ec412691c49087210c7c28bb09fe32f642b1856901ae032c06880d5171a2b5455b8b4f14fe210c5d88b6d1f0b090c8e24bcb87222f2a142d36b05093dae1a78b4e9797158c2b282cf241d0a165be872906a22e341048bcb17b2035c1428cd58ac6159430785a717c12f2e2b28f3f17c12ebe1d2841896f7158c2b2920a964f4c1c5eb4b0d8ca618fc16b911e95d315645ed4a038722088c90748438ba2172495d84a6908304c4086482b818e034c568471d8e3a06140c38ac8815302a4420832f0ba61724501882b05120972415c0a910822ba44158331129a210c1798a0a95d302a419785d30ca63c52506c05100aa09f2501c5d30aca3cf488f8274908302a419793710ba6194c2b2863f108209d479e82d4908302a41979371051221024dfc6131f0a3af2421c8ed0ac6280c9b8856903ea4e044a648418ba6194c31f8cd505aa4a4413a482ba6e2194c31f882b1086009446e929126ea0b54420898d064624f2421c82b26e2194c31f828911ba4a449ba82d526a221062b189c326e2194c31f82d5108520ae41580a9065e4dc42e9856504ea3cf498b482b8ac61594415909d139d20b62b185650d9e169a39ccbcb169502a62b180a9105a273c2b289cd0e72482c415c8410ac6270c9b885d30ca6172431f882a90873ff449e484190864dc497d91dc8e73159405489c90ce6158c4e1882d139e1984420884326e22f545d6834b069a4e645e18b9b16c6074c10880d31f2a3c147fb87d70d164a1c296898d064a1ce2416c0a926e2194c2b185c90aca15a431f80250d961b3446e85a7137e2f541a5834d27321ac49d28bc317362d8c0f882d70496021c9028ac5240247ba415c25d05aa2374981893c8e3b2c140cc8acc85e301042b48567013203d401a42678aca15a410c820281534dc438e8baf015200949d28b9d0ca618fc9cb40a9a6e22e7450680a904ce3dac9434267a6e2099c5ce8a0d105a4a1a133c653173a159431f82d505ae3cf49c740a9a6e2194c31f8267161a02a405e82d6815302a41338b0d129a0d2c5c582f101a6) (ReplayFast.packedGroup 6 0x7ee2b4856314fe2dc400083650ba217248e38af5238a090c95580b8838303540a4856903e6158c53f8b71168209a45c081c300a200fc0488f8901da018403187190e3e1c040e08b1303f60bc41728bc706862e820e0cbb5007e070495d8af485e3018c17381fa829307cc14a80c715c607cc1788043052a031c58f819102910bc60f9829508220bc40c58b3c85e307cc1788b38852b0ebc14a42f1831209ac5e841f381a62e3441580d5172207cc0c88411172d07ce584804308222c940c58b9682932b8c2088c08821b158c2b2810c821f158c2b48205041a07cc5b9406d81a606da033cad723aa2b7a022c10f002b1bf49264001802a430400a88410001003e2b1856923da29fc7fd4001801e00040338063040a2db400a82f123a62bcc2b1856923de2c0459391cb03e20acc1218b87158a43c4926400f80022db48f88b26800330045b6801505e2474c57980010a62003c06983511721003e579800116da005417891d3220a05245d281390ac6159c02280390dbe3f8437e8377002a0bc48e98af30a620f2c1fa8abb014e003c8db404595e600042988b6d002a0bc48e9910502922e9409c82ef0ac6159c8fc83771762189455d83cb24de1b7a000c0150ac6159c56a82f1002a474c8828b6d02922e94579813905de00548e980450ac6159c8eb837700ea0fd48ff86250dbe01b47f0877108622f8c55d9253165e029c936800115b211cc90f8b128c4b00e401d80370c4a2a8a5d2d36b16f92e1e00a82f10ac6159c8fc4b6d802a0bc42b18567170e2db48fc8ac4970f08142b28569175a082c1018b8696db2e945798b6d002a0bc48e9910515e6033401b80150ac6448c9348be897632bd40b78b2e974b2bcc00a82f123a647ba0a4c14900292e7e106821116ee47c45d64625955647c455841c180a60702178c0150ac6159c92f82f08507081c5bc409d836e027414142f1802a18941784b8d81a603345574b7f827204ac58c4b7d809e01345bf42f1a6e20bc2411c82317cd144628880a8964f4dac7fd42f185e22c9a5b6c139169f04dc5d24b4181aa4862593c5630ba2411c00a42f195e600540228051164e0bc490f81b302f90bc60288015008a172417884011f1203b40a4910515e6477c6008b0116363d22593c01515e617442b1856701560ddc8298b271ed22cb659e8185163d2c6e600922517d12bce00a8b1b15e52c9e32985630ad218fc16a81f1010e475a58dc5d30aca15a48eb808706aa0d3410182749623084489e4af3802a158c2b3925f16c52ba65a58b3f04d22d040e180ed15ce2c1417381fb168e1bec95d4ad587960dda55bc2e522792a260948d588693067c1a48ab491f3174420d42958ac6159414a4625874e475a14ac625052921062b1856724bd208e5fc847316351e2e19386ac85e3158c2b383768293158c891404380a603ec3c540158292010c2a181490086155400a81dd8ba2107200ac8231622014400a8af305e20772411c84117b2014400a8af30292208c5ee80430a3a01040798f890116024455b933f01a2029c37a877124862f5c421c3a3260d21060a48555008507765968841030a2d3a0a4c841169e210c596814903b9210e0ee8841169e010c00a8af301562b540ca854517bd07765ed8841169e208c5ee80430a3a00545798bd9073a03540ee8b2d015605b456a8ab7267e499c93641dd90822d3c421801515e601040ee484382a22104411817e908306fc02141dd83ba061c5888ad500a64bc2411c01515e605d45a7816f165a010c0c5853d17bd010e00a8af3017a210c02187690ba2172431f8b11104621045ee86b11fce47841fd47698c8e194402980570921010e421804308fe2c443b48843008611fc588882317ba005457985d10ca2059c269872a91e723e427088f28e5717442e4863f0e5527ce2e4863f0d61210e00a8af323022c4441188431f76059c3b44843802a2bcc8c08b1110462f742e885c90c7e210c5a7872b82e61caa421c01515e646040ee8b10904700544118af2908300545798041253a208e0ba876983ba2d3a395c4030d623f9a38dc051218512d6313912e87d30eb49024285875a12ba0eec01515e606140c68b2d01562b520e0c0f31f11043631085a68087010c2e4863f0d6217442e48043021a100c5ee8651099a3f9a086cbdf00862f740868b2d096a174432884cd002a2bcc2e986530b9218fc0b98b4f17620c7c3588523114627cc5448325060a0c9c4b78bc5122e0d1c93a410d802a2bcc0558ad517be059c0ca8b4e81570144178408d8aca159c7e94043802a2bcc0218175169d010e5ef804303162cb2021c01502de2bca00ac015011a2e7c0838211041e2e345868b6c802b07045ec808d173e04cc00a8b1101de0a14086870100861c7c3b4404381de012c5ec808d173e04cc01c85650ace1bec38087071f660e44907839517ae0e3c235811d05ca099c5be401583822f640468b9f026600e402983e901561c04411804315aa012436f871b0e562db415d920d021a2cb4076801503ba1e2c4208ab68f1715a42b3803f0f151cae04681070ca618fc16b91dd17c1010e055870100a602345cf813310862db4021921f165a03c4395810c908702ac3808843171a07045ec882307d2014c0468b9f026600e415d920d021a2cb40048015243e1b7c01f871b156e09240ee484380a6))) (q (q (ReplayFast.packedGroup 6 0x7061258e3280f7126433a868e80f31e0c3dc40778bc21aaa020cfc30b8a1b5201fcdb7057a376a00fcd9321ee348200ec88d00f200fc00f801d0082145c0b24041910601dc00f801d02ca047c1e1807b00820704430849903f501ee03b807b095a142c25841c1838207ee364886e838320d403b801f023e01043e2886080831a0c889403f80f2220c36286c7110e21f432d803f0fba3ccc4238887106a017c8528800807f010401f938b09ae060203cc88d068242ec3628fab02c61b240e0816b09e6428c03b801f023e01e418088351106205c443880105e60ca46a68e87031e376a0e0c07700f61b2482a86550ca6192c7d5816306321b1411d869f008200fc00f818324fe105c20a83ed0bb61774441888710de219c430865b232502ae47883230e49017e14492d080bb199c2c1405b866a0a84192939280b3015402885d904f9002e0248c79009a35041398d6f04d2352402c805b00ba017c0058f3d1a6e02ac1218d6304b60bec15e8ccb02da05cc0e040ab809a35040058f3d1a6e012463c82691a9202ac1238d62838334540c48d2c8157002c0248c79009a35041398d7d100e02ac40886c30d063d846c740ab809a013c2c5400b809a35040058d7c801b0e7c1b9400b8b22363a004c059001a002c004800700b60af41889130814717bc8af40678c16179c33887b70fe6466481d8ff72309018606186510ca6028c0308b0502e605a4082834315922c7c03080cb01922c4c14a8b0880c702cc4a040618146030c00083650ba2158c2e4856900c205cc0bc8b5b00c629fc0338b5307f6032c1e88acd068604444a783512649019e06180a300c2018c0b982f080c7028c030816d018605cc32985d3063e05e42e4863f0d622d0c0648acd068604445a385d30b92018c12e8b3f266e2314485832511c1018e8ee8b6280c3028c061806100ca0004033816915ce03bc08586fb0eb6018c5a180c901ae2b345a9840f08222d449258b5e80c7030c03181fa80cf028c06186510ca604141a183490ca2194c08280ab014600fc03085d10ac615a431f817725c6134c03380cb019212542ab81c114fe0a547a0834503322cda1a2c00106ca3f9c1e58f211f122c0402b800101de1c1440d8bb3057a2dba0e0c1991649019e32985d3063e19442e8817709a60004971834300c2158c2b48ac715ba2b2c07781c114fe2b4490185571fce0f2c382819d00cd07061a1817715ba2b4c971803f0ca615a42b3863f1e821282055c0a3007e174432885d30ca6158c2b485670c7e02ac53f8063068a04141bb817725c63d04269831f03822b1c56e8ad309432b3c15e881b1282255c4b18035064e137405780b111dd070605180ab00c60d141bb86510ba205dc26992e30196125414a81c1180112560cc8b2e8383028c05091e1011a0a545808be901de11cc0e0437781860d2638e8b20868b030c0b481fb959a032c1788b5280c715a4051856314fe030c03080630ca2194c1a1810502d209ac57440ab8ca218fc05180a10186194c2e480ab16862d5c57380c901ae03bc5668b53081e0d0c8f08b51020a057423981710d620702055c0a30ba21944329817702d24b8c2698105068602ac1a28adb08e607ea1a2c46b019603245c88b93011a11cc5c740ab80ca0d140fd80cb01922e448f080aa83f72b4456b81fb24050d1632880a301420194323837b092202ac0648ac701de2b6c06b81c0868700fc2b485670e35070603080650002158c3828a311e92128451b8a2d09b217a432e86a51f0e4bd2055cb9315d62e540778f49146e136c51640a38186018400085d30b9202ac06781c1068647840468345171e2d0c5848b9308e60d240ba8aeb04be03bc38280a311f90d2600083650ba2172420181f317290d161a1829501860d545b14343868602aa0e0c0ab03820d0e06880c316a6033c1aa8b9083830d2405580cf018a2b44207834302960eb40e0834486930d541a143458c8e1944208849509510d0e05580cf01862d0c06182f0838302ac06780c303820d142ab8342868b0344061855916a5070632386510382143c24741c18156070406780c30ab60d0e5a182f1852a2d8a0e0c1c101560344061800106ca17442e483ff16a62c4c5f18beb08e60bc429f841885e300045f781f387ae283a0e0c0ab01a215942b3808d24ba2fda055c0ab157207cc17880c31552156432386510aca159c24781c085e3030c554854705e107ee8f0808c83e702ac55c81f3158207ec04682f083f702ac55c81f3158207ec55242f1882e2aec0658aa083f7030c554800106ca17442e4863f03f62a9c0b58403157e1ac47918fe683f7066420b8aa083e702ac55c80c31552191c27a81f324fa4d840548501258507ce2b285670383497456240ab954a02ac55180ef038207cc0d38aa083e711d4000835901862aa4030806506fe06a43b08ab50e1609cc08e8aad05ca0d1455841c181562a940e08aa103e62aec06b8aaf04d22ab455180ef01862aa4031834f161a2ac490d8ab683e72b040e084111541070606580c91576070455740ab81562aec06b8aaf01860d5455440ab81862aa40558aa101922abc0b38349154d02ae55280ab154e06742088ac08187033406181f323fe070614a8ac482932a9c0c48ab4818707cc06a80c302922d04028809104d22ed45c081c103f62cbc1358189178d) (ReplayFast.packedGroup 6 0x92462240ab92ca243405589e494ef140427f84fb14ed28362e78a0c9863084c0fb828d04e930660fc8c158cfa0ba25f1c941053e260a5efc98d053e25325ecc2712475205e33d85090d711e0633183250f011e167208e87057633c2103c3350a0205643c241df855207c20e1c1c3040e077c89586f687930f1c1e447b18cea1ec43c790d30b0e11b434543d9a1760f6436289648eb319743ac878f0ade1a340e982ef05a90f6619d83d88be308d479544b999f20aec72543d9902e1b34362928509ae199c36585fb17b213c452383d9046a3c440b882891e550f6652982b3220208fc8d88365143e0edc48689ab14d6299c2f8842509720f6240bc6c514b62f7c5f186c50d9a294c3658c151356287c53385e90cee0bcc91f8817084a1f5c0e9879326223e3a60ac4f11f4a0d2c9414be38d8a296c5f186c5182a45945354c158d8a26aa5f1c6c512192f8621183651f692f7e3628a6a97bb1b145334ba1876e13648c1455b8c960ab41578ba10ab52f6e8b4927a97b31b144488b2495e714345794bd7810a42122dac5e3084a16d24a2c8c9064e25125e8d10f14ad03e626980f902292f2e0779210967319c427c86b4863f0c7c89f8653055e2ce2400c32510012f1e275906c978b49440904bb580aa071c2674bb382e23c8a5d8c21b05a91aee11d833b04f118de27c87f50d7213e43fa918d0c6e19f44d246378d9613e43fa90ef0c6e2ec44e5463789f21fd487787e709b61aea185c63706151aee35c86bb0f3a18ac2d986a513952ec627c87f50f392e860068fe92626122a5c9c3b7200613747b64095812a02e25c8c3af08a12e3e05b92d920a52e361dd8362970f17f434f85db1f020904493803487bb17b41ee4b81855e0f125b9d3ab0835223607b87ba87bb00dc01e83b709ba0f72052cfef01491c7e8e282bd0e3e1c044464b71857244f200ec01d1f192dbe00e921e96db00749434b51803a4a725a0c01d1ef50f2600e83c8967f00748564459803a116259cc01d21552c9e00e930e86db00741b643f7803a0fda592c01d271908f600e823c961300749b34af5803a4c9a579c01d25512bae00e92e6871700741c54ae9803a4af2224c01d08912b7e00e92a0899f007426742ab803a0aaa56ec01d1f911e9600e87a495b700747834ad9803a3c0a56bc01d23852b5600e915695a700748464ad1803a405a567c01d20412b2600e9018958f007480a409f803a027a149c01d05252aee00e8fce8fab00743ea4ab9803a3f6a1e2c01d07892ade00e8f90956b00747c445a9803a16a2558c01d1e8500d600e8034811300740444aaf803a17e48ab4aad87a63062553c24b048e30c2552c5e70cba417c9628f9e9547007432782af055a08d485540dd81ba42522f5c5eb27751e462f18790954319548904a8989f23e2a373c6610dcd094626c82508f1717bc3c54a818a0a422a518c65b20e523f632e853e911b04a48a0488781e24842004c24d00111fb62b387ec88c311849c448838a2e451243ec33f1cf121d619f824e90df07148414867838a419a432c1c5246521860e2915c85b7071416d42d7838a0b5a336c1c50cd9002e025800a908f14548ad4841838a2192369c5fd0da51b9e34886e6907707149574835838a3d023d3c6650f4d1ea632e87a8906317cc540482b8cbe436240bc65d22cd19ae33591348a7f19c494b4003825e000a009c03d2425001e1e980ad0dde029c00380130a7d200636c8f1b054245442dc83088b8b014402b841f0b8a146c1e1841a8b8b17143dccf2310d5171643987830b8a136442745c58f0621cc448805100ae107c27a87b90b8a0edc3e288488f73014402b8891083e13d4029841b0f720ed42ec88110fde3e5c25f8151063a0d34400900690233ef486d883a9003014402981850fd3061c63b47c582b243547e145c5908a056499990d5216217123dcc68525f11eae796900522b11e0e02b80510ec30ee420d474390d6136c444473f80e2015c02980750c7619049c347278b9a106a392c193034a349a38dc0ef02521c1238cc63b0c821242385cc291c2a0f4c70246f9864a1cfa36ac337066a20c235bcc1507aa35ca347c193031e31e2244c52b1c2d0b660e282d8823f050408f81230912451a312c001156a0f4c5e345c5866a18cc31b90d70d7116fe12580a48b6f0ee491b42cb843a0b2c8cd91368b23196c52144b58cb6198c4b042c3875a12d2128c4250f7213dc7d087952761093e14490cc8157296c0ed86650bd60acc121888f054208ac19188f101560b0c3d387a10f5604cc1088f330e4e0c3c127825101e21be4372870107221bc492983cb06d20de4721917b1d61160e00e864f1f9e3ea216ac1c505a9156e00e864b0caa22ec9c480348ab304fc7a645578e863f2c7cc87e9098216dc3554547847609d229fc03d07a60e6481e44a98bb20ffa250c663271512561798a62873f0c9c35b43778f6e3dd49c543738c160cdc7e843499e663c2428085be80bf1fcc3c9871080bb012c544401d803a01743f1878f110620d48578816803b007444190bb108e02cc41a405d80ba017c2f788830cb61a9c193834900ba017c78c8816869342ec423405f80be20021a2c2b91c750176443801d110620d405988472176205c02e887500be45944004311876e137481f42bf85e60a7c15f42f183b63c120fdc6330f6d)) (q (ReplayFast.packedGroup 6 0x12ba5f6c217186903360668bec97ff063c0c68cb0825304a4661812d19a12fee027804b1aed2fd60cb81911ae12d565ac8b5497e3183c2b285a716c5033606980cc97db033406b80cf18492f360c78cfa9797373c6eb81a91a352f2601692ce9783063c6c541cd839a0ac25ddcea5041e39625dbc2e305ce3982570c2e305ce371a00fcae1003d2eae01781648e3f1c7c6e88dc1048e37b255ac1051569101e2b384068f4705b43d14ba3833636425cccc81031a342a5c2c1cd006901767ad8de500b91c9663987251ad12d260258b48803f007c6ed8c7d034a341239dc2e11a3110d639d84348f4700fc3d14b5d830a063c0c88db0813b034c04e49bf826226fa39dc0d70e751c7e6938cd71bda370438f8dca96b308341088b591c7d2d565aa8b59840a46f47214b55841e38d25a4c04f009a34f259acb351a620af46a6403f807e0ae415d8db88f471e8c66882b7199d2cd615c82bb1a652cc6653818f18d12c761d585b0962b173c11c823108f92c1e01c91fa95ff34440c78dac825304cc09881291a392bde16680b895c3376c7018193031e319230bc1e905fa0b4a066c617019a035461d4617983a03446e840c58c2e32340628c1c818f031c57b8ae095872b0c64c4af781a2032c6054ae1984a031464c40c7819a03540638c0e95871c946fc49bf826e04ac662498d80a203640444435a20e10d465146198c3239f474046198a6214b473f4617819a031c60645b38c3216cc30b49798bc2196c4df496d8c161c4433c903885ef0bdc228496780a2105420b8db681d702fc07548bb8ae2181a22bc13108ad1cee0648c988e0f0e547764703831a343a37fcc351e7a0b6a377cd8d031e3b62327c64f0a5e14c477e464f9df214b477a464588e63d222eac0550ba9175e06480cf181512be28c84ae8bab2b6c01a81c705b5120e0ca818d1995115e09a81291a510e8e09581391991011609880448533037c6c7426b81ca114209fc4870249017666e805d1a5d04762fb8fa681b7036c08e826b0a5204fc57b816f03162cc2135c11d01b6392c28e8bf515fe14c45ff83a32409047606d8e4b0a3a04741358bf50a6247945ff426b8a3a149c29491e517d9047606d811d175614a45d1411d823a0a6408e80db17ea14c42978bff180a041c32782d704d6422458e426b97820ae409885d70b962f2c0c7818d030a1c0c5e98ae116761cec13581711732097c561824b08ae3d3a08ec0db0262392c23585d517ea14c45ff8483163a03bc5e092110df61c1c0c7818d023a2f4c57082e504e62e122eac5270a522fb42418191162910764b3896c81b7036c5b08b550a422d745ac8e4b0d3a1a6c2eb85d50b961a6428084fb14ee2634549841d09062c1c0d4819d169a2c8c13581711692097c193891e8707050c257413f8a52148c5f840db81b61a7434d851d1272036c5e4851d0c8a0e0c09f8bff079614ac602816b02ea05dc59d8aff15862edc07880d1011e029c37786ff24220d4c5d546458c8a1a742ea85cb0d32498460246458d3a17542e5869909e605dc1ff43838296495a14cc69d0a3a1a6c49c413f8d3a1a6428e8fe709e630142928bfa81b70d342ea841d01b610641c1864d0c8a22ec5e4851d177604fc292898d166a123c0a5808905321a6c34c86d08533036c2eb85cb053218a44bc8274931b1a7434d869f1cf104fe5dd85d5083a036c20c83830d36172c34f86990a3a2f4c5e6835317560d543688629131a0b8c1708b1d170a04fc4bc4bcd97a60cc41a98bd30d3a1a6c34f869917820c1459d809902ca21849a84bbb8baa10641bd90590a022f4c19a869f13ba175c2c5835503f209d259ac483179a156459a8305177539e627d89fa979339e41a68bc89cf32fd40d481a3162a15645984e638d361a7428d4e5d8b9217441ff4b5996c214945ac4e4b8baa1062164c2c90cad390e7218e4b0412398a725ce6f1c87082c1088e5c9c6f0ae415e8e369c7707f405c4e33826e4ba23a5d2ed060a1c0c3a5832a9c0b12645404aa1855e2a825c0cdfb0bf732cc0c68d6a8be342bc4af43e38be20cec11f823b250a199c2fd85630d3e2e048d883e30bb52e062b18f388be30cec11f87df04764a1434f817117020a242f84b818cce17ec2b191b125824ae2497c33b20aa24bc11f8b809c0734246c9818d18fd376e6ed819f0312066c6334ddb803e061c0c28c6c9a7308241088d3883e70f5c0f9811b131d36de1b18ada800f0e640034d8f874e11426bec327045617bc7e383088f8b13ec26c83b70f8935ce2f191889a93198c78544bd88aa141425e4d418462158c2ff85da8b07194c2c1439f84560e7a1e6d061216e40a41e683ab05fe0a4a00ec051003934de1d3912e99ab07240f74c898baa106a61fc03923f9125624a89a4986b07341014a8b822e401c0c2818d191129f670183d718491116359890f088929be15082a5127924560438450888b111448b490f922a13e427e890e922b247c27b89148cf319f433c867b1359128e1ce84a2927329dc49c8a7d0a0a2a2a2bbc57722f525e602a821901110036006934506f125a630a8f831ef924461159390888b140c488443f888a10fc044496792d213e427e896692d325bc281896892db25e44b984f712d924e62838a6e83830704123824d187d07060e08c3486672524199893898f3235c19988e0988b) (ReplayFast.packedGroup 6 0x352c1368239099e13d420685990df10c366e593050fd63afa164cdaf088e12a45638441078618848d4832f02ba0544365869d052229b430e8d4b17b208a41368239099e2b5c234840d06c616641bc8687061a0714164857e861b14048c084070af60c344858b03048e092c61b4c97a1fe297a4bec9dd064a257237cc97d0df2325a4bec4b51bca43bc7de897c9bcb1fbc36c901d129d376e23481ec9b5f1a741e1928a861b35543f78f1b061a278a6cec93f1b39360e7688ecb0a6237f2612c5dd140230944b04a018cb628026aac6b921de19ec541493f89be289c49f832911bd289e1928327118507fe1e1841b070a0e240448ad7047207fa4cac995144e02cc4ee4a9d8b9e09da494c9dd125225fc6aa8a9c844f0d5c13682268e6719c48a9868c8a43360c7f344c38c161ccc26141f383e63882244c4890a4107ce28f8e07185607cc6964d999b3a3662227c44f1b5d37466ff8ed30a5a3b5a6e7c081010a04545634dcd98ee10447654dcb947212645354dc79bf614ac6fc4db98a5e14b47698ec91b6e10440c191810bf5246e11c891a9afb3c6c36c8d7c94fb0f0c34e843b0bee0fec9848a7d06b936be75f8df10a4e3b126cccebf1be214c475c45218a4236e429385291de1148670d8e210a4a3852244c5210911113e6d78d988897113c22580889b3b3674296852f1d6d31462988c50858f1a740ae82c70305370611980349b733bdc2988efa8bf714b42fd44899b72122470e45218a3e148c2908e129b7314b42978ef28c3f187c04a4db78c3a039404a4daf8a3e148c6f74d9d9bde14ac6f64d999be614b47604d97993e069469649d38166299a4a9c9531aaa274a6cac2bb0492230a6c1c00106ca02dc6854d558a020cd48b98f1d21dd352e30e85da9a27039471d4cb587620eb43144c359a2630d263bcc77031e063465a4c779ada064c63b4d139a26063c0c28dae9a27344c0c48d6c9997360c0c78ecc979b2f3466541ff83fe09da6a4c00107262fa23e9c6710cbe46ac17987d29a7f197c4b14d2b83d20222692c05100ae107a68dc66312b134367bf8fbc99ef17dc9974cefa09e1e5231bc5350db618da64bc9d1128235244ee4c91866a2812596cb2d16c5320e1dc92371b2931c61c3803497bf08ec10a827c96c317847d641a18342324a5a6c3c508312cae78f84f283332cac64b8d250332365a595cb2b190606346864b2b830e06146384b2396562d8459181a316992ece5a88fe69547194c551400781a2001a04dc09b19212b7e2728ade94df29bc5ef420789b6081a5a0cbb31e3d23e647c81dc874704c41d143bb87764d6a161c5550585211e4238b4096df01445b74461878211821afc56306bd0bee01d82fa99cf178c7a5410980720422020c4fb0081016e331805a80cf197c0334ca58c1245da11ec69d04792bd634e8af495d707145754adf8d3a2b7a5e9cd6d1b5e067476b4b3b9aaa339c6524b2b9676062c0cb8b2a96772f4c0c48b3a99cf06440ca8c7699cb10442eb4cdf83fe09d266ec04f1a351d0e3a1887287530ea493942f78c020bda65fca4f255a294a658c2e305c234fa629c0ef0e09313605b8fe6924745a42b74445888a243c4914a95989a3bdc62c83d31dc92a362ca8599150f3d7c8b64a7194e22a1c5468a9494fb0d94000827107c91c2e53e870a989b32c462683d118a532c61ea83d71dbd2a2e2e7827494fb2a2c53e4ca5997e38840c68d8a9837091c1258c1a992b086c6424b8599ee33bc15b8ce48b2f015c2cb8389170918563058679229e18522f2c5df0bca240a642c1df03ed31ce6398db7031606446894c739b3a34ac0ce8e20985b388c70483d7185930961948c0a98470ec43f040d3837e124a062c0d301892c0e6ec8d4b031a3292545c3d507a2308a38ec71d184911a62648468915734cc0c1471d99ba339c15b8cde8baf1c7458140d381a6175a381ca8b1156061c38148ab990a0614639485d839e217426c88aa8563136448e41cf90aa22c426e88a2839b073415881cf04ed31be20a9236973332545cc8187030a31ba64cc3ad08a12a2e6938c99033236623f4ccb115161fa48034db79b6a06146c54d77831e064c6354d4d882e09a42cd4c9d9a56069464e4d459bf2349c0cd8d989a7b0f0c1dc84f28953024c05c44358b9e12a202ec43500b90efe202802d077e41c266bcb510996335a699c4c509e534c668881791cb9346e0258d7a9a3339dc6e681911a8934462e485d107f5342e2e485d10805077e16b81df05a52ad63298651156933ee56d82d699db1b242494ce99a5e38040d48e2499c719d433b86731359337661282bd057238aa66bc161099236dc32b4cc5810e3312668c04f00963492664c08100fa12b2662c083095932c65458d1296b34a9c5e44b5596aa2d647374ca7810e44ca61acd2b1bfa066c6ce48f9a3aa23e210ac215186909862e485d304c1095e12982570bb5328e2e485d304bd26fe2e6908e825326fc0944c8da0ea4de2640c1c903e931a62ef8c658cba45fc9df42cda48a0b340b24c3b878a106a612ce2d1cd60aec6744c1d864e2332173cd4d1d0e0b9c72f4c0f864a2772606c2790bb2106a605c92b064a23aa01fc03f199e334415b8cd2980b302c6028cf305763912605cc0505720adc671459f8bc217942cf4c059c7233b415e8e88975700ac5d544af875a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a1430083750805048604a80df000607b420684c915ae0eec090423d98ee14b40e34121881a108c3798183230213d413f834b0da21df4998863b0b2a428c090826d03d615da090c4f50242119c3f8878f03d608f2136cdcb1da904866e581211bf508f653185f1134907ae2f28614824317ec6e6400381be02540fe80df03da0ef404a80030806180436840c5934a241c4888a051e322522001c40d09ea037c21e843703da04841de8423012a1a741f585db030605740f58ad906ae09b41ab832f06ca060c8c081510da24a143be9331246218ec32c8865244e166c2d5823d1b96449434984670fe21fbc78d8003122227745f189df13aa278430487b08007390c0628003072108f611e857b09a22424671840689a3134461e824d1c6115ee7458e6705ca357a268c24b048e30ca203c9030f52274c474423d934a179411e89c5138218245ed423d99c61ea4481898713864da449b41fda7061b420f9ccff1b0e3b8438d8eea83db037c04a91cf0d3a07b411c81fc838f063c0c98c74824305747d192a5016e1b4c11983a70306096c21e900f022634aa06fc09507862f5c06f817d02fe134407c826b01ca1044043817f02fa025409080b90056460411e81b50da24a140f841218dd61b4206fc1f3012a2f5c0ae81210786108c203841101be103c26784cd1722192411c8595045a17740e3827f0af637442348dcb0c2a15de19b89a488d338740c78d86838f08e42278bd7024209d40e384690afe15dc2bdc5010cae372c0cb81a91a5115de0e091251dfd101e0f9809502ba101c69b835103da0a242bd82a904720b540e3827c880f07cc04a815d080e15ec36891bf0a9507b61e184cf15ae13240f6440783e60d5c04a815d0786101c13585770d0f0e8421046578cae149c28f8dfc8caf3b442918dfa8aef02540ae81f306ae101c8e783c30d3a1324206836315ae08cc2ed86030da1101e0c1913704b507ce04a8bd702ba04842bb857f080e104406f8d8f172207cc30fc50109fe28e20f9ceff03e614b478044078786187c95384cf08420d2c11c83a1080e0e3a30fc095081a15dc0ae857b038a1a741a3834b0b264a142a593190b9e335c54382768b270254368458ba60a29b22bfc0e5095104b60968d288af72f5c6e7811504d6060a2bbc095078611a682186d088cf19e435c445d8cc2198c4ad43c997ae4e7448a83008723388c660835d831a3632164cde1056e370a001c52d1c22000c697409595b202520f1c23b067649da04ac09503c60b2458485f7261241bc20083bd07f605740b68291123633dc56b836d07561ffc1ae81df05fe2632164c095161202540f1906f1b321b2c3f585f726120ef41fd869d02da4a34148891b19ee2b5c2bb8a7d06ba0d5c137904d05920e4418642c99b060734295852d0e3d078e21d80948393078c16a40a3864e0ca44a04095814605fc0be81c901290a6e2f7845c836b0b548b686550792134a04ac1b52302129c04a823d868e007a0e6cd831d9214bc6fd40958d3a06d414d83c3094e106c92c84d308ce195424484f51b321b2c1ab823d065e0b5408a87eb039a01f46ce8c2501290a6e14d861e847b134c32082c90c3608f2164d35d0c523d7c54e41cd894e46046cc86cb0fd61fa44858a690e062e641e889528393028c0bf869d1b6e06d61e185f90fa9028e34e8daf039236640e681b5014641341a382c90722372c9828e1b031e36121c8cc79064e0cdc4c14227a0561a1c25382c6814736bc0e48489039a06d40e2815d08d213d46cc816105220d5c197839108b217742f9861b044e028c6e593051df9101e1008276814719e435c87ef0db2101c26f80a30c1a2652203ca0120be295a051c6a309be274405188ee872312ac19784890996057423484f502a21a7411482710472106c56b83890d0e195c14e83911b964c1470d8d85031a32e21c8c6bd0cf24dcc4ee41b58d961a740da834714da0b24186c335066e262a164c48909ea360c6dc8dc6836b0a4424484cb02ba11a40b081510d961a741ab8a6d0592173c2f9861b036a089e5468417071209dc1008ad6836b29b40e286870cae297c30d85f3091213d41978d550fea1c3c3f987b30c1e1af48b580bb094e09cc0d780cd044e390c4b38619036a00ec1bc83910e5d0b26197822d04e208e420d8ad706f60e2464b42278fe63fdc2ee85f314b24a542b741cd8392122427a8d991b5e05743658dcf0fd607341a88347061a089c11686290472089456b82c9181a09ec1bd838903f2162c4be430d844e08b43148239044a2b5c1648c0d04f60dec1c481f90b1624a2164c4a7017e4e6a113d1bf1516129c05f8217273507366d781c91b321b2c3f58489099613d40e6893f096a0a441ab832f184a089c11682710472106c56b838912f9089e49f8f0b1f3e289c2f788de839b36bc0e48d990d961fac0ae848909961a741488357065e073430d822d04e208e420d86bd15ae0e2449441cd865e122423481510c52173c2f9866d044e073413984170b31073620d8277039a164c32b4227891213d46cc87eb1aaa1fd438789290d7a02ec32781ae839336bc0ae81c90882111c56381eb828a3d8c17e8114839336bc1648447158e11041e1862102ba1a740898ab9011218746a58227039207ac2678ad7269a376a164c2c9078618848d4832f1b5e0544365869d061a) (ReplayFast.packedGroup 6 0x379c6ab81851b45038e32d924080ff038c03f832911cd038e4bb8947064e232a03fc921064627fa005ccbf000707f40ff800b000605fc0be84890d9601fc071877d1ed231ca03fc17d0c06095c6394003801607fc0fe800302fe29dc0be84890d9601fc1a581b501d2038c3be8f69072103a60be86990c06094c12b923b003d01fe0be84890d96113c942836f00fe038c3be8f69039a045401781f501d2076e6d98e1d030a361a0e6c36f010a020c2d881f71dfe03a62969125048e3712071c3e104d60326253868680ff05f424486cb016e41b43758bd704d60454043802f244e4464821400b83fe07f4001800b0912113c3659285030603d4064826d01d2038c13b807f049611148928efa81d3060c24486cb250a0e9c1bc905d10ca16c40e640c9830603d4244844f0d964a1406480e300fe076c0f940e381ea0d2c074821b022a1df42a59281225e1734071421b810a0bdc5eb41f3847a113c365928500fe0dbc1258903224a243448482d1120d076e291851f121e309c1258dd281c70e847ff84208193060c07a8489089e4a141d3837906ea1df482e8033022a21940a2900f0192148c28f82c9083903263be81831ed203d4300869901920d2c2db821a819308f408a8145089e4a141b7824b00fe44940f88e571d3e0adc462400b83fe12240fe86cb089e4a14001816d00160d44379825505a603247118ea51e02149c20e82b71ca903261a8834b0912473c34c84ab09121bcc0b682c7081e102c07183cb059607cc3d1841c801707fc0fe800b019241340ff8489068e06d40fe86cb250a000c1e484372526388c53b8bc08193122434c835709562cec2058bd920860fc2005c1ff091207f4001800b0192103c826816d09121b2c8e7928507920f2c3be80b703e646741c283eb14e210740ed890e81930d1c82682c6801705b424486cb239e024c34c83570956002c20582712086344a005ca7702520dbc199800b0192119c70e8d2d1bc6381c66d821107363562233c52d031a361a12bc54b1ed1038e07182570951095612a8c94880f04bc2034459879e290a203c13b1a39100e09b812b1aa10fee2688e47188a39d21f5cccf1b7a36fc68b845718a50f2607284a90dd60f221c8c3910777367c0cd8d2c872306242968db2870b38746968e0f1c0e11cc3ae436f9d0614b46eb4333993e14b465d42cb83e63892163ca77043507ce291852d03e50ac621d86d084ef3a1474085271ba909b662c8c550a4e30a211ecc2b0a5a315a113c4e1056223ca10dc1b5047a365a0fec6d1000607f428d848883fb10ec0fe41ff8006146a0fec0030a3618847f381cd94ee3c020dac6571ba103ae1d3840280bb017c8c6400380ba05f40bf85931e52000c1a8834701d6129c8c0801e81d7051494286eb0596446407c400380ba164c794928502fe05f4001835701d6129c965802b14fe06d47b4801e81d74f0c836400380ba164c0bf800306963ca4942922d0c8241b435884a70b9e1c9c03e8faf04ed025633c86b48103237419888ec80bb000c244809502c2132c264805d0da24a1499886010c760fec8918459083609bc2cd81cc80bb02543689285012a000c244815d02c2132402e83470da20d442658ad9208602042a582fd044e46fc54584a7058e163c03e4081a73a02e40408ac680bb000c24484cb00ba03ac0fe85fd26120fec0b6836f261a053c56741fd81d60174001848909961a742c986010b6e4a7a075c05d00061224264816102ba03ac2fe836d04721162075c3570006017424484c90996058404a86d10c0211641fd8271208d017604a80eb00b907b6331896480bb000c02e834b035e1224265816115b20254144828d15d24b2c8c081ed0bca07fc9d18acf0436372c0e681fd070a3534546866f22da2c740e9826d144a3194514426d884a1c2c0c78d7e8437179413f8489099613d430581cd03fa353433791550f6d07fe1a58489039a0a24265815d1b9e1ba40fe8417100507f620d838915ae08e4100827c83db15dc5038331134907362d3807c835f07346c1852b0a5a37e202ec09500ba03ae94286d081bf335413b40c598a230a202ec05d02da0d5c19780030912132c0ae815109ea366456c80950da203ac82180810a96044c2ee81eb018a01f42d381ff0176037c6e5918d0fe61fd43c9870f0e2214c40d740df83da092c06f41ed989e309c2978c54818b071424484cb208613240b0869d1206449406291790b4e07fc20b896719ae0b5433781d318ca2422062c4890996410c06241eb94c604864d28a670166277a040cd991b9e04541bc80830b6207dc0f581ed09a2048404041ed891213d4481912512120b4447d864f185907ae53189a514ce02cc47489ed21d61342090caa70a62306a06fc6191ba5031689280c4810318646ec407f9e56096c3758233201d01f63278e191c4614ac70f405d800602540c180df094e2b1c03e90e701020de403f85b10c9e017206fc003012a1b4424484cb208503163278e1e8007025406f80031e521b42001c0df012a000c20881fc8007000c1a880df012a07f40f68183000603a406f8095086e04840f580c5077a1a742fe82390bb507ae154811305aa086c04440c586960ef421b803304da13d413f815108462b641ba92a50806173c13e8201015607ac52e89071f7a1fbc78d86d9018a324478c833284db)) (q (ReplayFast.packedGroup 6 0xb668f5854e801f003c0b782d88c4b3da459642d9905a02f459642838e5e0a0c5b3400f801e13b427282d916f62d8c29e834b1812065c5ea457b90fe2fda16cc77d0efe1474000803d06ca174c32985630b9215a431f87a104be20b416c82d703ea2d5429e86c924362d8c7f68c090152141c40f42d9905a2d8c29e86c9068e302405481970a0e189450841098ca60b648e48108801f14742b185650ad205e4007920b14fe0d4490d8b631602030c022400f89da14f428e882d0d9e003c0eec4a703b9003e3d081790efa1dfc000803d048647dc007857b1fda02740268b7891d31d2c5a548e7843a0b5a42ec001007a030c7f64049800200f46008ae300923d9a2bdc77d0efe158c5f8857b1685073e0e7885d1fd6137c42948df8ed2015c029886310e609b4411430587a60c1446f48278ca60b5c89d83eb00020d945c58aef16d62acc9968d95173902c605881711569209628080a88eab158c2b28829104a1d5441348dd848e092c55548cb8ad2159c2798ad702f5221e25388f8825704c40958ae4826f04c409b8aec90ff0f4c562487ba4362562436d21d030a3da4436420b841608245c4486d962614c458c410996ae2b9c5908819021121960c4921c9007091c5bb452d980e14b460044e18ba215a42b384f31a66138456b47ff8c8e1944329863f09e6145c26a47d581862d0c0678aa88f9334cc0b883ea890f121c09147b18002481c90a8b2e8f47488c554421d80020d942e48569043a11f23d0c0c316a6035c5a14393872600022a7c001007a1b7c7f68fe116a62c842a78aa88e771cec98e820d16d104be5bf812e8ebb1d745a78b568eff00041cc839b17d51df657c91f48ebb04ec09c8b448e774c745c4412f96ae04bc582472f841a08245b2471f80ea01bc22847138926000a1c1c5c907051c1e03a80730b591be6027804b17f633442988d788ddb082c1078e288bf70e742fd447f865a278a1c1c47f07051bae20b8490870732d41c146d39b4206146a846a3a47e235a074c0e90d462e8c68f46bd9bba0b946e446b5810a021c18046a3831e06246834699a1da2932345c6c106ad0e4e1c9839b17c9100e1ce8706825b101c201812d1bc11a1e653926488f7096c23d825e8cdf33547bc81f68afb08942d8808506010b9e33b857c85c30b841738d5705ca3992170c2e705c60b8469d4659976e32c46a946578caa12422bec673139115de10682110412389a20ed10b0afa15da1d1c3a30839193e01a8ad122c5115e43688710b1d107622b841d025e330a30cc431073a1862203c139080d18661cc8ee28bf70e5c1cd8edc8bcb179466981351bdd179609c813119e916de39d8d1c8b5736442988da68b4b38dc67082b719d50aee15d8e8a8b27087c0f7458f873a3d9a2bec5270a4a37b215dccf50576391a145cec108e6358a06dc2310516036a03cc4f7084a01e22bdc87f10f63c9a2bbcebb0a6237ca2afc49921790dde338865b06ed148e23784751abd147e2ef892281b7181406d825e89c3014402b84208987115426144d195060bcc4d744cb82a22e4a264c65b271512e652180b3133d101620287db2049003695f800c8953196c34544a382824522238c65b13c10cb61968a6888cf3ad475984711ab51176100859a88b311c42378d7a86170c2c97042dfa5d60b7c3d8444fa022160a222c4b91d1d0b1e6c8819d1a3d07f616381fd1bfd10de12a8d930352341220ec3a308ae336201cc03920ee221a164c0370422092c16443eb80020d9472e42c5990a0b140fb43e1807200dc60843c988ba24921ddc21d03dd0e86329929105b50e4612984df070b28dc24c8a6884a7094c507437993c212644ea421b843635121b7c9d109be278a199cb21033e2b3218dc955093225820f9c1f31b3637ec0cd8d28862721bc5e48cfa85f3350411891cc8593035c16484251e4d037e66a8573273e037a169c5a50b4602220bfc17f05a637ea17bc3a720ad0b4e0bf8d9b033e326a165c24b0dda16fa135c0f104d50b2606b82110fb1037e10980de858f07f41dd42b59b6a362c0cd8bd284ef3b4c6c3819b1b6509b644484df109d071e0e3831a84d70ae458840db87de036c1f3425784ae062480042579b62064c64541fd83fa2d7468a81971a1109560ce81a31a41094e24c8a1a8437086c0c481851ad1086e6d5818f1a1d07f60c481851add07ce8508afe82ff05fc6d68187196505fe0c48193190d002e2418c628007002c0018b6d02fe18fc2e486b11272146c5df8c030a4227648a5832714a105fe001800b1272146c6018b5f0a5a2ff2005cb510007000c0f9800b1f56000c0bf8a4f00160f64338869315b21b2c942815114762934517872d14921154796855f0cba07342de87f1062640ec42087a10f920ad44ac417f801605fc56c893882ff002c7d5800b15b205fc00181fd0016086c0b686d115b23d647f3423d996e35bc0c68dfe843705fc001823d04363b046f98cf904a63aec51784ab1ac6026c239840f1d69094e09c80d5073a01140db91b30e261c5437e877f0dee128c6b182f9209a3a3a11ed0bb0015086e0058ad90436000c8a58a510652256210dc18300162b6462641ff83d215f20fecefb149e294c528845920c628ba0f9ca530a1228ba0e6c65d0c163cb481d87f305de1e4c8b88356836b31dc64e932082ff002c56c851a81d3) (ReplayFast.packedGroup 6 0x174c329863f02e2135404380970705021e329863f0ca2013c323817109aa018400785c9010e02c631483ef0d9613ca043c5d30b92097402785d1010e48041f780c8810f174c2e4825d009e191c00783470d861b4427881dc80c3013c00784d70ac615942d3810d16da021c36586530ad2158c2e985c904be267416d85650b4e183c000803d00c2209c90d873b00fe1b1c1ab882501520cbc5af8b9717e607043aa81370732478a043c04f001e191c32885d30ca6158c2b4863f02e21354043899d012f00947d184f2810f15942b185a70d96194c16d804f021a018490d86530c7e1944027864702e2135400784f312b202c49bf91e880c3158c2b282cf074a47ca027c04f06aa013c030829506962d8c5ea841103262b8a030c04f06aa013c00786530ac6159404b80252522482c03082d5010e05bc312408780020d94501808716c62f0c5fb8bad16ee2c0456280c3026e083c1e9824d00121f6204bc04f001e00041b2806116f6025c0bc816f1a6203cc88f92910226218414984f3013e00041b28513082e124c1d940f380020d94007804f16da018404b8d3102de05e45bd80f31656124a079c26116c6194c16a8bc310da01fa04bcb7b093a021e1a58171010e43743288653020a0d0c2eb403997862d8c5d68b7716022cf40618137041e00e2043c0870e7221945b140878ca62c3416b887a80c30d44027401d829a0072027c00f00c2013c0bc816f09e213ac0ba8097010e104404f80f30bad021e5b680250c8e19442b1856902121b1409581f103ea021c0418111013e146c20b83ec8257194c16a8624821300048f88b9b178623741a38bd517ee2b141828b3c812f0394027c06102ea0184007800106ca17442e4816f009e0fa424992051a6232d427993410da1013e03081790faa174c2e4825f02de2db400784d70ac615a40958097081a0e4c097875d0212183c02781f50222104404f404f800200f45cd873b17862374793804f17d104be26b800f00c205e45b6816f0256025c20683930faa000401e91f1174a2d8c5cd8b9f17862374097860f050e3c9c39481391fc22ccc2df8abc825f10345d2839302de05e400786d10d8204bc1e5814b0fb20522097c16f001e1ffa04bc5c90c5204242e486290ba6097c8f8814517362f0c5cf88dd0da21b0410e8097025e03cc5e2421d8aca0134404880f100e28c4405412b8ac615942d386210ba617240bc825f0ad2158c4ce85650b4e05bc26b865302561d7416a873b012e01341ab86c7065e02a43e1875513ba201c9a588b2825715942b185c90ba605e412f8569133a05bc16783a5174a04ac04b814b817a04ba095c5690ac626741338282812f1dfc3ea8001007a1b7c2a78fe117721e8c9aa87b080c3003c32985630ad2025c10e802500c2052c0bb90970e420d4c0f88bc317360b5c90d88dd1189018610e86cb001e025c10e90dd00c200942b48563212e07c42fa84f123aa15942d383811a92221c5b18b9b178604ac46e8b7714f20bea10ec097001e172410e8b6d079232d413143c98ba617240bb825f029606cc24b84f509ae194c2b185650b4e0e0c16d8b9b178601fc46e85350da20d4c3cd84af24361e4c1f588cf118616d446643838ca6158c2b488e703e9087604b800f043a0e0c2e483c90c5200041b283ff11ea232a1ffc17119c9087604b83c9001e042410e800f012e1b44084814d095e0ffc24ec7c902f50ffe04b800f07fe174c2e4825d012e003c86e80b1110d087610e8ca3015e05c486e8ab487ff0eb489443c9801e025c078c3b1212e16b204bc4f5001e174c32985630b9215a45b6809702d605dc12f80f106a60b5c0fa921b12b203945cd8bc3069a30045808b77167a25845ea849d048e1d2a078c5d30b92097c0d984d70ca6158c2b2856906a60b5c0fa921b12b203c45e1834d07fe108c29b87970f2a1b6478483c90d8e02a47de89dd183a25fa1e4c5630792258a1ffc95900020d942e885c90c520ffc36884f323220c6c60040f18ad2174c2e4825f0ac6194c16b81f52436043441389630146231204bc0010ca6158c2b285690efa025c01280f105ae07d490d873b0d96169c5b180c318022c041cd8819160d03c604b802509d613c400786470ca21b141a380f10a3613845b786ea89c3174c13c40f18ba60ccc0bd40e58ac6159484e4097801e00041b28097021203940b888f509c103962e480f1001e025c084862902f60fbc07284f30d16129c05c80290bae2d04092468b801e025c08485c901e218a432982d70ac63dcc16e84112741042634586d0812f003c2e980970f9210441a38278812f03c43be817b068e042420683ef07262e94372821d2396090c15991f7082247b404b8b4715ce23a459046e58ba6172412e8333894e09e204bc77d000200f406186df06661bf457880971651042600780f102f60d1c2e986530b9218a4368810905b608747d180af09e62ad48c8918e8213003c2e480f10c521b440bd83470ba604240588f5504e90426323933909e503c63be800f0ca604343bf87a10f9221fc16b91dd24361cec08489590e5e487407888190dc921fe2b285630b4e003c5b686c7068e04343be86530ad223b415982db133a32fc1218bb90e5e21fc39c48ed8aca158c35a82ce90ff1d2c4328b2086670ccc0c4819315951cbe8f38ae6801f15442a681bf001d))) (q (q (ReplayFast.packedGroup 6 0x22e045808d0346065c0d58c7c811b022c12b8d9f033e327a045c08b011a06846c9408d8316065463f408b84ae37fa03cc4d900f1021e28184c280cf08ec22740618a3a089a027cd251699012607e883a808b062c12a4043854a1d2201ec5f9154500e633882e6804b196c69f401389ba3dfc3db862b076e18cc79784ba80233204618400f8d3e0c7a004d0a906bd001e3258596800b17bc1cf4001800e01d40388011096200242e4863f0d62001c024800900220014000836511be1d0c68581691f75001e00489f30012001c009800f16a20044002852122960d545cd8bc30706200a009c00916a2001c008800500020d94395400f801227cc003800916a20044002800106ca194c2b185691fce14846888d0b133a4d0c41a921b12b2258c26d8956800f004400380f1001d001e0098009180e00245fc80050002158c2b285a70c1e001c0b38173166e2afc047803917de0f4c06892550dea1dc4012403980122ef42b285630b4e183c14a8fdd172a081406782ca800f00245fc80010ac617242b28afb026a00e455f810d24162fbc5ca83d3000e2854087820d0a963c1450e403980122bec2b285630b4e00140b48b37177a482c5ca8353069a1b1c5d38bcf01520cdc135402580020e6c2194013801200041b2811d004900460df8005800a1c1c5b180050e0e014c58f8051031a2b8a002c011001200041b28005002634441d692050072425c98f8b6280730024009800106ca001468883ad07960044000909709624c7c0a18b01163e064438d8c0923aa2fa2009c013000a004400484930bea425c98f8b6300722fdc64c8f230d963f9a01cc00107a214bc5094013801200140089097263e301a002c00500120044000803d0ac617242b28c0716c63004061852d073604e4524887116a228ec01c8a511fce148426e914b00863d9c009850508d62fa42098c088087158c2b4820503ae07c45bb4039801227ca002c00900020d942b185650b4e04740868009002200140728bb2800b004400491d114261dfc2b285630ace2d6c5fc8bef018604e4072800524ba0e947d7846b04460b3c5c1820b08ad0016004800116b62fe409c8be7000a127c3bd875b249d00160088a4f00122944000856314920d9c5ad8bf902722f9c00283d3157e197441180431f763fd451d4011808a00e400880570ba201442a0842080931c1c0074045a69e00e636680390aaa00e4416804523aa210c5b18c0903222c7a022d1f30a8600e6367851d0002191c32885630aca169c01c804f0a8a0114046840f08d6123c09e843f16c6300410280c3073604e40244045809e1514012800900020d942e4916f0aca158c2d38044809f00942b285630b4e002428e800106ca3444907804f06f62d8c5fb80c307a2287450a8a171432213450d865b0ce618242c387af0f661e7c3eb8f951c664baa027c0250aca158c2d3851d00020d949078b6317ee2fa406183d106b20dac3a6876b0c3100e62b285630b4e1474000877d004a2d8c60080390a8a30240278be9008a0d6423783cb0ead013e207819515c5011660485d10ca200242668c010c8e122c5f4846f141e28b426e8a36807315942b185a7001200945808b630186147400083651a2215745fb84f507a2287450a8a1b143214440338044804b15942b185a7001f301c004c00900e201d400784b100120046383805700a61da458d88628013191c32886530ac6159431f800f009e002401c817902de05d426a8011004a13c4948920b18122d8c030835107d20b543628f69091e24e2030cc0900c214a45fb4061800215ec5094011809e191c01c800f002200240bc80608023189c0084039801205d401c80250012013c007808709e205e40b78b6d012e0fa4365808b0002158c5268a13120221c45248b9b16c6300414083690272217204bc7d500020d942b185c90ad2483c084812b08fa3d7c102909723d21d7416c408ba4422d8a043c0e5007300240ba80390012013c0078001007a0d9432386510ba6194c2b185c90ad2159c31f87d502de097c26a806107d2021c04b91f108fa07d47af875d040a04442798035013e0f2c045840f1a922df436f8c090dc63f8438a80a716c606dc2938abc812f174c2e4825f16c62e6c5e188dd24422402043c039021a0186329863f0ca2013c323800902de135400783eb09e500e60bc800980720d5400440398012194c01c802502ee01841c18b9b05b62f0c46e835324362312030c0e500730024027800f0c8e19442e986530b9218fc01c825f00c20e0c5cd82db178623746048b6d02d601fc26a8353243613ec46440618ba6172401c825f0012013c00786530ac615942b485a7133a0b6c086835307d6209c5b6807f0d8e02a42808afd172e2dd45d48ac100c2365201cc1770013013c00780090072025c012929107420d4490d89590d8a021a04bc00f009e0024323907f05221b42043c825181101860008bf307a62b0201cc5d1052a2ebc1114011a0fe1b42004c5d30b92018401c825f0faa0e0c5b18b9b178623745bb8b01158a29e410680090262004461f403980c2013c00786470ca2174c329863f00720e0c01281711f461354279403980c218fc0438653009e003c32386510b9205c426a80b12436174c2e4825d0ca60b5c0008365242e2e6c5e18b770072091c3fe408780c2013c00786470ca2) (ReplayFast.packedGroup 6 0x15c02880530331050e1e184cd02d60d8209ac3d3026a116c0a1872121c104d6870872108c63e6c34292f9026a106410083c4826b4384310864d21c23e6c96f8bd7077217f4210826f02690f4e87083b11f36086434292f9094a10fc04480bf083d03963ed80e4879345cc9448960878f10e420240a981521dcc2d943b385961f9a1d6c05100ae3494862871e874b22e427b89f4874302f40c0439f91820c9c49d439b846206821ccc33b0b06409a0fdc4f90f121fcc0fd84ba87271a6c19f887504620a240f88c8d04b9068e095855c833b068c0ce8d5687072b0c5ff872487030564865874512210dde108861286e714ac10d41859ac606146f9414982921214844436b8b8246921b3c3b7010d0d7e437816721690d6e1cb8f4886b30fbc1ac912885f3096c4df82f886b3102c0cf84a686870894558431f9d3e0ae467f43158a623a7a184c5290a4e3a6217ac2af02b640b2166c67d05e90a5629d8294836b1fa40da831505990c162798fe70fd10bee1798d5085db0bac344847685cf046c143414982923f9216fc2df128a0ca419288e485bf27e448e832312e10ace14a855c8557014c805429982920492072c42105321062021c0e514a60aac4ac804313b20acc52889a1066e0f8c5278a4905e623f458742b39342039452982ab12b2010c4ec823b10e60cec7e08f151476141c15983291202428c5098013007a2932159c0e514a628ec28382ab1a361cb492040e5808627643628a510d8e039452642ab808642ec4ec4043860632fc0218a2f05be0b9c48082b312b21b145288683067e4e1483c90a32322292427a8a13210e28ea021c2e712022684527867706620a9415989590d2e11ac08d8ced0d8a010c52880490b86196c19f887d1ad607e41768d710e6a3d843e3846d1acd010e3628a511342293c17389010cee0cc415282b312b221cc17d80430f96054451d851705564bf41b083cd09ae114c3738a4885f7268417389010e821cdc7dc81f910f90b9e52789a10e5a08ac3628a510cb6482216fc2b312b205440ac884714750ace15982a10e5a0b7c52886c50d96294c5278a4d066a197c9b491c112021fcc3f786031fee3c6c6098a4911fa45842b78229056e0c2216fc2b30e5a45443ee8f0905ce294c19a82de85cf1cb48a887dd1e661f8c39b82b30dc20cfc8c88a2f10fa07e47dc89a085670a84159872d147605641738a511a360c94822833113410b9e18186c5197d0b7e7ce8a4b26f6205c51740e5a18e293c32d89a10e5a28bc0728a3b0a0a3fd450981c105be2402072ca4f067a145c7ea907509ae039452542df949e2684517811b1476115419e909b05ce0ca416f42e78cb61a443538b0b0fc620ac16fd32312b104663048978815b283c4c78a1b015a035e3658a18815b02b424c82de815b19ec05680d7142613f43db87f10eee28546098a811421035e2779285142902b6305867b0f52177c63482d1277e13f43eb87cf0f261dbc38886130732035c10684310eda1d44056836b02320d6c1ac847885bf1b3450942d983f209fc2a342cf8a020cd4192834910021f743f78f168083136c02042cb9f321b6c3bc91db21a214d2163cccb1c2d08de11b8dc083fb196c81b408d842e09d2022c1fd011a0112162c3c5234200d214ac6cf02550a2e19a90408147028c47083251189052e4c780b313a104ae36484e509de04ac522812b09ca052c520428386763eac82a823f02b6057c6388aa08297052c09584e509ae16441b9899e829704ac2728a46825713bc27684d70256052c14189e3143a0cd4283933302b20edc319876485070a0c28380131efe277c531833521dd052e09584ed09de135c0a58a1d076e141c5328a691e5a1fbc7cb90e4829704ac27684d70296286450d850706ed04ae2778a6d025614f427284ed0a3a135c0988a1f13ca299c4458a6b02b22e4c22991031472033c8c38a60825713bc276851d02550a1e33b90de8257135c0954283943227440ac80c88297141c0098f7f21d104ae5368a1f14ce222c535813120261f8c3ee878f1f423f3451c80cf14c21a1409581c5054e052c569845309950a0625c89d684d70bbc29f426788ce148c14542638cc2295a000c0010cdd036e00080da84c3000425140df8002037a12bc0010589078600081e084ab00047f942358002352a116c0012491089e0008c8284470004637421d800224ba105c001111908260008b86823f000408f420580020f920f8c001273d0776000873c83af000459341c180023ce20dbc00126510686000822c833f0004945419380023d5a0c5c0012519052e00088668203000408041498002451a09ec0010e9d04de00083e681ef000407b41358002176a098c65b14d504260168033078e16a2058c0b1021104be1e18418825726ac53590af12c9047619b91a2821f064c6a7410d954a240a007c5f9046a003a084ca850a0a2a4a082c9c7153d03ce85e846f0151033e32d938b0fc61e3c3f287930bc242f45188ca525ee4bac02682090852033a078c5070025039632d938b0fc61e3c348860905be28c2054c6730151033e09d858e8193141c5b040c38baa4a8a005c00b18b902c62838a74815318242c340a7814e4b1c0ca819118e9029e83e8e1c813f06a40cb8d26812f0b1c0c581911a0d01160fe8045086e2d74684408f979a336a046c197086d)) (q (ReplayFast.packedGroup 6 0xbcc47e439989fa126c87e8fbc872b1a848518fe6871b15841c1c5e10b22290c35287e30f1e010c24d8a2c81c7182c3068a41147e4cd495880e314850df62878135871a04d21bbc39d1dcd0dd629e85510aa615340d1413d80de04f21b8c4930911006e00d83988347006c0d1429580360a52159c01b056508de00d8236858b006c162412b803604aa141c01b0505003e00d800e8213006c084436d803630ea1aec01b0e250c5600d864e85a7006c169431380360c4a001c01b00050c4600d844a8613006c95b4305803633ea10ec01b04390bee00d83cc85a3006c57942098036082201ec01b00790ac600d8aae8557006c59241d78036075a151c01b06d90a4e00d83f6850b006c57a426f80362baa136c01b0891073e00d8ade836f006c26741b580362b720ccc01b0f49055e00d8ada81c3006c070415580362b62065c01b15ad031e00d8ad48113006c568407980362b2203ac01b052501ce00d8aba80e3006c1e2406f80362ada02fc01b1ec500d600d803480af006c044405580aa2b8435e40558b6e3482029c309062a3a6a023c0471da614c476640478a4e171a013c7590f7d008e8c5923880430644649401b804e008c2f0801b0846011c01080550cf6014602f87b68047008c00d84431101009e44486cd004500860238507008e142427a8023037e008402880531126139459d86cd00f1008e01080470036108c02183d30046015433d84fd10d6221422a802709ae1d0c3658881250a0b4443b40558042218a013ccef0a65008e0108863008e19ec01184f50042010c1e9801b0846009c02a826d0e3e14cc3ca8f090d720cbc0ab4055808e1acc01382b10035009e00d8023008e1acc27a806f00ae0154013807300ea1b2c2758c1308a205541ba85b126564a942cc88110fe63fdc0638961116a23c440640238042010c1e9807100360a14023805100a614040538d8719760d340d28ed28043006c0cc805700a6008485c848c8043011c359801b0846015427a8021036606fc01181b5036e032c24b851304de3edc0e782ab0a6e1e547848fbd114a16ec42b40cb8a26015402386b3004206fc02b80530e32032c15181b7036a008c0d984f50036108c7db81cf055614dc3ca8f0910210aae45188551a1a22ba0dbc021037e008c45881b5036613d400d8423036e1fd436d85370a263edc0e742a3920a09ba0dbc8b1008e46ac41f41b5804206fc0da8023803601bc03a81b68043143c01080230e7e4172011c50f004606d62ba80468047006c21d80218a1e006c204871f05460084011851302ca1a7c36581cf1a6601c4037805100a601cc03a81b504690a8e00d81990a26011c359807100ae014c03a84b10e320a8c7db905d0da10a8e00d805100a61c7c3658304836f1cfc365905d08a106662aa85450555055600d92890a96187438f407989ae006c21c888900f21ee443140479122015c02a80230042014402980470d921b1c1d688830d82059400f835504f5011e1a0804680f31374427405982360bea023c059141a06da00dc01b1a4a015c02880530332055444080470d82293c15188a90a32106c44e83b910b6109403c81b307050a8e02b80511105011e448801b008e0554692888100ae01443b084f505460c4436a918c86230c4426b85c486231fbc36c80270942417c03b887710362124969832710090a8e35085c51f8213ca0ccc047003634940aa86a10da2196c27a805700a2145c28c841b0772073c0cc938b0fce1b6c151885511463fe444a42a38d020a8c42b855f141d0a8e2128ca5276222620ccc859114e3fe444d415780aa01449b24155808e006c36386a100ae01442e28d3d0835011e44288890d96011a065c05700a6192c32b40478d8a011a063c3e51121011e00d80471a4a220427a88911e5a1fcc439879322ea213a023c02700ea41741dc86ae8037006c02386cd0d9e22da023cd250a1e01cc063858506e201d430785af003613d47de87f30f261ecc2a485430a7a14743e0804725ee16cc2f185df0196227c942889681970e540298155019610c43b5875309c60d74711404780ae0154028804682ab01440298c7b08e632f200dcd25018e0dc427a8fbd0fe61e4c02b805500a2006c2f092f7008f09fc5b9401b9a4a031c1b884f51f7a006c27a850d0a1e226c4498fb71efe214200dcd25018e0dc4306801b0622143436788a680373494286801b076a3f7a00dcd25018e0dc427a8fbd0fde3e5c3f886930a92147402b80510f06216c20d865b0bb2214c3fc804700a2014c22a91a502a206640ab815902aa1c0c1be842f0eda2114869801b05461f3440a43718d922242063c6cf1a4a13d402b805110f21a0406388bd0a1a143c3b088ad1142217c7fc86cd117d031e06386cd1111031e69283710ce2031a1b8c4f500ae0144531850d0ec222a4009885a818f34942a4853d0a3a13d4038806f00ae0154011802700a2014c03980750cb60f9c64487270ec216642d8841b07d217643f987f125ae1e4c3c783710cd62b1c47b8af709521a342fd9137080e220402880c7008e182c38883770ff63fb4385912687cf13d402b80510a1a143c3b083e90fe21fbc3c78f9707ce20744108fcd10290fa679690ef066e20f21f3c65b0d1a42bc24a8839002620ca1f2c849016620da1e9c8850932218a137cf9b0a3507362ef81cc8333) (ReplayFast.packedGroup 6 0x56479d8041061e3e6431887e70f150e5e0ac84fb21e60e5679d87dd1f4201021c0cdfb1a4211cc6fb437d871a23821bbc0ef16e10da63768e9684b702dc12d431d86620e0215fc65f057d019e2fb806685e30e5c1bb423384662f4209ac135230d08261a08bde80df01bc10442ab915605ea12ec2ab0d420974194832511a90b9649a832911b10aae46d898b064624ea14bc2ab007909761cf893084b7181403780eb20a507ee32c81fa848316943c2419d833a358c6d4819b1d5906760ce8da30352341a11bc1a9035631aa03ac0b704b62e3c30883a700e908a688486d083f739a432c8d6d05ca3a4a0f0c091077d04060808164823f047c0e2863b042e40cc2438e73005e498a0ecc60f17ad04ae307812a82973ab46ab81a7195504e61de869d20de4a9411b81e0803717f400d40a5827215ac05590a3014904e64b2813913560a7c259803d14da243419487a705e629aa09cc1c1014b029450f40e78a0a109a052c22912ca19942b584b303f629b426e80a514c2039c445938b0fca1e4c2da80cf14d5039e0738a6c814b12cc2b581fb14da029451c80e78cca3e4a052c4b30ad607ec536888b111e19940a580a514a613749c587dd1f423f14229850f0481029626e82f1076e199421280e727163c142dd9087203e0da43f281d90f2e1ef43b385370b66339c3c881390149052e0a584b30ad607ec53684dd05e224342ef866509ea09744f2824108a61954265902c84bb13741db83250d5a1f747d084f502b21304229824186fa461a114c96514ce01e41208a6d09ba0bc44868229064a27942b6929884531374178890d052e17e42f486650d5a1f943ee8ff71e663e540e9929904ba279411482a1219109062b584b303f700f418f80aa81af010c27d84ff145900f636683d90482010c01e80d700f202be30580af084a0edc6b981fa8483094c1ec803d01ae01e436583b70a3a02bc27c8a630ce23eac4d28151066e1d9206bc0d720b908ce32f865d12b5009e013917481e709040af831c818f031c36289e2818f1b2406380f30ac227a2079c6c709be031c07984250ac20cfc4f79093194a1f9c4ee86db20ea13d41bc853281e7031c2b089ec818f278436386c9067e010c24c909309be1f943f387b30db6031c299842513bd031e27a83a501e641d44ee40af89b2010a016c233259100a60168029015e031a1b2d28900f10c7e05086030439077625f83b700f1052e27d804281430284301839b0705028636281dd13ca064c0a5860304a6136421283b70bc60a2486780a107b61d8c7d090ca81ef03dc080817a83bb0c7c4f083650d9a0e0c0ee804286cb428c0a5831f09d62f1c333825314ae02b44f08501084a177c19a805c863f0e545e3866706ca0c7a056cf2301590d960a5839504a60e643f98ff70f2645648ba8365254a01e21ccc5011e590e561c1839504a619740a585df0c162ce427c87f30f563fdc3c983650ade45d40e9807909e2188a1cac3830296182c1298b390fe60e5418fc31f13b50e560a5860b1ac201e41ca8252863f02cc4d1414b8296094e366804283fb0c7c760405380a637846ef85251bc5052e365814b0c06298c1c182ab178e13ac9a486c513be19044af8a67066a0a8433885010d721fbc78d936d045206820a5c4fb14c6052c26b84f100f20edc0fe89df07b219c44d283370f3a1d943f881510f1e11342f841fd829613c403c87c517b9052e3628a670296277c0eec7c50327428c03c414ba0da035e321905480f301e406b8a0e80f301e42b08a1e81af01e450f86c500f2287c50d8a1d001e178433a846b067e1b24021825303fa135c7ea8fe680f3286c03c90bb029501e650d894f0cbe003c4c782f3066e14fa002c3350009003e06b8a190d9e286c1cc8a1f0296010c03c8a17143a286c0ee8399143e14047de87ef0db2196c3398a1903260e0c7f38f13217e054400788ee8327196c50c845f075a064c47743ad9e3242fc871894e87331b1c50c41dd8086286c50c8a0f03ba196c03c8399142d01e650c8079076a1b1c50f894f14360a443658a1d059e274411d833b131e09d414f82f3066e46ac0fc87f10e6e3052070c1b901c101e650c80790d96287203cca1b00f2274436383ad143d01e60e283c50d0a20c450a8a1b00f207763638a1e80f31a140e282a703ba0e0c03c85e70ce2141c7b2832f10821ae21e2c6c7143e0f145078a1b07a619244c780b313a20f8c2f792da87c702cc4e883370a1219d432d90e321210f4e4c781c5106228542f38a0f0d8e287c2848a1b0cea02cc86d89d10fe20a9c3ac43cd8fee35aa1e2ca0f0706286c32d86c7143e24641dac6cf00850eb6059898e872b10946b9438d91ae02cc4844383933e0eb41408a470706291401e89d70d8e164452085e1245223fc1ca838c875b0a043648a4687071b145238281807a0a021afc6cf06e9062e1a9834d06bd038e39b870c807b00f482a90bb12ae267c52383d90d8e1b245228a431482431c51680fd079e0e0c676811b072a357c19488fe807b415414e8fab067642ec4cf823b0d3e19f419b80e311fe0a2417c816904ea0d5c01e81f905de290460a8fe31ef9038e85d8957133e415419b83ad148a198c33e8fab02b6057c19d823f04761a7c19485ef209649046b280e309ea4ac452080710316156a1d6c9570d960f8c5218a41147a)))) (q (q (q (ReplayFast.packedGroup 6 0xc944634323880e0ebc19183c887af13d41f18938850f030414343a1962a09d2030c06108860e821e8c6b707ae0f4460b447f89f218da23ec385008511de14780bf0d750f4e0b383d2888711dc2214479819641a223bc06109ba245a23ad003070511be0b183b683ab07541ff446d881210da235c62d213d0b663d987930b120b6497b446786be02820c6cdbb1a6a0634650440986520c8c20444038d92293a178c40305e23bd2231cdd51a8e063c73d445b9bce347c35f81a91be5116626f84db1321115e26d838285471004151445188a2361422c8d8a88a3114477d84751dd1114622c8eee87cb0f944b98325065227ec0e0891e889f36045568d748733109403c41a789b60e62010c1a700410ec693c8382830b0ec40a680568187317c2988c60812f025c0c28da8805700ac01780c2873f14348174027804e0e7a058c02701610e9e01383a6878b009c1e242ab804e0aaa12ec02704b90b7e01382de889b009c23f4105804e0412186c0270619112e01384d0865b009c1964385804e0e121b7c02706dd0e46013839080c3009c0304449804e162a03fc02700fd110e01388f2875b009c1d6443f804e167a21bc027181510ce01388ba885f009c3f54429804e3f9a213c0272295107e01388288837009c4c54413804e26e2206c027135d102e013892a8813009c5044407804e27c2202c02712950ffe0138a6c87f3009c4de43f7804e25da1f7c027139d0fae01389fe87d3009c4e543e7804e2a121f2c02715250f6601389808793009c4b543bd804e23421dbc02709e50ece0138998875f009c48943a1804e24821cdc0270c0d0e3e0138a6886d7009c4d44359804e29921a1c027146d08a60138962844f009c4f14217804e19b2101c2af006905066698cf50a6233ca092cde70a623aa2045c1251646022c02280bd02f605f404880d9028202e4118828904ea0d5c10b918f206600bc07f813504050506013835f07de0ee41fc822708320d5c0a0834304510496591808b008a41d405e817b02fa024406c92510d9204940918031010a0d641c79023017249448c7935686cb085c93240e7804e183c36840638d92010a012c06312ca0094341907900c6259428c8025804e258c3488961126619dc4a0806312ca00944aa811b01ce0e0c364804309260c6c27f851706c3361c18fc4ab225a0d82031c96100c624ca165c3e51709092e26d84ff0cb619d424c83b32715092633a84990595091e124824b1872091c617424b849a092c71742499c8239c41248c42863b05d40b384d2861f16ac6d240a5814a25ea17fc4ff09f629ca154c4ff1de502be0578d1d191e06946ee40278d9a009a104c72707120822150c69501cd01ae1d5806a83bb05640ee42978a0e0e0a003c0070b29072601581c905fa051c182428788c200d2127c33b049d0a0614f865f0d2a19dc08d8455050e1cd47cb836b0f8d09b61de83a084a7353c6ee81911d29072602b82fd0391080635486ab0c5e18c42dc8557061d039e152833101cd068e4008735050d039e22a8f3701ce11543c341218376181405b826d005a0c22011c5e10045043e1d883af034502be598818d021d02b679e85a10b3a0bf416e40a1804e1b4202ec16b16b1014630781a2807b080401a4027852e009c01e805d0ce20284028860120ba1b2c27892ad0cce140405687b7015e02cc19a89a30f562f848a640af92821fc43c787f31fee276c47886a2815b1acc090405180f20a5c02e86b3007a0144365812081570cdc31a4051807a017414b92ad0bc6109401e805d0ce214040284027852e017401e92ad0d96009c055803d21660172055c03d00ba0d9433880af0a020172013c36500ba071401e8671015613ac60986b10b9a1774056825309ea13f40db84cd0552117c01389ea84a719c4057c8690f6d02b602e86cb0d66048401e40ab8d96277c1b2805d050202bc02ec31f015a1b141ec80ab063e1b1448683d900ba1b141298c13250a135c05689e512ca0e0c11582a106460edc1cd41ad9206029448f40ad863e1b34362805d07b2010c056838309d627944d592b31e46124c6e5835d147201241a690a6815b2794486831d135501763628a1f00ba41743338a5a80bb1b1402e9289143d017618f856b07b202aa01ec6c514d60c7c484805d052e0a2c3658a63015a4ad47be87f50e1e1fbc78d803d09d61b1436684e71e5225840a8835d22e606cc4f781ad1311017601e8297051602b43658a63256a3df43f987930d9a017452740ada67600f202ec4eb22ea02b201ec2ff00ba00f414542ff8d8a1b34527803d05fd0176362803d0d9a293c02e82ff94162a4418f892d05fe28a418e89cc85ff1b142789289250a029454d405d807a0174140831f0d96298c3668a4f09f2463448487ef1e3627841e4807880bb1b2c53186cd149e178c212828109f201720e4c2a903910bf617f82fd00ad0be6208840f091904ee1108bb0823f050408f4133827604cc67e425f8462097c2e582f887cb392471e82bd1d190f6e1ed8ec487c7058c14943db9a060ae475143d382de000a1dfc3bf12e50f164b889b905e62a3a1dfc9bb05e62a421dec559017a060a005cc5d0906316c0c8800a876b05143c643ad9532288c97f8a2a874f0e7c1d2c4dd07050e7e23f8a6c808f011c6fd910d1bfd0e6e7e1874521910e66115832709f6) (ReplayFast.packedGroup 6 0x2e02010c02118da065469040cf87e608f2064c559064241ea050d0bb01420b2c10e40a183820bd405080c9019e4e540b181550526135c27a84a10fce1b6c03c804300d61094299933d1b95033e0e080a1096a0bd403580c90762033c510847500d626ec18387e2819f3eac0a881c1014212d417a80c907620f7c221851d00d6400c26e8f9317261f943ee84530ece3e841ee8f31019e13d4530813514710f7e03583ad09421f943f187dd0ece1e3c7d084bd07be2e4c1ee8f311742114c27a83d7019e04d454b43dfa15e266a1d8c06b14d5032605084b50bc2070430583df01920cbc7df8f1102a20cdc4cb89b70a0e137436e40c986763efc788815107620322043c45525ba021a064d37d019226da1efc33b07be47043f8873701420bd491a906b053a10ec14489a31e8a0bcc60c43df865e3efc1c180a10a0e004c22140a1871e0f7c050939505ea197c22082f505e60daa220c4410a7e0cdc20943df80d60ffa17ac22912c202849ca844305ea111c197906b01e606fc144843b0a8e0d5c1ef800717d9111e25a806b08ea1f7478491c112c9110e0e080788883182c283873287630ec41c743f38d1e365a1b0c56119d90d6e05e817d01f64d4a17dc51f13450b7616e83f28047182401142379e4610a201ecf47071200f20fcc60b0cf225a20d5c7ad1aee06aa0a5c14b046e358c0d28cae8357465c68f41a38042065c0d58c6680ef13ec1ca807681df135c97e83c302c63c8c1ff8131147226ac4f28a6b023619fc15283310d2206dc266865508a6068c7b78965121a0bec0da92a314b60bbc0fc858c81c303bc239852b06b5003e18d80bf05960a441ab836101c206e400740e185120d5c07090ce887717fc10e44339f560cec10e905501e6056c215c2e5000d109e66a821304e907c60f8843901cd028630780a080d7183c035400f8886003a148c291001d0fde215800e815b02b4007410f8c1e043a1f9c60f0c790dd6307837481cb183c07240db81b6003a1efc60f0af9019e033800e85a70b4c00743bd87be003a0f1c1e3001d08d611a800e845b08b400743118622003a1dad111001d0e6e67b800e872f183c61143938c1e1ba21c5c60f08650ac6158800e8013002400743878fda003a0f2c60f03c90dce7eb800e86c34a3c0074359a75a003a1a0cf59001d067e0cf800e867b46bc00743398c1e1f8218dcfd9001d0c6630785ae862f168c007430b8c3a003a172c61b001d0b2e2fc800e859317dc00742ad8be6003a155c447001d0826220800e83e310ec00741af8d8e003a099c6cf001d03f6307839a81bf18a400740dd8d8e01aa062c3870921028603580a080df0abc156838b154101ae19e86c90d3e0c6485d823b0fbe4c5432a82af02c603cc101806f06aa49fc1a9816702d641ec0b484170a8e104420a825f0426431c0f8836319da01ac178804300fa337476382cb06363a747408ef118aa04cc164407d8086109c1fd852b180a0c6a037d315067a03cc10182af0caa1f7c11d90bb06321b24359869f01be105420b90c703e20d8c67680fd00d6001c03780c507360fcc208807d0085031643e828917da0d5a037c0f3055e001c06e841708220bc40b18643047e0c0c2ff806f0af202e410f8043076e10a41da8d990df203140d78bbb06ae04b410a81fb0672235c391824d0dae394a035c57100d5037e19e80f3262a08ec19e827d01be085410182af0caa08fc038821d0712001c10483630ae21bca153c2251869080e15682028547264c4d984dd07f103160628c54844b0dcc0f9422187ee25bc4a8908712e9087e20a841702b6057c34f8655055a0c5c01a8183055607c41f98362800f192c00341c9806607220f5c4db072d0236110808c830b0b9420940218352008206fc3411eed018e11281848083087c06f400f8546299c0f583590d92003c26d8042801f0104531833d0d92003c0f5835921e61f8c3bb8043134a38149288a3280830a8c53389df03d60d6403181eb02b2003c1ac82010fba3e8479984bd0616010419786c924a229ea007c3610d920d641538327064a07ac0ac804312be241c27d90a3001e421c9c28a5480c7136c03142a7854e0d844ef81eb06b24c8c7d5895f02a20ca448381c10726003c2ff908714a90d861518a66854f0a8c53381eb0a0a13ec36489fd218e29ea151c9a50546257c0f5850706b2436c3c087ef1efe277c36c800f03823c6448342a3934a19f419b81eb0a0e0d64151804321b6136c103911b0fde277c0a886d9054e40b44839099217d0a8e1ac89a5066e07ac28390db0fde3dfc0078359222a241c6be90bb13bd09162fe81e7054507ae12283bd0d9207aa122c359008611ac34c849314660e0c53189a5023613fc1de81eb13be0cc40d1895f06c2012412243bd877a0e0a243c3890b3511ae1c1846b077a07aa235c51503631a0c83c40e38d221b6423587c681770cc408d887510fa02ec0fc81b101c63ee2242c5130925120e1db835c886f010c892847d064e0de2204c67b08190ae620484368017026c65482b900150ef60aa81630c720a4a0a3c147167d0cae1de88d311820cac464867d0e8e446c92644098812258221bc43712c1119e6b18ead031e37ca227c60f08cd110e169844108550a6e14d86a4880f196c7b743e3939226b42de89b487a3173c66f43c987a2113a1d7c3af11c6)) (q (ReplayFast.packedGroup 6 0xf5412688c2806f04b46f38ea91d56355c6218e871c8203541ce804b006e4b92028c12d00a2105420b822304d20d8c5a4838b05e20da402f803b00ce0adc75740679bba49c4748405f9b7630bc72680d5006e3fb2028c18d03560adc057404f847e0abc01a864b0c86147408a8073124e02141c983fd05e2165410a8b491d9e380474b8e5118960344719403d847e415415780f3006a0a3414490bb0396190c14783550266001c06e8241158e25844938965039a256a01cc01b01de0d7c11f9055055e03cc01a82890caa0a3c1aa8fab017a04fc1368ac701262e3200dcfab000e06fc01c8021206a02f4255922f026621bc15980a1084608fc0af805f0036415413f8241154201bc4b0837b0152257201cc05f1f560d7c0df80390aba48bc0998099000e09a482a864b0406121c1cb8e0117ea3b6a01cc69f0aaa103c82a805f0c86192c70682991f56155417c80a1026610e421f90bb0132103c21181bf0002054400380dd04fe09a41a8823f20aa094c32582af0406121c02781f9078a02c41f3807114d60a041ec401b87761c241ab40079f8200f414880dd01ce00e427a8067007a3eac0a89055055e1954325832f047e0d44148827f010642ec06e85430a8a001c248836d04d2353400d85e100a20b843ee8f0907c604647de8a6a803700f482a8fab000e0abc197823f0072151406e864b00ce0db404c82031a9a0a44144826921760d7c27a828d0396190c1a883550106006c535808701fa46b404640878bc2068c0fd87e505b2272200dc039007a415432580670caa150c0038491055e0cbc11f854506da353404190bb096a13d47d58151053a0a241aa82910d220cdc30592b5012a02240c287f11efe006c0438a0e800f00e47d5832f082e001a01cc32f010600f414682891f564154033835502be080c010823f055e192c18a829104d2121c05290bb0396190c06e80e70002013c207923d0b02032415984970071032619782970112119a01cc5e114d600e425487d705b22982027c29101ce00042278355004209a41a885e104fe013c81284230586032407e845103f626c207ec3a500f1032614b8614814b0a441aa80dd01ce043c19c4067807a0a4406e80e7007a415434f8149065e08ec03380bd05120d541af84b715d1023604483e5035a0ca40524089865e0cdc46b89a3065207344b04067895643d201ec32f011200f402fd0bb01420d7c11d81bf06ae09e4046939d24ca1ad410e82b300be0fc40c1403d865e41547d581630112020c06e803d02d6151c064821901ce019c07e828307ae3c02064c54720aa037478680e7086500f611f9055055e3eac0af8035217608ec06e869f06ae023435a80e707820a0c2a38235007a1062044c32f01de3eac82a82af0caa192c11f823b01ba02840b1815f0a3600d435d8417082a0a1c0498089019206e4248900907d903f61d6833708b20a8a049c23b0d3e081404940efa0aa0abc32a823f217608ec34f82950a9202841ab827908ee030420b8415011a0c0401a8363028a060c1028ac680e30fbc209840d06ce0eca003c23b04fa1aec12781e302b6057c82a823f043a00d40388655042a0e2400383630cd20e2a047c32f1a46023c0c78b348127024c11d92cb0665022611f8fab02b6057c82a864b2176087c01a8089017a1eec062408381ba0dac19b83fe80a312d435340238e162a540c883c8801711b4179825c80030f0c980850b095600047b886490caa143427292a7260205840ae83c30a160b4409981cf01de008c0058555025e406c01e810325aa07942b982dc8017143498083c30a1606fc00080211ee204cc07780bf05a2073c01180570472177432486c9272a0144211840f08ba002c0a78351010609d2011c28d07a1002e010815100ae017c089835704fe0a2413480550016065c2338615085d002e011800a80ab015412e84671bce06a468f40ef837e13941e1850d20ca0e7a041d301000214340df802104d20b442728bb50786142c0ae92a702661b240b0851d06ae060c2ea836500a20e8c0e79143084610e42bf8f3f0bba090c0418ce9013a08345fa8e5a81072f2c23180ef03f2065c30a4001868e06fc7b886490caa143427292a7260205841e1850b05a24e54099869d039e0c7c000816d010606d416a81e703ca0f1c07e4083a6021a7428683c3272a1394168850b02c24a9c7b88655037e0d1c0e7831f000205b42ee834b0c9219040ae813302a2082c3c68051073e020c21c82f700f20414210803d153904160288423025a009411c832f0d921474139840f03a2166c0e9831916aa002c01182431a8208cc082896d14d50416082860905f630b4179809d1a8504166078104804725b4217400b804a099c1a18a35096a008c82489dc800308e40c18305004a002c13981d11ea6096415984a7198a00020d3cd69032237e2067c19f082a0c6a063c50502b2115433a82a50542046c198822f0e6a1dd417640bb8ac21b24527838305fe033c51a80c702b202ec4d340c7819e01ac0638192819f0e3c0358383034e23ac201815909b6033c03b41a7871e0e0c0d3806b13c1069e0d38402819f0c9c48440218042033a0e3c4691da5029e05384370135070632d8262834712d4352419586a601120aac04308ae0e120a4c6430291042e27a90811271005600a810a8043068c0104135838e) (ReplayFast.packedGroup 6 0x41e4233845b032e06446ab40378ac200c4255833f011500ce3648032806300c43608031005e1afc28c8ced0a2e02ec0dc806b0d3600dc09183551cea0d4c74582111d5606fc01f804b1abe104404c816902ce05ac171810106263afc12f821700fa010401d4037837e010c23e8155079e0de40ac807680630d34017803702ce00c40ce4037806e00c60dc8031024500de0178353006e06fc035819d24a205ac6768fd5004a035c0fe81551d8900de017803124fa0d4c024864b05ae059c1a6819c805f00bc028805519da1b24024803724fa192c324814301ae0d4c16b817502ce0d3415a815504ed00de19f8055005e012402886c920ea022c361864b0c92013402f8037233e1ed426380e502de0b5c16d86ff00ca00e4163406586a23cfc1d0405f80aa00bc02480510042022c04c90750d9233b403580d702ca2eac43091b510fa016621b81c680ab06c4028c56119da1afc01786c10d92010c28b80bb00d60144430804900aa115c1a18383044e031c1b54055808613d402a847d06860e0c02c87990f2e1ddc7cb8a8123b2056420d4055808613d426487dd0fce3e8436d805500b210dc1e790a303b9016627a85350366005c7ff81f280ab13243f386db008613d41bc90bd0a6a27740d983571a9a005a028c02f038a1a6c35f826106a61b0436480430a2e01ac00b84110182040411281f3186a10dc03283b6805f00bc0288055067e0a2412f817702e2145c045405580a20cfc7ea405180a200bc359806b2146017a028c0bb0d9215840218051064a01ac01240518bc201ac028838309b6068c3f3824900d62752028c4ff09f6279a017c561005d00c6341851924f900be035804500aa0ae4028849900da01640349195006200bc07f824b08f20b7a02cc05900d301ac02280550572126403681170cea01448c084ff261a0b7c7d880690eea054407d8f9726a6135c8ec405580d60152036c06d00d6028a036c06b04ba01ac0228ced0d9201fc11384ff02360cc41e6405980d6011467681bf00fe0d4c03682b9080a126487c805904b901b603581bf00fe0114676834d0572126487c905104b90116022832280d301ac364807f19da014434d833f011601a4036817d08224604153406d80d210dc0f9918102f604dc132918f06ad01a621b817e80ab1b2403f405180d6028c0284045875e0ca41938942807f3aac6af81a51959005e28d86c1002e06ac09a806b10ea10da011c4e900f1005e2498133002601542f08045092615542a685430d92034c1978001002e422401f807907520e940118b3b18e602440a88bc902da0c1401284b507b6412414b89e4807f0114844834b092615542a6854301a6000428e8cc9198a005c1e59115077239b4812906503c209cc8dc8147024e05f45d5831303de009438e803f180a01b42bb80d5013a1c5c194875f088a10c40c8806880ab124c3648026808b124c6648cc5002e034c03780450a860082022c0010012011404c816501ea150c2a6855500aa01c488a916f0bfa077c642802500e600fa02ac001001201145e480990a86059407a8bab234e44541ab83130e1209a4012805500e709040cb808e80e301e40119357017101162a1804480df124c06991170a86022a00bc0170266124a00bc01719da113a00dc00113ed005e00d814d002e46e424985432045006e0a684ad24b60d4c67684930a861ad4000834700f2012400d83a70dde388a033c0c30a62061c66640658d364c6c1a780b70c0a071401680f7027901860ac84db072a080202fc3ff00a31b2402186c900a21584676805f03b2048c28b834308fa13fc6c3811b06d5017e3648051006e15846768517068611f41544051870615841a180790d9201441c78251018e0faa028c3f904a20fa2027c1f50b260ab406f404d827637d2025cda71abe066c755403386c2039a015c033005500e604f81a6803300dc0738485092600e4274804b02c605c40b784c702ba117c9ac8043084600648dd8418803300dc14885f5212e108c00c835723ca106200cc45f068e006418290090099006621180cd092e1a74027809b04e209cc1d4822d03420ab4012807903ee111400c930a809f00940cf842f05721f4c12e404d88460724162404b890a3c3c249403d8522037a01cd361092500de2118039006d00ee7618ea11b120ddc6804039a6be145c8cf864909d2145c021927d06e100de0d78399008500660c881291a3201a41f08d5d1a7634e4294804d1fd9004e19d80098026037400480e70521002600480191f5600dc04c823f06ae08ec13a9055043a46d4157842a8013006405080131f560d4c0c58039092e034c11f80f302b600d40b3816302d206cc0a8800701ba08ec13a838700120a0c10984f5048e0904110806111a611fc4644039847e03cc7d5815b006a062c0b58163014205a42ac8013000e037411d827520aa084c3258655048e03140858043224a4d8a01bc1e3003303740738013803603bc1468289217641540e582af0caa0d54099823f09ea0d7c28e8fab02a2001c06e869f060603cc7e080350a8a150c1a88039025a00f40b6804f00a200dc009803b003237747488c4101aa0934195403b82da30bc7278e4d07aa253a00cc20f0076019400c832b049a31241ce8c468027207c409841f002620ba01dc03b009637e49b78c46809700ec9388dfd1842))) (q (q (ReplayFast.packedGroup 6 0xc14012809501360f6a00cc001001a0a441a9802100323cd4653814d00c6007459f83b48033000400c800d06a6010c8c78017012a00340218467008a071a010d18f0041006600c800d00ad00661a98043083a00348c78058801b00041488043006e1a74006933d26be3c7c9bd83c326c2144c017816102ba009400c83570d6a40d4818802105f2067c1628047083a095400d82ad00b50066000800d006e4cf40128f231e3e05bc22f851307861a74148834703ae067c15682e506160ed402090970032120412b8c048083000401b933d03ae0c2c1e1869d033e0d1c00680250a264d84021841d0016014a00dc01b00a100ee000869d068e2184020400d800200dc148935f1e3e3c8c289816102ba05bc025800d08c200ec2ea830504aa0d1c545404b800200dc9bd9361055a012c0eb8054807300e4028405580020a440358357205602fc17e404184de067a01bc0130082064c1c1807100a2010c01b90cb1f321f9c042901c806f01c401b404180e20184028805500be01a4203804080c3014402184fb006e023c030407180e6004c0008043070602ac1038a8908e2260c03c82cd0592179c2f789db06fa066400a807080e7004c226407180020a441b980b7077a11ec21a406b80020a446fa405b864a0ca415c807304ba04344ee404d80020b24274930902d20a12003c00705cd012e00082ad04120c5c01e4039807200dc7b7806c8077032c78f40318a3a14e429981b309ae000a017c4d7046d006e003830c800b19f42044001806201d40178013000a428c03c80f10002006c000800500d600bc03a833500761fbc36c880101464e2a000c02f00ea001403580130c1600c43388001066a016c01d87ef0db24e2c01580248003428c02680130fba3c24000400580d6004c017860b00ea00c4038800500021fcc3f786d91d7a02244ed802f006201d4009807100fe00142f080010fe601ac3f786d92716260c19b84d70f26027c23a804b00f102262f588e0800304740008f2c800b01c4017860b00ea001404e407f80ea00bc035803100e201fc00987ef0db23af43f8878f04ba42bc012407f802604748e08f2d066a00062838001130901c60358013005e182c03a8909000a01fc15c8ebd0fba3c24038407f805e01d43058909000a48aa038c11d131101ae009802f0c1601d432d81c1096a11c49c280051211013603c800108e9012e135808a807700bc018811d231a47042838001136d00be009803700da00fc03a80851ede19dc01c8075005e00ac26487e30f1e0c0c04285e1006206fc8518289270a01e401d93bf0eb23c1434684970caa074c177812b25364b341ad838318e60564935402f802600940258013006201d425a85e1037e00bc1448037064a0d1c7a28f5501d205440389048805f004c03b8031007e01d425a80731d7a1f8c3ee8f33005e013401b402f8f1e00ba025c01300ee00c401f8075096a06fc044935700e63af43f187dd0f1e3ccc025806b009a00be03f802f11ad01ae0098036809b429411590c900020152025c04d00d642940254089802600dc01881bf06ea0cbc009807700ea12d42f080a5064a454482487e302a20564398817d020e022416040a580260092044c0010111028e0158960813f0004018409d8166235a045c861038a17f43888423048a100416a91ad02ad01d60098026805f48fc32f802e808b011424c82b880af0254021402b89ae027401581bb00ae01d408881e9024100ae050802b011601e204ec02b09ae10a4016c0b70c0a00b402b8113022201d418481e900620c4202bc605016e185c0c181b9037a0d5402b9139137e03aa03ec1ff062100ae00084d700fa00ac0db851309ae01f40158083013a057404f906f04b610f430b81b900ad027e02192f30135027626b807d00864bcc0c080b7013501f602184d702223c8c1e18493010602340d98173063a4bf4232835509ea04e4158807900fa0e4421292b51e49026e03c807d06de137c1964015802a07c204ac0150c3d024e00a8482812300541eb408f802a0752046c01507a5009e00a8026811700541d34089802a0efa043c01503d9021600a8130810700541ae4081802a372a03fc0150101000e00a800280fb00542244077802a29ba039c015085d01c600a92b280df0054881406d802a26aa035c015127901a600a8a9080cb005428d405f802a27ea02ac0151375014600a83fe809b00544a6404b802a234a020c015123d00fe00a8a6a8077005452d4039802a243201bc01513c900ce00a8a3880630054073402f853e0bcc33b87310e6e0afc16082eb03860ba200bc20905560bf200ac1af0d9200cc017806b006e146436085170176005401c8eaa802b00dc28c806b005e00c401986c90d82145c00a84ab002e00dc28c806b005e00c401986c90d82145c05d817f0073010c23e83cf03d60de200bc02f006600c401b851900d61b243608517002a46042f28411082e40340bd817d01b2024400b80b900860f2c1fa830f028206246f58def1bd20de40a98704802f00c434d828910fa047c1ab4015802e03a420884171ffe03b407a83a3007200ec68f8cc71aba357c06a8531002900ee0c78cd31bda37ac6f78e0b01c211cc6f886f71e9205c437d8701084a10b460f875b0de2491c1bf40399aae3aa47558ea719e204941ce8644806f00c40178037067e) (ReplayFast.packedGroup 5 0x2c01d80048017000c006834d012600241a3800510c2124c02480652146029c7ff81db086e025a004d0bb0009001e00290bb004d0016001834d001a020c002807909d2035c009802500060d340068083000a01e42748493068e00640328ec11d3e428c00540058026000c1a6800d0106135c002802f0fba3c240128007003600fc179806c800f000c006832f00864ad428086b8800b0f2c01380010086000c006834d045211f402880050106135c2498347065e0a44050846f012244fc35c87f10fea1cdc36d80310a6a108c02780091ed205e436983fb0896235c003840a8013108c0bd82bb094e019c15e83448007000c028801100120214007802b0071003e021800d0006020402880850926004400784f500ca012400a807920261f9c36d85350366007404140038002008400692b50022002400784f500860194024801500f2026c2f68003037206f400b828b0d7242443f78471038235f416990b70719005e0558a00800700040068493001213d4148804306ae000c00b84c503e6007c10d8379082e14c419a8381140228d2010c009004d00560008291059200541cd84e926123ed405a83ab05fa00cc1ab4011801200940088353001a1a1c001800f00ca463c00c801d898a07ca00dc051010e135c0218077003a00fc33a807b0fa21b64071901d004601ba00cc00d0032010a008c001001a003c03283c300120a441ab81b901a60094008808d02ea03e2008c0010052003c006806505220d5c0198079004200440d9800909ea010c120801b096a137c0164033802a0132016c00d00860a6c3ee87e70db614d421b808106920de2014c001001e0084008829106ae06f40dc81b3001213d402182ad05a600f41cd842300f2009404d853704821e5c00d86d9005d004600082910426109c008827b04ea104419e4021800200340078e63019d006623e8081059e0de2007c00900320084014800105960a447a282311eba003a014c0010042002400c82cb001a0d4c8c781950d0e00ca010c00105220084014801706ad00a600080210012006400682910372034c03e80288043000400480190086008401480db00590086000800d0522034c79a802106ad00a600080090032003402482cb052200a482d802b0086025401b835710c200d402e8109076e0ad201bc001059600341a981950067000c0b88b16805f12d4809402180020b2c1ac83f7015a212a00ec00d00650066000800d0522010c00c835721f2034c00e819d012a10dc13b401d80020a4400c8357001a43e400e814b001a034c87c8043012a10dc65d8ed3034a361a00ec00100ba05a40b5800d01a6023402180990682)) (q (ReplayFast.packedGroup 1 0x10c04a80050012000c00380850071000e002800700060d340068083001613a403c85ed0012135c19792b51402424435c84710fde35f448440058006) (ReplayFast.packedGroup 0 0x8133001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28645 : (runProg 6 (evenMask 217) (s28645,get4 s28645 0) p28645).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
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
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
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
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h42 h52 h64 h78 h87 h91 h94 h96 h103 h106 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u23 := (R u87 Z1129 87)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u117 (R u103 (R u87 Z2848 87) 103) 117)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s28645 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4150 u42 42) u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u87 Z956 87),Z5573,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1974,(R Z6682 u52 52),Z1974,Z1974⟩,⟨(R u117 Z2787 117),(R Z7459 u52 52),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z170 68),(R (R Z4576 u42 42) u106 106),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1195,(R Z5811 u124 124),Z1195,Z1195⟩,⟨Z2223,Z6924,Z2223,Z2223⟩,⟨(R u121 Z3036 121),Z7678,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5150 u42 42) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z6162 u52 52),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u15 Z2411 15),(R Z7165 u52 52),(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3417,(R Z7849 u52 52),Z3417,Z3417⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z5417,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R Z1791 u39 39),Z6426,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2610,Z7279,Z2610,Z2610⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4284,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1013 68),Z5686,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R u103 Z2029 103) u119 119),Z6784,(R (R u103 Z2029 103) u119 119),(R (R u103 Z2029 103) u119 119)⟩,⟨(R u128 Z2902 128),Z7483,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨Z228,Z4620,Z228,Z228⟩,⟨(R u57 Z1242 57),Z5954,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2266 u42 42),Z6950,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3158,(R Z7725 u52 52),Z3158,Z3158⟩⟩,⟨⟨(R Z543 u91 91),Z5176,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1499,Z6234,Z1499,Z1499⟩,⟨Z2456,Z7193,Z2456,Z2456⟩,Z3495⟩,⟨⟨(R u15 Z720 15),(R (R (R Z5466 u42 42) u91 91) u106 106),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u68 Z1851 68),Z6510,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2698,Z7348,Z2698,Z2698⟩,Z3775⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4366 u91 91),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1069 117),(R (R Z5764 u42 42) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z2062 103),Z6830,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u121 Z2933 121),(R Z7522 u94 94),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u103 (R u87 Z323 87) 103),(R Z5073 u91 91),(R u103 (R u87 Z323 87) 103),(R u103 (R u87 Z323 87) 103)⟩,⟨Z1311,Z6018,Z1311,Z1311⟩,⟨Z2320,(R Z7032 u52 52),Z2320,Z2320⟩,⟨(R u128 Z3247 128),(R Z7760 u94 94),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z5330 u42 42) u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u87 Z1594 87),Z6298,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2485,Z7224,Z2485,Z2485⟩,Z3593⟩,⟨⟨Z811,(R (R Z5496 u91 91) u124 124),Z811,Z811⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z6560 u94 94),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2731 53),Z7405,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3829⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4554 u42 42) u106 106),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1127 u94 94),(R (R Z5782 u42 42) u106 106),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2123 121),Z6896,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2951 57),Z7584,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z5105 u42 42) u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1346,Z6092,Z1346,Z1346⟩,⟨(R (R Z2370 u14 14) u42 42),Z7086,(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨Z3352,Z7809,Z3352,Z3352⟩⟩,⟨⟨(R u78 Z634 78),(R (R (R Z5379 u42 42) u106 106) u124 124),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u65 Z1694 65),Z6340,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7253 u94 94),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3651⟩,⟨⟨Z888,(R (R (R Z5548 u42 42) u106 106) u124 124),Z888,Z888⟩,⟨Z1954,(R Z6622 u52 52),Z1954,Z1954⟩,⟨(R u53 Z2755 53),Z7439,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4175,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z976 4),(R Z5584 u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u103 Z2005 103),(R Z6702 u52 52),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u53 Z2807 53),(R Z7466 u52 52),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4584 u42 42) u106 106),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u96 (R u87 Z1210 87) 96),Z5821,(R u96 (R u87 Z1210 87) 96),(R u96 (R u87 Z1210 87) 96)⟩,⟨Z2234,Z6928,Z2234,Z2234⟩,⟨Z3068,(R Z7691 u94 94),Z3068,Z3068⟩⟩,⟨⟨(R Z461 u14 14),(R (R (R Z5154 u42 42) u106 106) u124 124),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1469,Z6186,Z1469,Z1469⟩,⟨(R u15 Z2420 15),Z7179,(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3427⟩,⟨⟨(R u15 Z708 15),(R (R Z5428 u91 91) u124 124),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u103 Z1803 103),Z6450,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R Z2635 u52 52),(R Z7285 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4307,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,(R Z5706 u124 124),Z1023,Z1023⟩,⟨Z2046,Z6789,Z2046,Z2046⟩,⟨(R Z2908 u119 119),(R Z7499 u52 52),(R Z2908 u119 119),(R Z2908 u119 119)⟩⟩,⟨⟨Z251,(R Z4640 u124 124),Z251,Z251⟩,⟨(R u121 Z1270 121),Z5970,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2290 u106 106),Z6989,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3181 u64 64),(R Z7735 u94 94),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),Z5185,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1518,Z6258,Z1518,Z1518⟩,⟨Z2463,Z7197,Z2463,Z2463⟩,Z3546⟩,⟨⟨(R u15 Z724 15),(R (R (R Z5471 u42 42) u91 91) u106 106),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u68 Z1859 68),Z6522,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2714 u124 124),(R Z7359 u94 94),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3782⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4384 u42 42) u106 106),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1088,(R (R Z5768 u42 42) u106 106),Z1088,Z1088⟩,⟨Z2067,Z6851,Z2067,Z2067⟩,⟨(R u121 Z2937 121),(R Z7527 u94 94),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z340 4),Z5080,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1322,Z6034,Z1322,Z1322⟩,⟨Z2334,Z7048,Z2334,Z2334⟩,⟨(R u128 (R u96 Z3300 96) 128),Z7782,(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨(R u68 Z589 68),Z5336,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1640 96),(R Z6312 u94 94),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u128 Z2490 128),Z7235,(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3601⟩,⟨⟨(R u65 Z843 65),(R Z5502 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1917 117),Z6580,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2738 117),Z7414,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4559 u42 42) u106 106),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u87 Z1161 87),(R (R (R Z5786 u42 42) u106 106) u124 124),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R Z2131 u106 106),Z6906,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2979 121),Z7601,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z379 68),Z5111,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1363,Z6114,Z1363,Z1363⟩,⟨(R u78 Z2383 78),(R Z7108 u94 94),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3359,Z7823,Z3359,Z3359⟩⟩,⟨⟨(R u78 Z680 78),Z5383,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1724,Z6358,Z1724,Z1724⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7259,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3677⟩,⟨⟨Z901,Z5552,Z901,Z901⟩,⟨Z1961,(R Z6646 u52 52),Z1961,Z1961⟩,⟨(R u53 Z2759 53),(R Z7445 u94 94),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4187,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z987 4),(R (R Z5664 u42 42) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u103 Z2012 103),(R Z6738 u94 94),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R (R Z2880 u52 52) u64 64),(R Z7472 u52 52),(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4588 u42 42) u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u96 (R u87 Z1217 87) 96),(R Z5836 u124 124),(R u96 (R u87 Z1217 87) 96),(R u96 (R u87 Z1217 87) 96)⟩,⟨Z2239,(R Z6936 u94 94),Z2239,Z2239⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7699,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z472 78),Z5158,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1473,Z6202,Z1473,Z1473⟩,⟨(R u103 Z2435 103),Z7183,(R u103 Z2435 103),(R u103 Z2435 103)⟩,Z3469⟩,⟨⟨(R u15 Z712 15),(R Z5446 u91 91),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1818,Z6470,Z1818,Z1818⟩,⟨Z2649,(R Z7297 u94 94),Z2649,Z2649⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4316 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R (R Z5755 u42 42) u106 106),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R Z2052 u39 39),Z6800,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u57 Z2918 57),Z7507,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z263 78),Z4668,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R Z1282 u91 91),Z5986,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R Z2294 u106 106) u124 124),Z7003,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R Z3209 u94 94),(R (R Z7746 u52 52) u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u4 Z557 4),(R Z5313 u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u15 Z1565 15),Z6272,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2472,Z7204,Z2472,Z2472⟩,Z3566⟩,⟨⟨(R u15 Z731 15),(R Z5480 u91 91),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u68 Z1864 68),(R Z6538 u94 94),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2718 u124 124),Z7367,(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4480,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1101,(R (R Z5772 u42 42) u106 106),Z1101,Z1101⟩,⟨Z2082,Z6870,Z2082,Z2082⟩,⟨(R u121 Z2942 121),(R Z7537 u52 52),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z347 4),Z5086,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1334,Z6054,Z1334,Z1334⟩,⟨Z2345,Z7071,Z2345,Z2345⟩,⟨(R u128 (R Z3311 u124 124) 128),Z7787,(R u128 (R Z3311 u124 124) 128),(R u128 (R Z3311 u124 124) 128)⟩⟩,⟨⟨Z599,Z5356,Z599,Z599⟩,⟨(R u128 (R u96 Z1650 96) 128),Z6322,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u128 Z2494 128),Z7243,(R u128 Z2494 128),(R u128 Z2494 128)⟩,Z3620⟩,⟨⟨Z859,(R (R Z5522 u42 42) u106 106),Z859,Z859⟩,⟨Z1935,Z6590,Z1935,Z1935⟩,⟨(R u117 Z2747 117),Z7428,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3859⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4563 u42 42) u106 106),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u87 Z1169 87),Z5790,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2196,Z6910,Z2196,Z2196⟩,⟨(R u57 Z3000 57),(R Z7643 u94 94),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u1 Z392 1),Z5130,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1396,Z6134,Z1396,Z1396⟩,⟨(R u78 Z2394 78),(R Z7128 u94 94),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3376,Z7833,Z3376,Z3376⟩⟩,⟨⟨(R u78 Z687 78),Z5395,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R Z1760 u106 106),Z6378,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2598,(R Z7263 u52 52),Z2598,Z2598⟩,Z3696⟩,⟨⟨Z913,Z5557,Z913,Z913⟩,⟨Z1966,Z6660,Z1966,Z1966⟩,⟨(R u53 Z2763 53),(R Z7449 u94 94),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4275 u42 42) u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z1006 68),(R (R Z5668 u42 42) u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R u103 Z2024 103) u119 119),Z6760,(R (R u103 Z2024 103) u119 119),(R (R u103 Z2024 103) u119 119)⟩,⟨(R (R Z2885 u52 52) u64 64),(R Z7477 u52 52),(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z212 65),Z4604,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 Z1226 96),Z5852,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2248,Z6940,Z2248,Z2248⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7718,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z503,Z5167,Z503,Z503⟩,⟨(R Z1495 u94 94),Z6214,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u103 Z2444 103),Z7189,(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3488⟩,⟨⟨(R u15 Z716 15),(R Z5452 u91 91),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u4 Z1831 4),Z6484,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2662 u119 119),Z7301,(R Z2662 u119 119),(R Z2662 u119 119)⟩,Z3760⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4340 u91 91),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R (R Z5760 u42 42) u106 106),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u103 Z2058 103),Z6820,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u57 Z2929 57),Z7516,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z277,Z4718,Z277,Z277⟩,⟨Z1300,Z6002,Z1300,Z1300⟩,⟨Z2308,Z7027,Z2308,Z2308⟩,⟨(R Z3234 u64 64),(R Z7755 u94 94),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),(R Z5323 u91 91),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1575 u23 23) u32 32),Z6282,(R (R Z1575 u23 23) u32 32),(R (R Z1575 u23 23) u32 32)⟩,⟨(R Z2479 u64 64),Z7216,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3583⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z5486 u91 91),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z6550 u94 94),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2725 53),(R Z7401 u94 94),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u4 Z143 4),Z4500,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z1121,(R (R Z5777 u42 42) u106 106),Z1121,Z1121⟩,⟨(R u57 Z2099 57),Z6878,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2946,(R Z7562 u52 52),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z361 68),(R Z5094 u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1338,Z6078,Z1338,Z1338⟩,⟨Z2350,Z7077,Z2350,Z2350⟩,⟨Z3331,(R Z7792 u52 52),Z3331,Z3331⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z5375 u42 42) u106 106),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u1 Z1663 1),Z6332,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u128 Z2499 128),(R Z7249 u94 94),(R u128 Z2499 128),(R u128 Z2499 128)⟩,Z3641⟩,⟨⟨Z879,(R (R Z5544 u42 42) u106 106),Z879,Z879⟩,⟨Z1945,Z6606,Z1945,Z1945⟩,⟨(R u117 Z2751 117),(R Z7432 u52 52),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4572 u42 42) u106 106),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R (R u87 Z1179 87) u119 119),Z5796,(R (R u87 Z1179 87) u119 119),(R (R u87 Z1179 87) u119 119)⟩,⟨Z2213,Z6914,Z2213,Z2213⟩,⟨(R u57 Z3010 57),(R (R Z7650 u52 52) u94 94),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z422 65),Z5136,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1409,Z6150,Z1409,Z1409⟩,⟨Z2404,(R Z7134 u94 94),Z2404,Z2404⟩,⟨Z3384,(R Z7838 u52 52),Z3384,Z3384⟩⟩,⟨⟨(R u78 Z696 78),Z5402,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R Z1764 u106 106),Z6402,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2605,Z7273,Z2605,Z2605⟩,Z3722⟩,⟨⟨Z917,Z5564,Z917,Z917⟩,⟨Z1970,Z6674,Z1970,Z1970⟩,⟨(R u117 Z2783 117),Z7455,(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3926⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4151 u42 42) u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z967 u91 91),Z5576,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1975,Z6690,Z1975,Z1975⟩,⟨(R u117 Z2788 117),Z7462,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z171 68),(R (R (R Z4578 u42 42) u106 106) u124 124),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R (R Z1203 u23 23) u32 32),(R Z5814 u124 124),(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨Z2224,Z6925,Z2224,Z2224⟩,⟨(R u121 Z3037 121),Z7679,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5151 u42 42) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1447,Z6170,Z1447,Z1447⟩,⟨Z2413,Z7167,Z2413,Z2413⟩,Z3418⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R (R (R Z5421 u42 42) u91 91) u106 106),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u103 Z1796 103),Z6434,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2611,Z7280,Z2611,Z2611⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4287,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1015 68),Z5692,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2030,Z6785,Z2030,Z2030⟩,⟨(R u128 Z2903 128),(R Z7484 u52 52),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨Z244,Z4624,Z244,Z244⟩,⟨(R u57 Z1244 57),Z5958,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2268 u42 42),Z6976,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3177,Z7727,Z3177,Z3177⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z5177,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1505,Z6236,Z1505,Z1505⟩,⟨Z2458,Z7194,Z2458,Z2458⟩,Z3498⟩,⟨⟨(R u15 Z721 15),(R (R (R Z5467 u42 42) u91 91) u106 106),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u68 Z1853 68),Z6512,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2704,(R Z7353 u94 94),Z2704,Z2704⟩,Z3776⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4368 u91 91),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1076,(R (R (R Z5765 u42 42) u106 106) u124 124),Z1076,Z1076⟩,⟨(R u103 Z2064 103),(R Z6839 u94 94),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u121 Z2934 121),(R Z7523 u94 94),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z334,Z5076,Z334,Z334⟩,⟨Z1313,Z6020,Z1313,Z1313⟩,⟨Z2321,Z7038,Z2321,Z2321⟩,⟨(R Z3263 u119 119),(R (R Z7761 u52 52) u94 94),(R Z3263 u119 119),(R Z3263 u119 119)⟩⟩,⟨⟨(R u68 Z581 68),Z5331,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1637 96),Z6302,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u128 Z2486 128),Z7227,(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3595⟩,⟨⟨(R u1 Z814 1),(R Z5498 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R (R Z6562 u52 52) u94 94),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2732 53),Z7406,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3830⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4556 u42 42) u106 106),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1128 u94 94),(R (R (R Z5783 u42 42) u106 106) u124 124),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2125 121),Z6898,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2953 57),(R Z7586 u52 52),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z372 68),Z5106,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1347,(R Z6094 u52 52),Z1347,Z1347⟩,⟨(R (R Z2374 u14 14) u42 42),Z7089,(R (R Z2374 u14 14) u42 42),(R (R Z2374 u14 14) u42 42)⟩,⟨Z3353,(R Z7810 u52 52),Z3353,Z3353⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z5380 u42 42) u106 106),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1706,(R Z6342 u52 52),Z1706,Z1706⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7254 u94 94),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3671⟩,⟨⟨Z892,(R (R Z5549 u42 42) u106 106),Z892,Z892⟩,⟨Z1955,Z6630,Z1955,Z1955⟩,⟨(R u53 Z2756 53),Z7441,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4179 u124 124),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u4 Z978 4),(R Z5585 u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u103 Z2007 103),Z6716,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u53 Z2808 53),Z7468,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z175,(R (R Z4585 u42 42) u106 106),Z175,Z175⟩,⟨(R u87 Z1212 87),Z5822,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2236,Z6929,Z2236,Z2236⟩,⟨(R (R Z3073 u52 52) u64 64),(R Z7692 u94 94),(R (R Z3073 u52 52) u64 64),(R (R Z3073 u52 52) u64 64)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z5155 u42 42) u106 106),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1470,(R Z6193 u94 94),Z1470,Z1470⟩,⟨Z2428,Z7180,Z2428,Z2428⟩,Z3430⟩,⟨⟨(R u15 Z709 15),(R Z5429 u91 91),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1805,(R Z6454 u94 94),Z1805,Z1805⟩,⟨Z2639,Z7287,Z2639,Z2639⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4309,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 Z1032 53),Z5707,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2047,Z6790,Z2047,Z2047⟩,⟨(R u57 Z2914 57),Z7501,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z254 u14 14),Z4644,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u121 Z1271 121),Z5974,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z6992 u94 94),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R Z3182 u64 64),(R Z7736 u94 94),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u4 Z551 4),(R Z5190 u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1521 u14 14) u32 32),Z6260,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2465,Z7198,Z2465,Z2465⟩,Z3547⟩,⟨⟨(R u15 Z725 15),(R (R (R Z5472 u42 42) u91 91) u106 106),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u68 Z1860 68),Z6524,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2715,Z7364,Z2715,Z2715⟩,Z3783⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4474 u42 42) u106 106),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1090,(R (R Z5769 u42 42) u106 106),Z1090,Z1090⟩,⟨Z2068,(R Z6854 u52 52),Z2068,Z2068⟩,⟨(R u121 Z2938 121),(R Z7528 u94 94),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z341 4),Z5081,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1328,Z6038,Z1328,Z1328⟩,⟨Z2336,Z7050,Z2336,Z2336⟩,⟨(R u128 (R u96 Z3305 96) 128),Z7783,(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩,⟨⟨(R u68 Z590 68),Z5338,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z6314,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2491,(R Z7236 u52 52),Z2491,Z2491⟩,Z3603⟩,⟨⟨(R u65 Z845 65),(R (R Z5506 u91 91) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1924,Z6582,Z1924,Z1924⟩,⟨(R u117 Z2739 117),Z7417,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3840⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4560 u42 42) u106 106),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u87 Z1163 87),(R (R (R Z5787 u42 42) u106 106) u124 124),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2189,(R Z6907 u94 94),Z2189,Z2189⟩,⟨(R u121 Z2981 121),(R Z7633 u94 94),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z384,(R Z5112 u124 124),Z384,Z384⟩,⟨Z1364,Z6122,Z1364,Z1364⟩,⟨(R u78 Z2384 78),Z7119,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3372,Z7824,Z3372,Z3372⟩⟩,⟨⟨(R u78 Z682 78),Z5388,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R Z1734 u42 42),(R Z6362 u94 94),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2560,Z7260,Z2560,Z2560⟩,Z3690⟩,⟨⟨Z905,Z5553,Z905,Z905⟩,⟨Z1962,Z6654,Z1962,Z1962⟩,⟨(R u53 Z2760 53),(R Z7446 u94 94),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4267,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z999 68),(R (R Z5665 u42 42) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u103 Z2014 103),(R Z6754 u94 94),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R (R Z2881 u52 52) u64 64),Z7474,(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z206 65),Z4592,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 Z1219 96),Z5837,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2240,Z6937,Z2240,Z2240⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7701,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z478 78),Z5163,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1485,Z6210,Z1485,Z1485⟩,⟨(R u103 Z2438 103),Z7184,(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3470⟩,⟨⟨(R u15 Z713 15),(R Z5447 u91 91),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u4 Z1822 4),Z6474,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2659,Z7298,Z2659,Z2659⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4324 u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1056 117),(R (R Z5757 u42 42) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z2053 u39 39),Z6801,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u57 Z2921 57),Z7509,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z268 78),Z4675,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1288,(R Z5990 u94 94),Z1288,Z1288⟩,⟨Z2295,Z7004,Z2295,Z2295⟩,⟨Z3211,(R Z7749 u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z5317 u42 42) u91 91) u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1566,Z6274,Z1566,Z1566⟩,⟨(R Z2475 u64 64),(R Z7205 u94 94),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3568⟩,⟨⟨Z758,(R Z5481 u91 91),Z758,Z758⟩,⟨Z1865,(R Z6542 u94 94),Z1865,Z1865⟩,⟨(R u53 Z2721 53),Z7389,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4484,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1105,(R (R Z5773 u42 42) u106 106),Z1105,Z1105⟩,⟨Z2083,Z6871,Z2083,Z2083⟩,⟨(R u121 Z2943 121),Z7553,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z351 4),Z5087,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1335 u94 94),(R Z6062 u94 94),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2346,(R Z7072 u94 94),Z2346,Z2346⟩,⟨Z3317,Z7788,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z611 15),Z5361,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z6326,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u128 Z2496 128),Z7244,(R u128 Z2496 128),(R u128 Z2496 128)⟩,Z3633⟩,⟨⟨Z864,Z5530,Z864,Z864⟩,⟨Z1937,Z6592,Z1937,Z1937⟩,⟨(R u117 Z2748 117),Z7429,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3860⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4564 u42 42) u106 106),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u87 Z1172 87),(R Z5793 u124 124),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2198,Z6911,Z2198,Z2198⟩,⟨(R u57 Z3001 57),(R Z7646 u94 94),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z415 65),Z5131,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1398,Z6138,Z1398,Z1398⟩,⟨(R Z2395 u106 106),(R Z7131 u94 94),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3378,Z7834,Z3378,Z3378⟩⟩,⟨⟨(R u78 Z689 78),Z5396,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1761,Z6386,Z1761,Z1761⟩,⟨Z2599,Z7266,Z2599,Z2599⟩,Z3716⟩,⟨⟨Z914,Z5559,Z914,Z914⟩,⟨Z1967,Z6662,Z1967,Z1967⟩,⟨(R u117 Z2780 117),(R Z7450 u94 94),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4276 u42 42) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1008 68),(R (R (R Z5669 u42 42) u106 106) u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R u103 Z2026 103) u119 119),Z6779,(R (R u103 Z2026 103) u119 119),(R (R u103 Z2026 103) u119 119)⟩,⟨(R u128 Z2896 128),Z7479,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u65 Z213 65),Z4608,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 Z1228 96),(R Z5861 u124 124),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2252,Z6941,Z2252,Z2252⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7720,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u15 Z512 15),Z5168,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R Z1496 u94 94),Z6218,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2450 u79 79),Z7190,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3489⟩,⟨⟨(R u15 Z717 15),(R Z5453 u91 91),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u4 Z1833 4),(R Z6486 u52 52),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2665 u119 119),Z7302,(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z3761⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4352 u91 91),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R (R Z5761 u42 42) u106 106),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u103 Z2059 103),Z6823,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u121 Z2930 121),Z7517,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z281,Z4720,Z281,Z281⟩,⟨Z1302,Z6006,Z1302,Z1302⟩,⟨Z2316,Z7028,Z2316,Z2316⟩,⟨(R Z3235 u64 64),(R Z7756 u94 94),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),(R Z5325 u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 (R u87 Z1581 87) 96),Z6284,(R u96 (R u87 Z1581 87) 96),(R u96 (R u87 Z1581 87) 96)⟩,⟨Z2481,(R Z7217 u94 94),Z2481,Z2481⟩,Z3586⟩,⟨⟨(R u78 Z797 78),(R Z5487 u91 91),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u117 Z1903 117),(R Z6552 u94 94),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2726 53),Z7402,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3826⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4504 u124 124),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R Z1123 u94 94),(R (R Z5778 u42 42) u106 106),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2100 57),Z6884,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2947 57),(R Z7564 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z5100 u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1339 u94 94),Z6082,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2351,Z7079,Z2351,Z2351⟩,⟨Z3337,(R Z7794 u52 52),Z3337,Z3337⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z5376 u42 42) u106 106),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u1 Z1668 1),Z6334,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u128 Z2500 128),(R Z7250 u94 94),(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3642⟩,⟨⟨Z882,(R (R Z5545 u42 42) u106 106),Z882,Z882⟩,⟨Z1948,Z6610,Z1948,Z1948⟩,⟨(R (R u117 Z2752 117) u119 119),(R Z7434 u94 94),(R (R u117 Z2752 117) u119 119),(R (R u117 Z2752 117) u119 119)⟩,Z3868⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4573 u42 42) u106 106),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R (R u87 Z1180 87) u119 119),Z5798,(R (R u87 Z1180 87) u119 119),(R (R u87 Z1180 87) u119 119)⟩,⟨Z2217,(R Z6915 u52 52),Z2217,Z2217⟩,⟨(R u57 Z3011 57),Z7656,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z424 65),Z5137,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1415 u32 32),Z6154,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u15 Z2405 15),Z7142,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3412,Z7843,Z3412,Z3412⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z5407,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1765,(R Z6410 u94 94),Z1765,Z1765⟩,⟨Z2606,Z7274,Z2606,Z2606⟩,Z3725⟩,⟨⟨(R Z938 u23 23),Z5565,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1971,Z6676,Z1971,Z1971⟩,⟨(R u117 Z2784 117),Z7456,(R u117 Z2784 117),(R u117 Z2784 117)⟩,(R (R Z3934 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4152 u42 42) u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z970,Z5582,Z970,Z970⟩,⟨Z1976,Z6692,Z1976,Z1976⟩,⟨(R u117 Z2789 117),Z7464,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z172 68),(R (R (R Z4580 u42 42) u106 106) u124 124),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R (R Z1207 u23 23) u32 32),Z5816,(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨Z2225,Z6926,Z2225,Z2225⟩,⟨(R u121 Z3039 121),Z7682,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z436,(R (R Z5152 u42 42) u106 106),Z436,Z436⟩,⟨Z1450,Z6174,Z1450,Z1450⟩,⟨(R u15 Z2414 15),Z7173,(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3420⟩,⟨⟨(R u15 Z706 15),(R Z5423 u91 91),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u103 Z1797 103),Z6440,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2613,Z7283,Z2613,Z2613⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4291,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1016 68),Z5697,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2044,Z6787,Z2044,Z2044⟩,⟨Z2904,(R Z7486 u52 52),Z2904,Z2904⟩⟩,⟨⟨(R Z249 u14 14),Z4632,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u57 Z1248 57),Z5962,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2275,(R Z6980 u52 52),Z2275,Z2275⟩,⟨(R Z3179 u64 64),(R Z7728 u52 52),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z5179,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1507,Z6246,Z1507,Z1507⟩,⟨Z2459,Z7195,Z2459,Z2459⟩,Z3530⟩,⟨⟨(R u15 Z722 15),(R (R (R Z5469 u42 42) u91 91) u106 106),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u68 Z1854 68),Z6514,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2705,(R Z7356 u94 94),Z2705,Z2705⟩,Z3778⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4376,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1077,(R (R Z5766 u42 42) u106 106),Z1077,Z1077⟩,⟨(R u103 Z2065 103),(R Z6843 u94 94),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u121 Z2935 121),(R Z7525 u94 94),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z5078 u42 42) u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1316,(R Z6022 u52 52),Z1316,Z1316⟩,⟨Z2325,Z7042,Z2325,Z2325⟩,⟨(R u128 (R u96 Z3294 96) 128),(R Z7763 u94 94),(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨(R u68 Z586 68),Z5332,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1638 96),Z6306,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u128 Z2488 128),(R Z7228 u94 94),(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3596⟩,⟨⟨(R u1 Z817 1),(R (R Z5500 u91 91) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6570,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2735 53),Z7408,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3833⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4557 u42 42) u106 106),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u87 Z1158 87),(R (R Z5784 u42 42) u106 106),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R u121 Z2126 121),Z6901,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2955 57),(R Z7588 u94 94),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z373 68),Z5107,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1349,Z6102,Z1349,Z1349⟩,⟨(R u78 Z2378 78),Z7091,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3355,Z7812,Z3355,Z3355⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z5381 u42 42) u106 106),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1712,Z6350,Z1712,Z1712⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7255 u52 52) u94 94),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3674⟩,⟨⟨Z895,(R (R Z5550 u42 42) u106 106),Z895,Z895⟩,⟨Z1957,Z6634,Z1957,Z1957⟩,⟨(R u53 Z2757 53),(R Z7442 u52 52),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4180 u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z982 4),Z5586,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u103 Z2008 103),Z6719,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u53 Z2817 53),Z7469,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4586 u42 42) u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 (R u87 Z1213 87) 96),Z5827,(R u96 (R u87 Z1213 87) 96),(R u96 (R u87 Z1213 87) 96)⟩,⟨Z2237,Z6934,Z2237,Z2237⟩,⟨(R (R Z3074 u52 52) u64 64),(R Z7693 u94 94),(R (R Z3074 u52 52) u64 64),(R (R Z3074 u52 52) u64 64)⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z5156 u42 42) u106 106),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1471,(R Z6194 u94 94),Z1471,Z1471⟩,⟨(R u103 Z2429 103),Z7181,(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z3463⟩,⟨⟨(R u15 Z710 15),(R Z5430 u91 91),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u103 Z1808 103),Z6462,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2647,(R Z7288 u52 52),Z2647,Z2647⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4310,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1041 53),(R (R Z5753 u42 42) u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2050,(R Z6791 u52 52),Z2050,Z2050⟩,⟨(R u57 Z2916 57),(R Z7502 u94 94),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z258,Z4648,Z258,Z258⟩,⟨(R u121 Z1279 121),Z5978,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6996 u94 94),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3183,(R Z7738 u94 94),Z3183,Z3183⟩⟩,⟨⟨(R u4 Z554 4),(R Z5191 u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1526 u14 14) u32 32),Z6262,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2467,Z7199,Z2467,Z2467⟩,Z3548⟩,⟨⟨(R u15 Z728 15),(R Z5476 u91 91),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u68 Z1862 68),(R Z6526 u52 52),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2716 u124 124),Z7365,(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3784⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4475 u42 42) u106 106),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1093,(R (R Z5770 u42 42) u106 106),Z1093,Z1093⟩,⟨Z2071,Z6860,Z2071,Z2071⟩,⟨(R u121 Z2940 121),Z7533,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z345 4),Z5083,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1329,Z6042,Z1329,Z1329⟩,⟨Z2342,Z7063,Z2342,Z2342⟩,⟨(R u128 (R u96 Z3306 96) 128),Z7784,(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨(R u68 Z592 68),Z5339,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z6316,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u128 Z2492 128),(R Z7238 u94 94),(R u128 Z2492 128),(R u128 Z2492 128)⟩,Z3606⟩,⟨⟨(R u65 Z851 65),(R (R Z5507 u91 91) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1925,Z6584,Z1925,Z1925⟩,⟨(R u117 Z2740 117),(R Z7424 u94 94),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4561 u42 42) u106 106),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u87 Z1166 87),(R (R Z5788 u42 42) u106 106),(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z2191,Z6908,Z2191,Z2191⟩,⟨(R (R Z2998 u106 106) u124 124),Z7640,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z387,Z5114,Z387,Z387⟩,⟨Z1367,Z6126,Z1367,Z1367⟩,⟨(R u78 Z2389 78),Z7122,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3373,(R Z7825 u52 52),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z683 78),Z5389,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1744,Z6370,Z1744,Z1744⟩,⟨(R Z2581 u52 52),Z7261,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3691⟩,⟨⟨Z908,Z5555,Z908,Z908⟩,⟨Z1963,Z6656,Z1963,Z1963⟩,⟨(R u53 Z2761 53),(R Z7447 u94 94),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4268,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1002 68),(R (R Z5666 u42 42) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u103 Z2018 103),Z6756,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R Z2883 u64 64),Z7475,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z207 65),Z4596,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u96 Z1222 96),Z5842,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2241,Z6938,Z2241,Z2241⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7702,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z490 u106 106),Z5164,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1487,Z6212,Z1487,Z1487⟩,⟨Z2439,Z7185,Z2439,Z2439⟩,Z3471⟩,⟨⟨(R u15 Z714 15),(R Z5449 u91 91),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u4 Z1825 4),Z6478,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2660 u119 119),Z7299,(R Z2660 u119 119),(R Z2660 u119 119)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4330 u42 42) u91 91) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1058 117),(R (R (R Z5758 u42 42) u106 106) u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z2054 u39 39),Z6803,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u57 Z2922 57),(R Z7510 u52 52),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4684 u124 124),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1290,Z5994,Z1290,Z1290⟩,⟨Z2299,Z7005,Z2299,Z2299⟩,⟨(R Z3232 u64 64),(R Z7751 u94 94),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R Z5319 u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u15 Z1569 15),Z6276,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R Z2477 u64 64),Z7206,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3574⟩,⟨⟨(R u15 Z765 15),(R Z5483 u91 91),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1871,(R Z6546 u94 94),Z1871,Z1871⟩,⟨(R u53 Z2722 53),Z7392,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4488,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1114,(R (R Z5775 u42 42) u106 106),Z1114,Z1114⟩,⟨(R u57 Z2095 57),Z6874,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2944 121),Z7557,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z5088 u91 91),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1336 u94 94),Z6070,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2347,Z7073,Z2347,Z2347⟩,⟨Z3319,(R Z7789 u52 52),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z612 15),(R (R Z5373 u42 42) u106 106),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z6328,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u128 Z2497 128),Z7245,(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3635⟩,⟨⟨Z871,(R (R Z5542 u42 42) u106 106),Z871,Z871⟩,⟨Z1939,(R Z6594 u52 52),Z1939,Z1939⟩,⟨(R u117 Z2749 117),Z7430,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4566 u42 42) u106 106),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R (R u87 Z1177 87) u119 119),Z5794,(R (R u87 Z1177 87) u119 119),(R (R u87 Z1177 87) u119 119)⟩,⟨Z2207,Z6912,Z2207,Z2207⟩,⟨(R u57 Z3002 57),(R Z7647 u94 94),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z418 65),Z5132,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1403,Z6146,Z1403,Z1403⟩,⟨Z2401,(R Z7132 u94 94),Z2401,Z2401⟩,⟨Z3380,(R Z7835 u52 52),Z3380,Z3380⟩⟩,⟨⟨(R u78 Z691 78),Z5397,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R Z1762 u106 106),Z6390,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2600,Z7268,Z2600,Z2600⟩,Z3718⟩,⟨⟨Z915,Z5562,Z915,Z915⟩,⟨Z1968,Z6664,Z1968,Z1968⟩,⟨(R u117 Z2781 117),Z7453,(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4280,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1010 68),(R (R Z5670 u42 42) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R (R u103 Z2027 103) u119 119),Z6781,(R (R u103 Z2027 103) u119 119),(R (R u103 Z2027 103) u119 119)⟩,⟨(R u128 Z2899 128),Z7480,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4612 u124 124),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1235,(R Z5866 u124 124),Z1235,Z1235⟩,⟨Z2261,Z6942,Z2261,Z2261⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7723,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z517,Z5170,Z517,Z517⟩,⟨(R Z1497 u94 94),Z6224,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2454,Z7191,Z2454,Z2454⟩,Z3491⟩,⟨⟨(R u15 Z718 15),(R (R (R Z5464 u42 42) u91 91) u106 106),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u4 Z1836 4),(R Z6494 u94 94),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2693,Z7303,Z2693,Z2693⟩,Z3762⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4356 u91 91),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R (R Z5762 u42 42) u106 106),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u103 Z2060 103),Z6824,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u121 Z2931 121),Z7518,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z304 u23 23) u39 39),(R Z4728 u124 124),(R (R Z304 u23 23) u39 39),(R (R Z304 u23 23) u39 39)⟩,⟨Z1305,Z6010,Z1305,Z1305⟩,⟨Z2318,(R Z7029 u52 52),Z2318,Z2318⟩,⟨Z3237,(R (R Z7757 u52 52) u94 94),Z3237,Z3237⟩⟩,⟨⟨(R u68 Z574 68),(R Z5326 u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1583 96),(R Z6286 u52 52),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u128 Z2483 128),Z7220,(R u128 Z2483 128),(R u128 Z2483 128)⟩,Z3589⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z5492 u91 91),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u117 Z1905 117),(R Z6554 u94 94),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2728 53),Z7403,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3827⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4508,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R Z1124 u94 94),(R (R Z5779 u42 42) u106 106),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2102 57),Z6886,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2948 57),(R Z7576 u52 52),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z5101 u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1340 u94 94),Z6086,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2356,(R Z7080 u52 52),Z2356,Z2356⟩,⟨Z3341,Z7797,Z3341,Z3341⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z5377 u42 42) u106 106),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u65 Z1689 65),Z6336,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2502,(R Z7251 u94 94),Z2502,Z2502⟩,Z3644⟩,⟨⟨Z885,(R (R Z5546 u42 42) u106 106),Z885,Z885⟩,⟨Z1949,Z6614,Z1949,Z1949⟩,⟨Z2753,Z7435,Z2753,Z2753⟩,Z3873⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4574 u42 42) u106 106),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R (R u87 Z1181 87) u119 119),Z5801,(R (R u87 Z1181 87) u119 119),(R (R u87 Z1181 87) u119 119)⟩,⟨Z2220,Z6917,Z2220,Z2220⟩,⟨(R u57 Z3012 57),Z7673,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5148 u42 42) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1431 96),Z6158,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2407,Z7163,Z2407,Z2407⟩,⟨Z3413,(R Z7844 u52 52),Z3413,Z3413⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z5409 u124 124),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1779,Z6418,Z1779,Z1779⟩,⟨Z2607,Z7275,Z2607,Z2607⟩,Z3726⟩,⟨⟨Z941,Z5568,Z941,Z941⟩,⟨Z1972,Z6678,Z1972,Z1972⟩,⟨(R u117 Z2785 117),Z7457,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z4127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4171,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z973 4),Z5583,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u103 Z2004 103),(R Z6694 u52 52),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2805,Z7465,Z2805,Z2805⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z4582 u42 42) u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1208 u32 32),Z5817,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2233,Z6927,Z2233,Z2233⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z7688 u94 94),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨Z440,(R (R Z5153 u42 42) u106 106),Z440,Z440⟩,⟨Z1455,Z6176,Z1455,Z1455⟩,⟨(R u15 Z2417 15),(R Z7178 u94 94),(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3422⟩,⟨⟨(R u15 Z707 15),(R Z5425 u91 91),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u103 Z1802 103),(R Z6442 u52 52),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R Z2634 u52 52),Z7284,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4295,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1018,(R Z5699 u124 124),Z1018,Z1018⟩,⟨Z2045,Z6788,Z2045,Z2045⟩,⟨(R u128 Z2905 128),Z7490,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R Z250 u14 14),Z4636,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u121 Z1268 121),Z5966,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2289 u106 106) u124 124),Z6983,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R Z3180 u64 64),(R Z7734 u94 94),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z546,Z5181,Z546,Z546⟩,⟨Z1509,(R Z6254 u94 94),Z1509,Z1509⟩,⟨Z2461,Z7196,Z2461,Z2461⟩,Z3534⟩,⟨⟨(R u15 Z723 15),(R (R (R (R Z5470 u42 42) u91 91) u106 106) u124 124),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u68 Z1857 68),Z6518,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2713 u124 124),(R Z7357 u94 94),(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3780⟩⟩,⟨⟨⟨Z88,(R (R Z4382 u42 42) u106 106),Z88,Z88⟩,⟨Z1087,(R (R Z5767 u42 42) u106 106),Z1087,Z1087⟩,⟨(R u103 Z2066 103),Z6850,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u121 Z2936 121),(R Z7526 u94 94),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z339 4),Z5079,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1317,Z6030,Z1317,Z1317⟩,⟨Z2330,(R Z7043 u94 94),Z2330,Z2330⟩,⟨(R u128 (R u96 Z3299 96) 128),(R (R Z7764 u52 52) u94 94),(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨(R u68 Z587 68),Z5333,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z6310 u94 94),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2489,Z7234,Z2489,Z2489⟩,Z3599⟩,⟨⟨(R u65 Z840 65),(R Z5501 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1914 117),Z6578,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2736 53),Z7412,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3835⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4558 u42 42) u106 106),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u87 Z1160 87),(R (R Z5785 u42 42) u106 106),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R u121 Z2128 121),Z6902,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2977 121),(R Z7592 u94 94),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z378 68),Z5108,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1358,Z6110,Z1358,Z1358⟩,⟨Z2382,Z7107,Z2382,Z2382⟩,⟨Z3357,(R Z7821 u52 52),Z3357,Z3357⟩⟩,⟨⟨(R u78 Z679 78),Z5382,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1718,Z6354,Z1718,Z1718⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7258,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3675⟩,⟨⟨Z899,Z5551,Z899,Z899⟩,⟨Z1959,Z6638,Z1959,Z1959⟩,⟨(R u53 Z2758 53),(R Z7444 u94 94),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4183,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z984 4),(R (R Z5663 u42 42) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u103 Z2010 103),Z6725,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2859,Z7471,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4587 u42 42) u106 106),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u96 (R u87 Z1216 87) 96),(R Z5835 u124 124),(R u96 (R u87 Z1216 87) 96),(R u96 (R u87 Z1216 87) 96)⟩,⟨Z2238,Z6935,Z2238,Z2238⟩,⟨(R Z3075 u64 64),(R Z7694 u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z5157,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1472,(R Z6196 u94 94),Z1472,Z1472⟩,⟨(R u103 Z2432 103),Z7182,(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3465⟩,⟨⟨(R u15 Z711 15),(R (R (R Z5444 u42 42) u91 91) u106 106),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1815,Z6466,Z1815,Z1815⟩,⟨Z2648,(R Z7290 u52 52),Z2648,Z2648⟩,Z3743⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4311,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1043 53),(R (R Z5754 u42 42) u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z2051 u39 39),Z6797,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u57 Z2917 57),Z7503,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z262 78),Z4656,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u121 Z1280 121),Z5982,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2293 u124 124),(R Z6998 u94 94),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u128 Z3196 128),(R (R Z7739 u52 52) u94 94),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u4 Z555 4),Z5192,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1553,Z6270,Z1553,Z1553⟩,⟨Z2469,(R Z7200 u52 52),Z2469,Z2469⟩,Z3550⟩,⟨⟨(R u15 Z729 15),(R Z5479 u91 91),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u68 Z1863 68),(R Z6534 u94 94),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2717 u124 124),Z7366,(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3786⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4476 u42 42) u106 106),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1098,(R (R (R Z5771 u42 42) u106 106) u124 124),Z1098,Z1098⟩,⟨Z2072,Z6869,Z2072,Z2072⟩,⟨(R u121 Z2941 121),Z7535,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z346 4),Z5084,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1330,Z6046,Z1330,Z1330⟩,⟨Z2344,Z7068,Z2344,Z2344⟩,⟨(R u128 (R u96 Z3310 96) 128),(R Z7785 u52 52),(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨Z595,(R (R Z5353 u42 42) u106 106),Z595,Z595⟩,⟨(R u96 Z1649 96),Z6318,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2493,Z7239,Z2493,Z2493⟩,Z3613⟩,⟨⟨(R u65 Z854 65),(R Z5508 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1926,Z6586,Z1926,Z1926⟩,⟨(R u117 Z2741 117),Z7425,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3858⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4562 u42 42) u106 106),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u87 Z1167 87),Z5789,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2194,Z6909,Z2194,Z2194⟩,⟨Z2999,(R Z7641 u52 52),Z2999,Z2999⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5128 u42 42) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1394,(R Z6130 u94 94),Z1394,Z1394⟩,⟨(R u78 Z2390 78),Z7124,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3375,Z7827,Z3375,Z3375⟩⟩,⟨⟨(R u78 Z685 78),Z5390,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1750,Z6374,Z1750,Z1750⟩,⟨(R Z2582 u52 52),Z7262,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3692⟩,⟨⟨Z911,(R Z5556 u124 124),Z911,Z911⟩,⟨Z1965,Z6658,Z1965,Z1965⟩,⟨(R u53 Z2762 53),(R Z7448 u94 94),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4274 u42 42) u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1004 68),(R (R Z5667 u42 42) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u103 Z2021 103),Z6758,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R (R Z2884 u52 52) u64 64),Z7476,(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z208 65),Z4600,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u96 Z1223 96),Z5846,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2242,Z6939,Z2242,Z2242⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7703 u52 52),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z493,Z5165,Z493,Z493⟩,⟨Z1490,Z6213,Z1490,Z1490⟩,⟨(R u103 Z2441 103),Z7188,(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3472⟩,⟨⟨(R u15 Z715 15),(R (R Z5451 u91 91) u124 124),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u4 Z1827 4),Z6482,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2661 u119 119),Z7300,(R Z2661 u119 119),(R Z2661 u119 119)⟩,Z3759⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z4332 u42 42) u91 91) u106 106),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1059 117),(R (R Z5759 u42 42) u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u103 Z2057 103),(R Z6804 u52 52),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u57 Z2928 57),Z7513,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z274 78),Z4716,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1299,Z5998,Z1299,Z1299⟩,⟨Z2302,Z7006,Z2302,Z2302⟩,⟨(R Z3233 u64 64),(R Z7754 u94 94),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u4 Z563 4),(R Z5321 u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u15 Z1572 15),Z6278,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R Z2478 u64 64),Z7212,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3575⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z5485 u91 91) u124 124),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u53 Z1879 53),(R Z6548 u94 94),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2724 53),Z7400,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4496,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1118,(R (R (R Z5776 u42 42) u106 106) u124 124),Z1118,Z1118⟩,⟨(R u57 Z2097 57),Z6875,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2945 121),Z7558,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z5092 u42 42) u91 91) u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1337 u94 94),Z6074,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2348,Z7076,Z2348,Z2348⟩,⟨Z3321,Z7791,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z614 15),(R (R Z5374 u42 42) u106 106),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z6330,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2498,(R Z7248 u94 94),Z2498,Z2498⟩,Z3637⟩,⟨⟨Z877,(R (R Z5543 u42 42) u106 106),Z877,Z877⟩,⟨Z1942,Z6602,Z1942,Z1942⟩,⟨(R u117 Z2750 117),Z7431,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3862⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4568 u42 42) u106 106),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R (R u87 Z1178 87) u119 119),Z5795,(R (R u87 Z1178 87) u119 119),(R (R u87 Z1178 87) u119 119)⟩,⟨Z2212,Z6913,Z2212,Z2212⟩,⟨(R u57 Z3003 57),(R Z7649 u94 94),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u65 Z421 65),Z5134,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1404,Z6148,Z1404,Z1404⟩,⟨Z2402,(R Z7133 u94 94),Z2402,Z2402⟩,⟨Z3382,Z7837,Z3382,Z3382⟩⟩,⟨⟨(R u78 Z693 78),Z5401,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R Z1763 u106 106),(R Z6394 u52 52),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2602,Z7272,Z2602,Z2602⟩,Z3719⟩,⟨⟨Z916,(R Z5563 u124 124),Z916,Z916⟩,⟨Z1969,(R Z6666 u52 52),Z1969,Z1969⟩,⟨(R u117 Z2782 117),Z7454,(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4283,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1012 68),(R (R Z5671 u42 42) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R u103 Z2028 103) u119 119),(R Z6783 u94 94),(R (R u103 Z2028 103) u119 119),(R (R u103 Z2028 103) u119 119)⟩,⟨(R u128 Z2900 128),(R Z7481 u52 52),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨Z225,Z4616,Z225,Z225⟩,⟨(R u57 Z1239 57),Z5868,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2264 u42 42),Z6943,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7724,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z5171,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R Z1498 u94 94),(R Z6226 u52 52),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2455,(R Z7192 u94 94),Z2455,Z2455⟩,Z3493⟩,⟨⟨(R u15 Z719 15),(R (R (R Z5465 u42 42) u91 91) u106 106),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u68 Z1848 68),Z6502,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2696,Z7304,Z2696,Z2696⟩,Z3763⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4364 u91 91),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z5763 u42 42) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u103 Z2061 103),Z6826,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u121 Z2932 121),(R Z7520 u52 52),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u103 (R u87 Z317 87) 103),Z4732,(R u103 (R u87 Z317 87) 103),(R u103 (R u87 Z317 87) 103)⟩,⟨Z1310,Z6014,Z1310,Z1310⟩,⟨Z2319,Z7031,Z2319,Z2319⟩,⟨(R u128 Z3243 128),(R Z7759 u94 94),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R u68 Z577 68),Z5328,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 (R u87 Z1588 87) 96),Z6294,(R u96 (R u87 Z1588 87) 96),(R u96 (R u87 Z1588 87) 96)⟩,⟨Z2484,Z7223,Z2484,Z2484⟩,Z3591⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R Z5493 u91 91),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u117 Z1907 117),(R Z6558 u94 94),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2729 53),Z7404,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3828⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4512,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R Z1126 u94 94),(R (R Z5781 u42 42) u106 106),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2121 121),Z6895,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2950 57),(R Z7578 u94 94),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z367 68),Z5103,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1343,Z6090,Z1343,Z1343⟩,⟨Z2362,Z7083,Z2362,Z2362⟩,⟨Z3351,Z7805,Z3351,Z3351⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z5378 u42 42) u106 106),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u65 Z1692 65),Z6338,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7252 u94 94),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3647⟩,⟨⟨Z887,(R (R Z5547 u42 42) u106 106),Z887,Z887⟩,⟨Z1951,Z6618,Z1951,Z1951⟩,⟨(R u53 Z2754 53),Z7438,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3874⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4575 u42 42) u106 106),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1182,Z5806,Z1182,Z1182⟩,⟨Z2222,Z6923,Z2222,Z2222⟩,⟨(R u57 Z3015 57),Z7674,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5149 u42 42) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1432 96),Z6160,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u15 Z2408 15),Z7164,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3415,(R Z7846 u52 52),Z3415,Z3415⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z5410,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R Z1787 u39 39),Z6422,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2608,Z7278,Z2608,Z2608⟩,Z3727⟩,⟨⟨(R u87 Z944 87),Z5570,(R u87 Z944 87),(R u87 Z944 87)⟩,⟨Z1973,Z6680,Z1973,Z1973⟩,⟨(R u117 Z2786 117),Z7458,(R u117 Z2786 117),(R u117 Z2786 117)⟩,(R (R Z4149 u42 42) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28645 ok28645)
